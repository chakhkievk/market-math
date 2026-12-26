# Mirrors MarketMath.US.MarketData.ITCH.DisplayBook.observe and decodeOrderMessage exactly,
# replaying a full TotalView-ITCH 5.0 day; also tallies NOII cycles.
import argparse
import collections
import gzip
import json
import os
import signal
import struct
import sys
import tempfile
import time
from dataclasses import dataclass

try:
    import resource
except ImportError:  # pragma: no cover - unavailable on non-Unix Python
    resource = None


NS = 10**9
LEN = {
    b'R': 39,
    b'A': 36,
    b'F': 40,
    b'E': 31,
    b'C': 36,
    b'X': 23,
    b'D': 19,
    b'U': 35,
    b'P': 44,
    b'Q': 40,
    b'B': 19,
    b'I': 50,
}


@dataclass(frozen=True)
class ReplayLimits:
    max_compressed_bytes: int = 8 << 30
    max_decompressed_bytes: int = 32 << 30
    max_expansion_ratio: int = 100
    max_messages: int = 500_000_000
    max_elapsed_seconds: float = 24 * 60 * 60
    max_live_references: int = 50_000_000
    max_retired_references: int = 250_000_000
    max_directory_entries: int = 65_535
    max_aggregation_keys: int = 250_000
    max_report_bytes: int = 64 << 20
    max_memory_bytes: int = 32 << 30
    max_cpu_seconds: int = 24 * 60 * 60


DEFAULT_LIMITS = ReplayLimits()


class ResourceLimitExceeded(RuntimeError):
    def __init__(self, limit, maximum, observed):
        super().__init__(f'{limit} exceeded ({observed} > {maximum})')
        self.limit = limit
        self.maximum = maximum
        self.observed = observed

    def as_dict(self):
        return {
            'error': 'resource_limit_exceeded',
            'limit': self.limit,
            'maximum': self.maximum,
            'observed': self.observed,
        }


class CompressedBudgetReader:
    """File wrapper that refuses to expose bytes beyond the compressed budget."""

    def __init__(self, raw, maximum):
        self.raw = raw
        self.maximum = maximum
        self.bytes_read = 0

    def read(self, size=-1):
        remaining = self.maximum - self.bytes_read
        if size is None or size < 0 or size > remaining + 1:
            size = remaining + 1
        data = self.raw.read(size)
        observed = self.bytes_read + len(data)
        if observed > self.maximum:
            raise ResourceLimitExceeded('compressed_bytes', self.maximum, observed)
        self.bytes_read = observed
        return data


class ReplayBudget:
    def __init__(self, limits, clock=time.monotonic):
        self.limits = limits
        self.clock = clock
        self.started = clock()
        self.decompressed_bytes = 0
        self.aggregation_keys = 0

    def check_elapsed(self):
        elapsed = self.clock() - self.started
        if elapsed > self.limits.max_elapsed_seconds:
            raise ResourceLimitExceeded(
                'elapsed_seconds', self.limits.max_elapsed_seconds, elapsed
            )

    def add_decompressed(self, amount, compressed_bytes):
        observed = self.decompressed_bytes + amount
        if observed > self.limits.max_decompressed_bytes:
            raise ResourceLimitExceeded(
                'decompressed_bytes', self.limits.max_decompressed_bytes, observed
            )
        self.decompressed_bytes = observed
        if (
            compressed_bytes > 0
            and observed > self.limits.max_expansion_ratio * compressed_bytes
        ):
            raise ResourceLimitExceeded(
                'expansion_ratio',
                self.limits.max_expansion_ratio,
                observed / compressed_bytes,
            )

    def reserve_decompressed(self, amount):
        observed = self.decompressed_bytes + amount
        if observed > self.limits.max_decompressed_bytes:
            raise ResourceLimitExceeded(
                'decompressed_bytes', self.limits.max_decompressed_bytes, observed
            )

    def note_key(self, container, key):
        if key in container:
            return
        observed = self.aggregation_keys + 1
        if observed > self.limits.max_aggregation_keys:
            raise ResourceLimitExceeded(
                'aggregation_keys', self.limits.max_aggregation_keys, observed
            )
        self.aggregation_keys = observed


def apply_process_limits(limits):
    """Lower supported OS limits without widening stricter parent-process limits."""
    if resource is None:
        return

    def lower(resource_name, requested):
        if not hasattr(resource, resource_name):
            return
        kind = getattr(resource, resource_name)
        soft, hard = resource.getrlimit(kind)
        effective = requested
        if hard != resource.RLIM_INFINITY:
            effective = min(effective, hard)
        if soft == resource.RLIM_INFINITY or soft > effective:
            resource.setrlimit(kind, (effective, hard))

    lower('RLIMIT_AS', limits.max_memory_bytes)
    lower('RLIMIT_CPU', limits.max_cpu_seconds)
    lower('RLIMIT_FSIZE', limits.max_report_bytes)

    if hasattr(signal, 'SIGXCPU'):
        def cpu_exceeded(_signum, _frame):
            usage = resource.getrusage(resource.RUSAGE_SELF)
            observed = usage.ru_utime + usage.ru_stime
            raise ResourceLimitExceeded(
                'cpu_seconds', limits.max_cpu_seconds, observed
            )

        signal.signal(signal.SIGXCPU, cpu_exceeded)


def sym(value):
    return value.rstrip(b' ')


def u(message, offset, width):
    return int.from_bytes(message[offset:offset + width], 'big')


def replay_file(input_path, budget):
    limits = budget.limits
    dirsym = {}
    locof = {}
    live = {}
    retired = set()
    fail = collections.Counter()
    first_fail = {}
    count = collections.Counter()
    noii = {c: collections.defaultdict(set) for c in 'OCHA'}
    noii_syms = {c: set() for c in 'OCHA'}
    noii_duplicates = {c: collections.Counter() for c in 'OCHA'}
    crosses = collections.Counter()
    seq = 0
    truncation = None

    def bad(kind, info):
        budget.note_key(fail, kind)
        fail[kind] += 1
        budget.note_key(first_fail, kind)
        if kind not in first_fail:
            # A subsequent reduction can mutate the live order in info.
            first_fail[kind] = str((seq, info))

    def reserve_entry(container, maximum, limit_name, key):
        if key not in container and len(container) >= maximum:
            raise ResourceLimitExceeded(limit_name, maximum, len(container) + 1)

    def retire(ref):
        reserve_entry(
            retired,
            limits.max_retired_references,
            'retired_references',
            ref,
        )
        retired.add(ref)

    with open(input_path, 'rb') as raw:
        compressed = CompressedBudgetReader(raw, limits.max_compressed_bytes)
        with gzip.GzipFile(fileobj=compressed, mode='rb') as feed:
            while True:
                if seq & 0xFFF == 0:
                    budget.check_elapsed()
                budget.reserve_decompressed(2)
                header = feed.read(2)
                budget.add_decompressed(len(header), compressed.bytes_read)
                if not header:
                    break
                if len(header) != 2:
                    truncation = {
                        'part': 'length-prefix', 'expected': 2, 'actual': len(header),
                    }
                    bad('truncated-frame', truncation)
                    break
                if seq >= limits.max_messages:
                    raise ResourceLimitExceeded(
                        'messages', limits.max_messages, seq + 1
                    )

                (length,) = struct.unpack('>H', header)
                budget.reserve_decompressed(length)
                message = feed.read(length)
                budget.add_decompressed(len(message), compressed.bytes_read)
                if len(message) != length:
                    truncation = {
                        'part': 'payload', 'expected': length, 'actual': len(message),
                    }
                    bad('truncated-frame', truncation)
                    break
                seq += 1

                message_type = message[:1]
                budget.note_key(count, message_type)
                count[message_type] += 1
                if message_type not in LEN:
                    continue
                if len(message) != LEN[message_type]:
                    bad('malformed-' + message_type.decode(), len(message))
                    continue

                if message_type == b'I':
                    cross_type = chr(message[48])
                    if cross_type not in noii:
                        bad('cross-type', cross_type)
                        continue
                    second = u(message, 5, 6) // NS
                    symbol = message[28:36]
                    budget.note_key(noii[cross_type], second)
                    budget.note_key(noii_syms[cross_type], symbol)
                    seen = noii[cross_type][second]
                    if symbol in seen:
                        duplicates = noii_duplicates[cross_type]
                        budget.note_key(duplicates, second)
                        duplicates[second] += 1
                        continue
                    # Bound the product of seconds and symbols as well as each axis.
                    budget.note_key(seen, symbol)
                    seen.add(symbol)
                    noii_syms[cross_type].add(symbol)
                    continue

                locate = u(message, 1, 2)
                if message_type == b'R':
                    symbol = sym(message[11:19])
                    locate_ok = dirsym.get(locate, symbol) == symbol
                    symbol_ok = locof.get(symbol, locate) == locate
                    if locate == 0 or symbol == b'' or not (locate_ok and symbol_ok):
                        bad('register', (locate, symbol))
                        continue
                    reserve_entry(
                        dirsym,
                        limits.max_directory_entries,
                        'directory_entries',
                        locate,
                    )
                    dirsym[locate] = symbol
                    locof[symbol] = locate
                elif message_type in (b'A', b'F'):
                    ref = u(message, 11, 8)
                    side = message[19:20]
                    shares = u(message, 20, 4)
                    symbol = sym(message[24:32])
                    if side not in (b'B', b'S'):
                        bad('side', ref)
                        continue
                    if (
                        dirsym.get(locate) != symbol
                        or ref in live
                        or ref in retired
                        or shares == 0
                    ):
                        bad('add', (ref, locate))
                        continue
                    reserve_entry(
                        live,
                        limits.max_live_references,
                        'live_references',
                        ref,
                    )
                    live[ref] = [locate, shares]
                elif message_type in (b'E', b'C', b'X'):
                    ref = u(message, 11, 8)
                    shares = u(message, 19, 4)
                    if message_type == b'C' and message[31:32] not in (b'Y', b'N'):
                        bad('printable', ref)
                        continue
                    present = live.get(ref)
                    if (
                        present is None
                        or present[0] != locate
                        or shares == 0
                        or present[1] < shares
                    ):
                        bad(
                            'reduce-' + message_type.decode(),
                            (ref, shares, present),
                        )
                        continue
                    if present[1] == shares:
                        retire(ref)
                        del live[ref]
                    else:
                        present[1] -= shares
                elif message_type == b'D':
                    ref = u(message, 11, 8)
                    present = live.get(ref)
                    if present is None or present[0] != locate:
                        bad('delete', ref)
                        continue
                    retire(ref)
                    del live[ref]
                elif message_type == b'U':
                    old = u(message, 11, 8)
                    new = u(message, 19, 8)
                    shares = u(message, 27, 4)
                    present = live.get(old)
                    if (
                        present is None
                        or present[0] != locate
                        or new in live
                        or new in retired
                        or shares == 0
                    ):
                        bad('replace', (old, new))
                        continue
                    retire(old)
                    del live[old]
                    live[new] = [locate, shares]
                elif message_type == b'P':
                    if u(message, 11, 8) != 0 or message[19:20] != b'B':
                        bad('nondisplayed-shape', None)
                        continue
                    if dirsym.get(locate) != sym(message[24:32]):
                        bad('nondisplayed-symbol', locate)
                        continue
                elif message_type == b'Q':
                    if dirsym.get(locate) != sym(message[19:27]):
                        bad('cross-symbol', locate)
                        continue
                    key = (chr(message[39]), u(message, 5, 6) // NS)
                    budget.note_key(crosses, key)
                    crosses[key] += 1

    budget.check_elapsed()
    result = {
        'framingComplete': truncation is None,
        'messages': seq,
        'types': {key.decode(): value for key, value in count.items()},
        'failures': dict(fail),
        'firstFailures': first_fail,
        'liveAtEnd': len(live),
        'retired': len(retired),
        'directory': len(dirsym),
        'crossSeconds': {
            f'{key[0]}@{key[1]}': value
            for key, value in sorted(crosses.items())
            if value > 50
        },
    }
    if truncation is not None:
        result['truncation'] = truncation
    for cross_type in 'OCA':
        expected = noii_syms[cross_type]
        full = []
        partial = []
        for second, seen in sorted(noii[cross_type].items()):
            if seen == expected:
                full.append(second)
            else:
                partial.append((second, len(seen)))
        result['noii_' + cross_type] = {
            'symbols': len(expected),
            'full': full,
            'partial': partial,
            'duplicates': sorted(noii_duplicates[cross_type].items()),
        }
    budget.check_elapsed()
    return result


def write_json_atomic(output_path, value, budget):
    output_path = os.path.abspath(output_path)
    output_dir = os.path.dirname(output_path)
    encoder = json.JSONEncoder(indent=1)
    written = 0
    temporary_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode='w', encoding='utf-8', dir=output_dir, delete=False
        ) as output:
            temporary_path = output.name
            for chunk in encoder.iterencode(value):
                observed = written + len(chunk.encode('utf-8'))
                if observed > budget.limits.max_report_bytes:
                    raise ResourceLimitExceeded(
                        'report_bytes', budget.limits.max_report_bytes, observed
                    )
                output.write(chunk)
                written = observed
                budget.check_elapsed()
        os.replace(temporary_path, output_path)
    except BaseException:
        if temporary_path is not None:
            try:
                os.unlink(temporary_path)
            except FileNotFoundError:
                pass
        raise


def positive_int(value):
    parsed = int(value)
    if parsed <= 0:
        raise argparse.ArgumentTypeError('must be greater than zero')
    return parsed


def positive_float(value):
    parsed = float(value)
    if parsed <= 0:
        raise argparse.ArgumentTypeError('must be greater than zero')
    return parsed


def parse_args(argv):
    parser = argparse.ArgumentParser(
        description='Replay a gzip-compressed TotalView-ITCH 5.0 BinaryFile.',
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    parser.add_argument('input', help='gzip-compressed BinaryFile capture')
    parser.add_argument('output', help='JSON report path')
    parser.add_argument(
        '--max-compressed-bytes', type=positive_int,
        default=DEFAULT_LIMITS.max_compressed_bytes,
    )
    parser.add_argument(
        '--max-decompressed-bytes', type=positive_int,
        default=DEFAULT_LIMITS.max_decompressed_bytes,
    )
    parser.add_argument(
        '--max-expansion-ratio', type=positive_int,
        default=DEFAULT_LIMITS.max_expansion_ratio,
    )
    parser.add_argument(
        '--max-messages', type=positive_int, default=DEFAULT_LIMITS.max_messages,
    )
    parser.add_argument(
        '--max-elapsed-seconds', type=positive_float,
        default=DEFAULT_LIMITS.max_elapsed_seconds,
    )
    parser.add_argument(
        '--max-live-references', type=positive_int,
        default=DEFAULT_LIMITS.max_live_references,
    )
    parser.add_argument(
        '--max-retired-references', type=positive_int,
        default=DEFAULT_LIMITS.max_retired_references,
    )
    parser.add_argument(
        '--max-directory-entries', type=positive_int,
        default=DEFAULT_LIMITS.max_directory_entries,
    )
    parser.add_argument(
        '--max-aggregation-keys', type=positive_int,
        default=DEFAULT_LIMITS.max_aggregation_keys,
        help='total retained keys, including each distinct NOII (cross type, second, symbol)',
    )
    parser.add_argument(
        '--max-report-bytes', type=positive_int,
        default=DEFAULT_LIMITS.max_report_bytes,
    )
    parser.add_argument(
        '--max-memory-bytes', type=positive_int,
        default=DEFAULT_LIMITS.max_memory_bytes,
    )
    parser.add_argument(
        '--max-cpu-seconds', type=positive_int,
        default=DEFAULT_LIMITS.max_cpu_seconds,
    )
    return parser.parse_args(argv)


def limits_from_args(args):
    return ReplayLimits(
        max_compressed_bytes=args.max_compressed_bytes,
        max_decompressed_bytes=args.max_decompressed_bytes,
        max_expansion_ratio=args.max_expansion_ratio,
        max_messages=args.max_messages,
        max_elapsed_seconds=args.max_elapsed_seconds,
        max_live_references=args.max_live_references,
        max_retired_references=args.max_retired_references,
        max_directory_entries=args.max_directory_entries,
        max_aggregation_keys=args.max_aggregation_keys,
        max_report_bytes=args.max_report_bytes,
        max_memory_bytes=args.max_memory_bytes,
        max_cpu_seconds=args.max_cpu_seconds,
    )


def main(argv=None):
    args = parse_args(sys.argv[1:] if argv is None else argv)
    limits = limits_from_args(args)
    try:
        apply_process_limits(limits)
        budget = ReplayBudget(limits)
        result = replay_file(args.input, budget)
        write_json_atomic(args.output, result, budget)
    except ResourceLimitExceeded as error:
        print(json.dumps(error.as_dict(), sort_keys=True), file=sys.stderr)
        return 2
    except MemoryError:
        error = {
            'error': 'resource_limit_exceeded',
            'limit': 'process_memory',
            'maximum': limits.max_memory_bytes,
            'observed': 'allocation_failed',
        }
        print(json.dumps(error, sort_keys=True), file=sys.stderr)
        return 2

    summary = {key: value for key, value in result.items() if not key.startswith('noii')}
    print(json.dumps(summary, indent=1))
    for cross_type in 'OCA':
        noii_result = result['noii_' + cross_type]
        print(
            cross_type,
            noii_result['symbols'],
            len(noii_result['full']),
            noii_result['full'][:2],
            noii_result['full'][-2:],
            noii_result['partial'][:6],
        )
    return 0 if result['framingComplete'] else 1


if __name__ == '__main__':
    sys.exit(main())
