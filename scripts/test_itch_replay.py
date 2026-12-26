import gzip
import json
import struct
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from scripts import itch_replay


def record(message):
    return struct.pack('>H', len(message)) + message


def directory(locate=1, symbol=b'ABC     '):
    message = bytearray(39)
    message[0:1] = b'R'
    message[1:3] = locate.to_bytes(2, 'big')
    message[11:19] = symbol
    return bytes(message)


def add(ref, locate=1, symbol=b'ABC     '):
    message = bytearray(36)
    message[0:1] = b'A'
    message[1:3] = locate.to_bytes(2, 'big')
    message[11:19] = ref.to_bytes(8, 'big')
    message[19:20] = b'B'
    message[20:24] = (100).to_bytes(4, 'big')
    message[24:32] = symbol
    return bytes(message)


def delete(ref, locate=1):
    message = bytearray(19)
    message[0:1] = b'D'
    message[1:3] = locate.to_bytes(2, 'big')
    message[11:19] = ref.to_bytes(8, 'big')
    return bytes(message)


def reduction(tag, shares):
    message = bytearray({b'E': 31, b'C': 36, b'X': 23}[tag])
    message[0:1] = tag
    message[1:3] = (1).to_bytes(2, 'big')
    message[11:19] = (1).to_bytes(8, 'big')
    message[19:23] = shares.to_bytes(4, 'big')
    if tag == b'C':
        message[31:32] = b'Y'
    return bytes(message)


def imbalance(second, symbol, cross=b'O'):
    message = bytearray(50)
    message[0:1] = b'I'
    message[5:11] = (second * itch_replay.NS).to_bytes(6, 'big')
    message[28:36] = symbol.ljust(8)
    message[48:49] = cross
    return bytes(message)


class ItchReplayLimitsTest(unittest.TestCase):
    def write_capture(self, directory_path, messages, tail=b''):
        capture_path = Path(directory_path) / 'capture.gz'
        with gzip.open(capture_path, 'wb') as capture:
            capture.write(b''.join(record(message) for message in messages))
            capture.write(tail)
        return capture_path

    def budget(self, **overrides):
        limits = replace(itch_replay.DEFAULT_LIMITS, **overrides)
        return itch_replay.ReplayBudget(limits, clock=lambda: 0)

    def test_small_valid_replay_is_preserved(self):
        with tempfile.TemporaryDirectory() as temporary:
            capture = self.write_capture(
                temporary, [directory(), add(1), delete(1)]
            )

            result = itch_replay.replay_file(capture, self.budget())

            self.assertTrue(result['framingComplete'])
            self.assertNotIn('truncation', result)
            self.assertEqual(result['messages'], 3)
            self.assertEqual(result['directory'], 1)
            self.assertEqual(result['retired'], 1)
            self.assertEqual(result['failures'], {})

    def test_first_failure_keeps_shares_at_rejection(self):
        for tag in (b'E', b'C', b'X'):
            with self.subTest(tag=tag), tempfile.TemporaryDirectory() as temporary:
                capture = self.write_capture(temporary, [
                    directory(), add(1), reduction(tag, 101), reduction(tag, 40),
                    reduction(tag, 70), reduction(tag, 60),
                ])
                result = itch_replay.replay_file(capture, self.budget())
                kind = 'reduce-' + tag.decode()
                self.assertEqual(result['failures'], {kind: 2})
                self.assertEqual(result['firstFailures'], {kind: '(3, (1, 101, [1, 100]))'})
                self.assertEqual((result['liveAtEnd'], result['retired']), (0, 1))

    def test_noii_duplicates_cannot_replace_missing_symbols(self):
        with tempfile.TemporaryDirectory() as temporary:
            capture = self.write_capture(temporary, [
                imbalance(2, b'A'), imbalance(2, b'A'),
                imbalance(1, b'A'), imbalance(1, b'B'), imbalance(1, b'B'),
                imbalance(1, b'B'), imbalance(2, b'C', b'C'), imbalance(3, b'D', b'A'),
                imbalance(4, b'E', b'?'), b'I', imbalance(5, b'F') + b'!',
            ])
            result = itch_replay.replay_file(capture, self.budget())
            self.assertEqual(result['failures'], {'cross-type': 1, 'malformed-I': 2})
            self.assertEqual(result['noii_O'], {
                'symbols': 2, 'full': [1], 'partial': [(2, 1)],
                'duplicates': [(1, 2), (2, 1)],
            })
            self.assertEqual(result['noii_C']['full'], [2])
            self.assertEqual(result['noii_A']['full'], [3])

    def test_noii_memberships_and_duplicate_counters_are_budgeted(self):
        initial = [imbalance(1, b'A'), imbalance(1, b'B'), imbalance(2, b'A')]
        # One message type, two seconds, two global symbols and three memberships.
        for symbol in (b'A', b'B'):
            with self.subTest(symbol=symbol), tempfile.TemporaryDirectory() as temporary:
                capture = self.write_capture(temporary, initial + [imbalance(2, symbol)])
                with self.assertRaisesRegex(itch_replay.ResourceLimitExceeded, 'aggregation_keys'):
                    itch_replay.replay_file(capture, self.budget(max_aggregation_keys=8))

    def test_truncated_frames_are_reported_before_counting_or_dispatch(self):
        for tail, part, expected, actual in (
            (b'\x00', 'length-prefix', 2, 1),
            (b'\x00\x05', 'payload', 5, 0),
            (b'\x00\x05Z', 'payload', 5, 1),
            (b'\x00\x28' + directory(), 'payload', 40, 39),
        ):
            with self.subTest(tail=tail), tempfile.TemporaryDirectory() as temporary:
                capture = self.write_capture(temporary, [b'Z'], tail)
                report = Path(temporary) / 'report.json'
                process = subprocess.run(
                    [sys.executable, itch_replay.__file__, capture, report],
                    capture_output=True, text=True,
                )
                self.assertEqual(process.returncode, 1, process.stderr)
                result = json.loads(report.read_text(encoding='utf-8'))
                self.assertFalse(result['framingComplete'])
                self.assertEqual(result['truncation'], {
                    'part': part, 'expected': expected, 'actual': actual,
                })
                self.assertEqual(result['failures'], {'truncated-frame': 1})
                self.assertEqual(result['messages'], 1)
                self.assertEqual(result['types'], {'Z': 1})
                self.assertEqual(result['directory'], 0)

    def test_decompressed_byte_budget_stops_expansion(self):
        with tempfile.TemporaryDirectory() as temporary:
            capture = self.write_capture(temporary, [b'Z' + b'\0' * 100])

            with self.assertRaisesRegex(
                itch_replay.ResourceLimitExceeded, 'decompressed_bytes'
            ):
                itch_replay.replay_file(
                    capture, self.budget(max_decompressed_bytes=32)
                )

    def test_expansion_ratio_stops_compressible_capture(self):
        with tempfile.TemporaryDirectory() as temporary:
            capture = self.write_capture(temporary, [b'Z' + b'\0' * 10_000])

            with self.assertRaisesRegex(
                itch_replay.ResourceLimitExceeded, 'expansion_ratio'
            ):
                itch_replay.replay_file(
                    capture,
                    self.budget(
                        max_decompressed_bytes=1 << 20,
                        max_expansion_ratio=2,
                    ),
                )

    def test_retired_reference_budget_stops_growth(self):
        with tempfile.TemporaryDirectory() as temporary:
            capture = self.write_capture(
                temporary,
                [directory(), add(1), delete(1), add(2), delete(2)],
            )

            with self.assertRaisesRegex(
                itch_replay.ResourceLimitExceeded, 'retired_references'
            ):
                itch_replay.replay_file(
                    capture, self.budget(max_retired_references=1)
                )

    def test_oversized_report_is_not_published(self):
        with tempfile.TemporaryDirectory() as temporary:
            report = Path(temporary) / 'report.json'

            with self.assertRaisesRegex(
                itch_replay.ResourceLimitExceeded, 'report_bytes'
            ):
                itch_replay.write_json_atomic(
                    report,
                    {'large': 'x' * 100},
                    self.budget(max_report_bytes=32),
                )

            self.assertFalse(report.exists())


if __name__ == '__main__':
    unittest.main()
