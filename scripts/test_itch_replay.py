import gzip
import struct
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


class ItchReplayLimitsTest(unittest.TestCase):
    def write_capture(self, directory_path, messages):
        capture_path = Path(directory_path) / 'capture.gz'
        with gzip.open(capture_path, 'wb') as capture:
            capture.write(b''.join(record(message) for message in messages))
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

            self.assertEqual(result['messages'], 3)
            self.assertEqual(result['directory'], 1)
            self.assertEqual(result['retired'], 1)
            self.assertEqual(result['failures'], {})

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
