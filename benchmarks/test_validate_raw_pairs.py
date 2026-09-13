from __future__ import annotations

import shutil
import subprocess
import sys
import unittest
import uuid
from pathlib import Path


REPOSITORY = Path(__file__).resolve().parent.parent
VALIDATOR = REPOSITORY / "benchmarks" / "validate_raw_pairs.py"
SCRATCH_ROOT = REPOSITORY / "target" / "check-work"


class RawPairValidationTests(unittest.TestCase):
    def setUp(self) -> None:
        SCRATCH_ROOT.mkdir(parents=True, exist_ok=True)
        self.scratch = SCRATCH_ROOT / f"raw-pair-test-{uuid.uuid4().hex}"
        self.scratch.mkdir()
        self.manifest = self.scratch / "workloads.tsv"
        self.raw = self.scratch / "raw.tsv"
        self.manifest.write_text(
            "champ-trie-release-workloads-v1\nrelease/construction\t64\n",
            encoding="utf-8",
        )

    def tearDown(self) -> None:
        shutil.rmtree(self.scratch)

    @staticmethod
    def header() -> list[str]:
        return [
            "champ-trie-paired-raw-v3",
            "pair_id\tgroup\tparameter\trepetition\tbaseline\torder\tposition\t"
            "version\telapsed_ns\twitness",
        ]

    @staticmethod
    def rows() -> list[str]:
        return [
            "release/construction:64:v0.2.0:0\trelease/construction\t64\t0\tv0.2.0\t"
            "baseline-candidate\t0\tv0.2.0\t100\t0123456789abcdef",
            "release/construction:64:v0.2.0:0\trelease/construction\t64\t0\tv0.2.0\t"
            "baseline-candidate\t1\tcandidate\t80\t0123456789abcdef",
            "release/construction:64:v0.2.0:1\trelease/construction\t64\t1\tv0.2.0\t"
            "candidate-baseline\t0\tcandidate\t81\tfedcba9876543210",
            "release/construction:64:v0.2.0:1\trelease/construction\t64\t1\tv0.2.0\t"
            "candidate-baseline\t1\tv0.2.0\t101\tfedcba9876543210",
            "release/construction:64:v0.3.0:0\trelease/construction\t64\t0\tv0.3.0\t"
            "baseline-candidate\t0\tv0.3.0\t90\t1111111111111111",
            "release/construction:64:v0.3.0:0\trelease/construction\t64\t0\tv0.3.0\t"
            "baseline-candidate\t1\tcandidate\t70\t1111111111111111",
            "release/construction:64:v0.3.0:1\trelease/construction\t64\t1\tv0.3.0\t"
            "candidate-baseline\t0\tcandidate\t71\t2222222222222222",
            "release/construction:64:v0.3.0:1\trelease/construction\t64\t1\tv0.3.0\t"
            "candidate-baseline\t1\tv0.3.0\t91\t2222222222222222",
        ]

    def validate(
        self, rows: list[str], baselines: tuple[str, ...] = ("v0.2.0", "v0.3.0")
    ) -> subprocess.CompletedProcess[str]:
        self.raw.write_text("\n".join(self.header() + rows) + "\n", encoding="utf-8")
        command = [
            sys.executable,
            str(VALIDATOR),
            str(self.raw),
            "--manifest",
            str(self.manifest),
            "--manifest-header",
            "champ-trie-release-workloads-v1",
            "--schema",
            "champ-trie-paired-raw-v3",
        ]
        for baseline in baselines:
            command += ["--baseline", baseline]
        command += ["--candidate", "candidate", "--repetitions", "2"]
        return subprocess.run(command, check=False, text=True, capture_output=True)

    def test_complete_alternating_pairs_pass(self) -> None:
        result = self.validate(self.rows())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("raw_pair_baselines=2", result.stdout)
        self.assertIn("raw_pair_pairs=4", result.stdout)
        self.assertIn("raw_pair_observations=8", result.stdout)

    def test_truncated_pair_is_rejected(self) -> None:
        result = self.validate(self.rows()[:-1])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("incomplete raw pair", result.stderr)

    def test_second_baseline_entirely_missing_is_rejected(self) -> None:
        result = self.validate(self.rows()[:4])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing raw pairs", result.stderr)
        self.assertIn("v0.3.0", result.stderr)

    def test_duplicate_observation_is_rejected(self) -> None:
        rows = self.rows()
        result = self.validate(rows + [rows[0]])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate raw-pair observation", result.stderr)

    def test_witness_mismatch_is_rejected(self) -> None:
        rows = self.rows()
        rows[1] = rows[1].replace("0123456789abcdef", "1111111111111112")
        result = self.validate(rows)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("content witness mismatch", result.stderr)

    def test_zero_elapsed_observation_is_rejected(self) -> None:
        rows = self.rows()
        rows[0] = rows[0].replace("\t100\t", "\t0\t")
        result = self.validate(rows)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("invalid position or elapsed", result.stderr)

    def test_order_vocabulary_drift_is_rejected(self) -> None:
        rows = self.rows()
        rows[0] = rows[0].replace("baseline-candidate", "previous-current")
        result = self.validate(rows)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("raw-pair order mismatch", result.stderr)

    def test_unlisted_baseline_is_rejected(self) -> None:
        rows = self.rows()
        rows[4] = rows[4].replace("v0.3.0", "v0.4.0-rc")
        result = self.validate(rows)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unexpected raw-pair baseline", result.stderr)

    def test_repeated_baseline_flag_is_rejected(self) -> None:
        result = self.validate(self.rows(), baselines=("v0.2.0", "v0.2.0"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("distinct and non-empty", result.stderr)

    def test_single_baseline_still_validates(self) -> None:
        result = self.validate(self.rows()[:4], baselines=("v0.2.0",))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("raw_pair_baselines=1", result.stdout)
        self.assertIn("raw_pair_pairs=2", result.stdout)


if __name__ == "__main__":
    unittest.main()
