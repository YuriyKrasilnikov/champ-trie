from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


REPOSITORY = Path(__file__).resolve().parent.parent
STREAMER = REPOSITORY / "benchmarks" / "stream_criterion_progress.py"
WORKFLOW = REPOSITORY / ".github" / "workflows" / "benchmarks.yml"


class CriterionProgressTests(unittest.TestCase):
    def run_streamer(
        self,
        manifest_rows: list[str],
        criterion_lines: list[str],
        versions: tuple[str, ...] = ("v0.2.0", "v0.3.0"),
    ) -> subprocess.CompletedProcess[str]:
        (REPOSITORY / "target").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=REPOSITORY / "target") as scratch:
            manifest = Path(scratch) / "workloads.tsv"
            manifest.write_text(
                "champ-trie-release-workloads-v1\n"
                + "\n".join(manifest_rows)
                + "\n",
                encoding="utf-8",
            )
            command = [
                sys.executable,
                str(STREAMER),
                "--manifest",
                str(manifest),
                "--manifest-header",
                "champ-trie-release-workloads-v1",
            ]
            for version in versions:
                command += ["--version", version]
            command += ["--phase", "2/6"]
            return subprocess.run(
                command,
                input="\n".join(criterion_lines) + "\n",
                check=False,
                text=True,
                capture_output=True,
            )

    def test_complete_stream_is_preserved_and_counted(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64", "release/lookup_present\t1024"],
            [
                "unrelated output",
                "Benchmarking release/construction/v0.2.0/64: Warming up for 3.0 s",
                "release/construction/v0.2.0/64",
                "Benchmarking release/construction/v0.3.0/64: Warming up for 3.0 s",
                "release/construction/v0.3.0/64",
                "Benchmarking release/lookup_present/v0.2.0/1024: Warming up for 3.0 s",
                "release/lookup_present/v0.2.0/1024",
                "Benchmarking release/lookup_present/v0.3.0/1024: Warming up for 3.0 s",
                "release/lookup_present/v0.3.0/1024",
            ],
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("unrelated output", result.stdout)
        self.assertIn(
            "phase=2/6 workload=1/2 repetition=- name=release/construction/64 "
            "status=complete",
            result.stdout,
        )
        self.assertIn(
            "phase=2/6 workload=2/2 repetition=- "
            "name=release/lookup_present/1024 status=complete",
            result.stdout,
        )

    def test_three_participant_stream_is_counted(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64"],
            [
                "Benchmarking release/construction/candidate/64: Warming up for 3.0 s",
                "release/construction/candidate/64",
                "Benchmarking release/construction/v0.2.0/64: Warming up for 3.0 s",
                "release/construction/v0.2.0/64",
                "Benchmarking release/construction/v0.3.0/64: Warming up for 3.0 s",
                "release/construction/v0.3.0/64",
            ],
            versions=("candidate", "v0.2.0", "v0.3.0"),
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(
            "phase=2/6 workload=1/1 repetition=- name=release/construction/64 "
            "status=running",
            result.stdout,
        )
        self.assertIn(
            "phase=2/6 workload=1/1 repetition=- name=release/construction/64 "
            "status=complete",
            result.stdout,
        )

    def test_missing_version_is_rejected(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64"],
            ["Benchmarking release/construction/v0.2.0/64: Warming up"],
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing Criterion progress observations", result.stderr)

    def test_duplicate_observation_is_rejected(self) -> None:
        line = "Benchmarking release/construction/v0.2.0/64: Warming up"
        result = self.run_streamer(
            ["release/construction\t64"],
            [
                line,
                line,
                "Benchmarking release/construction/v0.3.0/64: Warming up",
            ],
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate Criterion progress observation", result.stderr)

    def test_missing_completion_is_rejected(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64"],
            [
                "Benchmarking release/construction/v0.2.0/64: Warming up",
                "release/construction/v0.2.0/64",
                "Benchmarking release/construction/v0.3.0/64: Warming up",
            ],
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing Criterion completion observations", result.stderr)

    def test_unexpected_release_workload_is_rejected(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64"],
            ["Benchmarking release/unknown/v0.2.0/64: Warming up"],
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unexpected Criterion progress observation", result.stderr)

    def test_same_version_comparison_is_rejected(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64"],
            [],
            versions=("v0.3.0", "v0.3.0"),
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("versions must be distinct", result.stderr)

    def test_single_version_is_rejected(self) -> None:
        result = self.run_streamer(
            ["release/construction\t64"],
            [],
            versions=("v0.3.0",),
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("versions must be distinct", result.stderr)

    def test_workflow_uses_absolute_closed_output_and_six_phases(self) -> None:
        workflow = WORKFLOW.read_text(encoding="utf-8")
        run_job = workflow.split("  benchmark-run:\n", 1)[1]
        self.assertIn(
            'CARGO_TARGET_DIR="${PWD}/target/release-comparison"', run_job
        )
        self.assertEqual(
            run_job.count('CARGO_TARGET_DIR="${PWD}/target/release-comparison"'),
            2,
        )
        self.assertNotIn("CARGO_TARGET_DIR=target/release-comparison", run_job)
        self.assertEqual(
            run_job.count(
                'CRITERION_HOME="${PWD}/target/release-comparison/criterion"'
            ),
            1,
        )
        self.assertIn("python3 benchmarks/stream_criterion_progress.py", run_job)
        self.assertIn("if [[ -f benchmark-release-delta-v0.2.0.md ]]", run_job)
        self.assertIn("if [[ -f benchmark-release-delta-v0.3.0.md ]]", run_job)
        for phase in range(1, 7):
            self.assertIn(f"[{phase}/6]", run_job)

    def test_workflow_renders_a_table_per_baseline(self) -> None:
        workflow = WORKFLOW.read_text(encoding="utf-8")
        run_job = workflow.split("  benchmark-run:\n", 1)[1]
        self.assertEqual(run_job.count("render_criterion_delta.py"), 2)
        self.assertIn("--other-version v0.3.0", run_job)
        self.assertIn("--other-version v0.2.0", run_job)
        self.assertEqual(run_job.count("--baseline v0.2.0"), 1)
        self.assertEqual(run_job.count("--baseline v0.3.0"), 1)
        self.assertIn("--schema champ-trie-paired-raw-v3", run_job)


if __name__ == "__main__":
    unittest.main()
