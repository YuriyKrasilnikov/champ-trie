from __future__ import annotations

import hashlib
import shutil
import subprocess
import sys
import unittest
import uuid
from pathlib import Path


REPOSITORY = Path(__file__).resolve().parent.parent
SCRIPT = REPOSITORY / "benchmarks" / "lockfile_passport.py"
WORKFLOW = REPOSITORY / ".github" / "workflows" / "benchmarks.yml"
SCRATCH_ROOT = REPOSITORY / "target" / "check-work"


class LockfilePassportTests(unittest.TestCase):
    def setUp(self) -> None:
        SCRATCH_ROOT.mkdir(parents=True, exist_ok=True)
        self.scratch = SCRATCH_ROOT / f"lockfile-passport-test-{uuid.uuid4().hex}"
        self.scratch.mkdir()
        self.lockfile = self.scratch / "Cargo.lock"

    def tearDown(self) -> None:
        shutil.rmtree(self.scratch)

    def run_script(self, prefix: str, *packages: str) -> subprocess.CompletedProcess[str]:
        command = [sys.executable, str(SCRIPT), str(self.lockfile), "--prefix", prefix]
        for package in packages:
            command += ["--package", package]
        return subprocess.run(command, check=False, text=True, capture_output=True)

    def test_reports_the_resolved_version_source_and_checksum(self) -> None:
        self.lockfile.write_text(
            "version = 4\n\n"
            '[[package]]\nname = "safe-bump"\nversion = "0.3.3"\n'
            'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
            'checksum = "abc123"\n',
            encoding="utf-8",
        )
        result = self.run_script("crate", "safe-bump")
        self.assertEqual(result.returncode, 0, result.stderr)
        digest = hashlib.sha256(self.lockfile.read_bytes()).hexdigest()
        self.assertEqual(
            result.stdout.splitlines(),
            [
                f"crate_lockfile_sha256={digest}",
                "crate_safe_bump_1_version=0.3.3",
                "crate_safe_bump_1_source=registry+"
                "https://github.com/rust-lang/crates.io-index",
                "crate_safe_bump_1_checksum=abc123",
            ],
        )

    def test_reports_every_matching_entry_including_a_path_dependency(self) -> None:
        self.lockfile.write_text(
            "version = 4\n\n"
            '[[package]]\nname = "champ-trie"\nversion = "0.2.0"\n'
            'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
            'checksum = "old"\n\n'
            '[[package]]\nname = "champ-trie"\nversion = "0.3.0"\n'
            'dependencies = ["safe-bump 0.3.3"]\n\n'
            '[[package]]\nname = "safe-bump"\nversion = "0.3.3"\n'
            'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
            'checksum = "new"\n',
            encoding="utf-8",
        )
        result = self.run_script("release_comparison", "safe-bump", "champ-trie")
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertIn("release_comparison_champ_trie_1_version=0.2.0", lines)
        self.assertIn("release_comparison_champ_trie_2_version=0.3.0", lines)
        self.assertIn("release_comparison_champ_trie_2_source=path", lines)
        self.assertIn("release_comparison_champ_trie_2_checksum=none", lines)
        self.assertIn("release_comparison_safe_bump_1_version=0.3.3", lines)
        self.assertIn("release_comparison_safe_bump_1_checksum=new", lines)

    def test_fails_when_no_matching_package_is_resolved(self) -> None:
        self.lockfile.write_text(
            'version = 4\n\n[[package]]\nname = "memchr"\nversion = "2.8.0"\n',
            encoding="utf-8",
        )
        result = self.run_script("crate", "safe-bump")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("no safe-bump package resolved", result.stderr)

    def test_workflow_reads_both_lockfiles_instead_of_a_fixed_version(self) -> None:
        workflow = WORKFLOW.read_text(encoding="utf-8")
        self.assertNotIn("safe_bump_ref", workflow)
        self.assertIn("python3 benchmarks/lockfile_passport.py Cargo.lock", workflow)
        self.assertIn(
            "benchmarks/release-comparison/Cargo.lock", workflow
        )
        self.assertIn("--package safe-bump --package champ-trie", workflow)


if __name__ == "__main__":
    unittest.main()
