#!/usr/bin/env python3
"""Prints the packages a Cargo.lock actually resolves, as passport lines."""

from __future__ import annotations

import argparse
import hashlib
import tomllib
from pathlib import Path


def fail(message: str) -> None:
    raise SystemExit(message)


def resolved_packages(lockfile: Path, names: frozenset[str]) -> list[dict[str, str]]:
    document = tomllib.loads(lockfile.read_text(encoding="utf-8"))
    return [
        {
            "name": entry["name"],
            "version": entry["version"],
            "source": entry.get("source", "path"),
            "checksum": entry.get("checksum", "none"),
        }
        for entry in document.get("package", [])
        if entry["name"] in names
    ]


def passport_lines(lockfile: Path, prefix: str, names: frozenset[str]) -> list[str]:
    packages = resolved_packages(lockfile, names)
    if not packages:
        fail(f"{lockfile}: no {'/'.join(sorted(names))} package resolved")
    digest = hashlib.sha256(lockfile.read_bytes()).hexdigest()
    lines = [f"{prefix}_lockfile_sha256={digest}"]
    seen: dict[str, int] = {}
    for package in packages:
        key = package["name"].replace("-", "_")
        seen[key] = seen.get(key, 0) + 1
        label = f"{prefix}_{key}_{seen[key]}"
        lines.append(f"{label}_version={package['version']}")
        lines.append(f"{label}_source={package['source']}")
        lines.append(f"{label}_checksum={package['checksum']}")
    return lines


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("lockfile", type=Path)
    parser.add_argument("--prefix", required=True)
    parser.add_argument("--package", required=True, action="append")
    args = parser.parse_args()
    for line in passport_lines(args.lockfile, args.prefix, frozenset(args.package)):
        print(line)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
