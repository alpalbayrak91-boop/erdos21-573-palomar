#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verifier-First check for erdos21-573-palomar OSS community health files."""

from __future__ import annotations

from pathlib import Path
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN_BYTE = bytes([36])
REQUIRED_FILES = (
    "LICENSE",
    "README.md",
    "CODE_OF_CONDUCT.md",
    "CONTRIBUTING.md",
    ".github/ISSUE_TEMPLATE.md",
    ".github/ISSUE_TEMPLATE/bug_report.md",
    ".github/PULL_REQUEST_TEMPLATE.md",
)


class TestCommunityHealthFiles(unittest.TestCase):
    def test_01_all_required_community_files_present_and_nonempty(self) -> None:
        for rel in REQUIRED_FILES:
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing required file: {rel}")
            self.assertGreater(p.stat().st_size, 50, f"File too short: {rel}")

    def test_02_zero_ascii_36_in_added_community_files(self) -> None:
        for rel in REQUIRED_FILES[2:]:
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(FORBIDDEN_BYTE), 0, f"ASCII-36 in {rel}")

    def test_03_code_of_conduct_and_contributing_references(self) -> None:
        coc = (REPO_ROOT / "CODE_OF_CONDUCT.md").read_text(encoding="utf-8")
        self.assertIn("Contributor Covenant", coc)
        contrib = (REPO_ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")
        self.assertIn("erdos21-573-palomar", contrib)


if __name__ == "__main__":
    unittest.main()
