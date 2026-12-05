#!/usr/bin/env python3
"""Extract the manuscript's Appendix H Python listings into `manuscript/source/*.py`.

Each listing in Appendix H is the complete file named above it (`\\noindent\\texttt{<name>}`
followed by an `implementation` environment). This script writes every listing verbatim.

Run from the repository root:

    python3 scripts/extract_listings.py           # (re)write manuscript/source/*.py
    python3 scripts/extract_listings.py --check   # exit 1 if any file differs from its listing

The data files `cde-names.json.gz` and `link-receipt.json` are not printed in the manuscript;
`manuscript/README.md` explains how `install.py` regenerates them.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "manuscript" / "manuscript.tex"
OUT = ROOT / "manuscript" / "source"

EXPECTED = ["runtime.py", "definitions.py", "assembly.py", "arith.py", "install.py",
            "proofwords.py", "division.py", "read_names.py", "wirecheck.py", "check.py"]

LISTING = re.compile(
    r"\\noindent\\texttt\{([^}]*)\}\n\\begin\{implementation\}\n(.*?)\\end\{implementation\}",
    re.S,
)


def listings(text: str) -> list[tuple[str, str]]:
    found = [(m.group(1).replace("\\_", "_"), m.group(2)) for m in LISTING.finditer(text)]
    names = [name for name, _ in found]
    if names != EXPECTED:
        sys.exit(f"extract_listings: unexpected listings {names}, expected {EXPECTED}")
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true",
                        help="compare the files with the listings instead of writing them")
    args = parser.parse_args()

    found = listings(TEX.read_text(encoding="utf-8"))
    if args.check:
        stale = [name for name, body in found
                 if not (OUT / name).exists()
                 or (OUT / name).read_text(encoding="utf-8") != body]
        for name in stale:
            print(f"error: manuscript/source/{name} differs from its listing in manuscript.tex")
        if stale:
            return 1
        print(f"extract_listings: OK ({len(found)} files match manuscript.tex)")
        return 0

    OUT.mkdir(parents=True, exist_ok=True)
    for name, body in found:
        (OUT / name).write_text(body, encoding="utf-8")
        print(f"wrote manuscript/source/{name} ({body.count(chr(10))} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
