#!/usr/bin/env python3
"""Source-level proof hygiene for the PriorityGames library.

Checks, with no Lean build needed:

1. No escape hatches in `PriorityGames/`: `sorry`, `admit`, `native_decide`, `decide +native`,
   `axiom` declarations, `unsafe`, `implemented_by`, `extern`, `debug.skipKernelTC`.
   Comments and string literals are ignored. `lake build --wfail` and the axiom audits catch
   `sorry` again at the kernel level; this check fails fast and names the line.
2. Import discipline between the packages of MILESTONES.md, section 3 (Lake does not restrict
   imports between libraries of one package).
3. Every library root `PriorityGames/<Lib>.lean` imports exactly the files under
   `PriorityGames/<Lib>/`, in the format of `lake exe mk_all --lib PriorityGames/<Lib>`;
   `PriorityGamesTest.lean` does the same for `PriorityGamesTest/`; and `PriorityGames.lean`
   imports every library root.

Run from the repository root: `python3 scripts/check_hygiene.py`. Exit status 1 on any failure.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "PriorityGames"
TESTS = ROOT / "PriorityGamesTest"

# The packages of MILESTONES.md, section 3, in dependency order.
LIBS = ["Meta", "Statements", "Abstract", "Categorical", "Lob", "Arith", "Install", "Literal"]

# Packages each package may import from this repository.
INTERNAL: dict[str, set[str]] = {
    "Meta": set(),
    "Statements": {"Meta"},
    "Abstract": {"Meta", "Statements"},
    "Categorical": {"Meta", "Statements"},
    # Owner decision of 2026-12-06 (M13): Lob reuses the run and checker lemmas of Abstract.
    "Lob": {"Meta", "Statements", "Abstract"},
    # Owner decision of 2026-12-07 (M18): Arith reuses the reader lemmas of Abstract.
    # Owner decision of 2026-12-07 (M19): Arith reuses the syntax and encoding lemmas of Lob.
    "Arith": {"Meta", "Statements", "Abstract", "Lob"},
    "Install": {"Meta", "Statements", "Abstract", "Categorical", "Lob", "Arith"},
    "Literal": {"Meta", "Statements", "Abstract", "Categorical", "Lob", "Arith", "Install"},
}

# External modules: an import is allowed when it equals, or is a submodule of, a listed prefix.
CORE = ["Init", "Lean", "Std"]
MATHLIB = CORE + ["Batteries", "Aesop", "Qq", "Mathlib"]
# Decision D5: `Statements` and `Lob` use Foundation's syntax, never its provability.
FOUNDATION_SYNTAX = [
    "Foundation.Vorspiel",
    "Foundation.Logic",
    "Foundation.Syntax",
    "Foundation.FirstOrder.Syntax",
]
EXTERNAL: dict[str, list[str]] = {
    "Meta": CORE,
    "Statements": MATHLIB + FOUNDATION_SYNTAX,
    "Abstract": MATHLIB,
    "Categorical": MATHLIB,
    "Lob": MATHLIB + FOUNDATION_SYNTAX,
    "Arith": MATHLIB + ["Foundation"],
    "Install": MATHLIB + ["Foundation"],
    "Literal": MATHLIB + ["Foundation"],
}

# Per-file exceptions to `EXTERNAL`. The Phase 5 statements name Peano arithmetic (decision 2,
# M17a): only that file of `Statements` may import the module defining `𝗣𝗔`.
FILE_EXTERNAL: dict[str, list[str]] = {
    "PriorityGames/Statements/Claims/Phase5.lean": ["Foundation.FirstOrder.Arithmetic.Schemata"],
}

FORBIDDEN = [
    (re.compile(r"(?<![\w.'])sorry(?![\w'])"), "`sorry`"),
    (re.compile(r"(?<![\w.'])admit(?![\w'])"), "`admit`"),
    (re.compile(r"(?<![\w.'])native_decide(?![\w'])"), "`native_decide`"),
    (re.compile(r"\+native(?![\w'])"), "`decide +native`"),
    (re.compile(r"(?<![\w.'])unsafe(?![\w'])"), "`unsafe`"),
    (re.compile(r"(?<![\w.'])implemented_by(?![\w'])"), "`implemented_by`"),
    (re.compile(r"(?<![\w.'])extern(?![\w'])"), "`extern`"),
    (re.compile(r"debug\.skipKernelTC"), "`debug.skipKernelTC`"),
    (
        re.compile(
            r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?"
            r"(?:(?:private|protected|noncomputable)[ \t]+)*axiom(?![\w'])",
            re.MULTILINE,
        ),
        "an `axiom` declaration",
    ),
]

IMPORT_RE = re.compile(r"^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+([\w.«»']+)", re.MULTILINE)


def strip_comments_and_strings(text: str) -> str:
    """Blank out comments and string literals, keeping line structure for error positions."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    in_line_comment = in_string = False
    while i < n:
        c = text[i]
        two = text[i : i + 2]
        if in_line_comment:
            if c == "\n":
                in_line_comment = False
                out.append(c)
            else:
                out.append(" ")
            i += 1
        elif depth > 0:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append(c if c == "\n" else " ")
                i += 1
        elif in_string:
            if c == "\\" and i + 1 < n:
                out.append("  " if text[i + 1] != "\n" else " \n")
                i += 2
                continue
            if c == '"':
                in_string = False
            out.append(c if c == "\n" else " ")
            i += 1
        elif two == "--":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def lib_of(module: str) -> str | None:
    parts = module.split(".")
    if len(parts) >= 2 and parts[0] == "PriorityGames" and parts[1] in LIBS:
        return parts[1]
    return None


def allowed_external(module: str, prefixes: list[str]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def header_imports(code: str) -> list[tuple[int, str]]:
    """Imports in the file header, with 1-based line numbers. Comments must already be stripped."""
    imports = []
    for match in IMPORT_RE.finditer(code):
        line = code.count("\n", 0, match.start()) + 1
        imports.append((line, match.group(1)))
    return imports


def check_forbidden(path: Path, code: str, errors: list[str]) -> None:
    rel = path.relative_to(ROOT)
    for pattern, what in FORBIDDEN:
        for match in pattern.finditer(code):
            line = code.count("\n", 0, match.start()) + 1
            errors.append(f"{rel}:{line}: forbidden {what}")


def check_imports(path: Path, lib: str, code: str, errors: list[str]) -> None:
    rel = path.relative_to(ROOT)
    for line, imported in header_imports(code):
        if imported.startswith("PriorityGames"):
            target = lib_of(imported)
            if target is None:
                errors.append(f"{rel}:{line}: `{lib}` may not import `{imported}`")
            elif target != lib and target not in INTERNAL[lib]:
                errors.append(
                    f"{rel}:{line}: package `{lib}` may not import package `{target}` "
                    f"(`{imported}`); allowed: {sorted(INTERNAL[lib]) or 'none'}"
                )
        elif not allowed_external(imported, EXTERNAL[lib] + FILE_EXTERNAL.get(str(rel), [])):
            errors.append(
                f"{rel}:{line}: package `{lib}` may not import `{imported}`; "
                f"allowed prefixes: {', '.join(EXTERNAL[lib])}"
            )


def expected_root(folder: Path) -> str:
    """The root file `lake exe mk_all --lib <folder>` would write (plain style)."""
    modules = sorted(module_name(p) for p in folder.rglob("*.lean"))
    return "".join(f"import {m}\n" for m in modules)


def check_roots(errors: list[str]) -> None:
    for lib in LIBS:
        root = SRC / f"{lib}.lean"
        if not (SRC / lib).is_dir():
            errors.append(f"PriorityGames/{lib}/: missing package directory")
            continue
        expected = expected_root(SRC / lib)
        if not root.exists():
            errors.append(f"PriorityGames/{lib}.lean: missing library root")
        elif root.read_text(encoding="utf-8") != expected:
            errors.append(
                f"PriorityGames/{lib}.lean: out of date; it must import exactly the files under "
                f"PriorityGames/{lib}/ (run `lake exe mk_all --lib PriorityGames/{lib}`)"
            )
    tests = ROOT / "PriorityGamesTest.lean"
    if not tests.exists() or tests.read_text(encoding="utf-8") != expected_root(TESTS):
        errors.append(
            "PriorityGamesTest.lean: missing or out of date; it must import exactly the files "
            "under PriorityGamesTest/ (run `lake exe mk_all --lib PriorityGamesTest`)"
        )
    umbrella = ROOT / "PriorityGames.lean"
    if not umbrella.exists():
        errors.append("PriorityGames.lean: missing")
        return
    imported = {m for _, m in header_imports(strip_comments_and_strings(umbrella.read_text()))}
    for lib in LIBS:
        if f"PriorityGames.{lib}" not in imported:
            errors.append(f"PriorityGames.lean: does not import `PriorityGames.{lib}`")


def main() -> int:
    errors: list[str] = []
    files = sorted(SRC.rglob("*.lean"))
    for path in files:
        code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        check_forbidden(path, code, errors)
        lib = lib_of(module_name(path))
        if lib is not None:
            check_imports(path, lib, code, errors)
    check_roots(errors)
    for error in errors:
        print(f"error: {error}")
    if errors:
        print(f"check_hygiene: {len(errors)} problem(s) in {len(files)} file(s)")
        return 1
    print(f"check_hygiene: OK ({len(files)} files under PriorityGames/)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
