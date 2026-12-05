#!/usr/bin/env python3
"""Check that the blueprint lists every numbered item of the manuscript.

Reads `blueprint/src/content.tex` and checks that:

1. the theorem-like environments are exactly the 35 numbered items of the manuscript, in its
   order and with the right kinds, so that the blueprint's single counter reproduces the
   manuscript's numbering (Definition 1 to Proposition 35);
2. each item has its expected `\\label` and is followed by a `\\milestones{...}` line;
3. every `\\uses{...}` names an existing label and the dependency graph has no cycle.

Run from the repository root: `python3 scripts/check_blueprint.py`. Exit status 1 on failure.

With `--lean-decls PATH`, it also writes every name given in a `\\lean{...}` command to PATH, one
per line, for `lake exe checkdecls PATH` to check against the built library (CI does this after
`lake build`). This replaces the `blueprint/lean_decls` file that `leanblueprint web` writes, so
the check needs no LaTeX toolchain.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONTENT = ROOT / "blueprint" / "src" / "content.tex"

# (number, kind, label) for every numbered item of the manuscript.
ITEMS = [
    (1, "definition", "def:menu-source-budget"),
    (2, "theorem", "thm:main"),
    (3, "definition", "def:open-game"),
    (4, "definition", "def:observed-play"),
    (5, "proposition", "prop:exposure"),
    (6, "proposition", "prop:encounter"),
    (7, "proposition", "prop:source-inspection"),
    (8, "proposition", "prop:literal-retraction"),
    (9, "definition", "def:certificate"),
    (10, "lemma", "lem:change-of-source"),
    (11, "proposition", "prop:leaf-support"),
    (12, "proposition", "prop:ret-soundness"),
    (13, "proposition", "prop:conservative-support"),
    (14, "proposition", "prop:action-adequacy"),
    (15, "proposition", "prop:protection"),
    (16, "lemma", "lem:positive-branches"),
    (17, "lemma", "lem:half-budget-lifting"),
    (18, "theorem", "thm:log-certificates"),
    (19, "corollary", "cor:first-word-lengths"),
    (20, "corollary", "cor:common-first-choice"),
    (21, "theorem", "thm:finite-support"),
    (22, "theorem", "thm:order-of-quantifiers"),
    (23, "corollary", "cor:least-cutoff"),
    (24, "proposition", "prop:comb-lower-bound"),
    (25, "lemma", "lem:uniform-access"),
    (26, "lemma", "lem:conservative-elaboration"),
    (27, "theorem", "thm:contextual-cutoff"),
    (28, "corollary", "cor:ha-trace-sections"),
    (29, "proposition", "prop:fixed-endpoint"),
    (30, "definition", "def:designer-game"),
    (31, "proposition", "prop:designer-incentives"),
    (32, "proposition", "prop:erasure"),
    (33, "proposition", "prop:bounded-quotation"),
    (34, "lemma", "lem:compared-closure"),
    (35, "proposition", "prop:trace-adequacy"),
]

KINDS = {"definition", "theorem", "proposition", "lemma", "corollary"}
LEAN = re.compile(r"\\lean\{([^}]*)\}")
TOKEN = re.compile(
    r"\\(begin|end)\{(\w+\*?)\}|\\(label|uses|milestones)\{([^}]*)\}",
    re.DOTALL,
)


def strip_comments(text: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", text)


class Item:
    def __init__(self, kind: str, line: int) -> None:
        self.kind = kind
        self.line = line
        self.label: str | None = None
        self.uses: list[str] = []
        self.milestones: str | None = None


def parse(text: str) -> list[Item]:
    items: list[Item] = []
    stack: list[str] = []
    for match in TOKEN.finditer(text):
        line = text.count("\n", 0, match.start()) + 1
        if match.group(1) == "begin":
            env = match.group(2)
            stack.append(env)
            if env in KINDS:
                items.append(Item(env, line))
        elif match.group(1) == "end":
            if stack:
                stack.pop()
        else:
            command, arg = match.group(3), match.group(4)
            current = items[-1] if items else None
            if current is None:
                continue
            if command == "label" and stack and stack[-1] in KINDS and current.label is None:
                current.label = arg.strip()
            elif command == "uses":
                current.uses += [u.strip() for u in arg.split(",") if u.strip()]
            elif command == "milestones" and not stack:
                current.milestones = " ".join(arg.split())
    return items


def find_cycle(graph: dict[str, list[str]]) -> list[str] | None:
    WHITE, GREY, BLACK = 0, 1, 2
    colour = {node: WHITE for node in graph}
    path: list[str] = []

    def visit(node: str) -> list[str] | None:
        colour[node] = GREY
        path.append(node)
        for nxt in graph.get(node, []):
            if colour.get(nxt) == GREY:
                return path[path.index(nxt) :] + [nxt]
            if colour.get(nxt) == WHITE:
                cycle = visit(nxt)
                if cycle:
                    return cycle
        path.pop()
        colour[node] = BLACK
        return None

    for node in graph:
        if colour[node] == WHITE:
            cycle = visit(node)
            if cycle:
                return cycle
    return None


def lean_names(text: str) -> list[str]:
    """Every name in a `\\lean{...}` command, in order of appearance, without duplicates."""
    names: list[str] = []
    for match in LEAN.finditer(text):
        for name in match.group(1).split(","):
            name = name.strip()
            if name and name not in names:
                names.append(name)
    return names


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--lean-decls",
        type=Path,
        metavar="PATH",
        help="also write the names of all \\lean{...} commands to PATH, for `lake exe checkdecls`",
    )
    args = parser.parse_args()

    errors: list[str] = []
    text = strip_comments(CONTENT.read_text(encoding="utf-8"))
    items = parse(text)
    rel = CONTENT.relative_to(ROOT)

    if len(items) != len(ITEMS):
        errors.append(f"{rel}: {len(items)} numbered environments, expected {len(ITEMS)}")
    for (number, kind, label), item in zip(ITEMS, items):
        where = f"{rel}:{item.line}"
        if item.kind != kind or item.label != label:
            errors.append(
                f"{where}: item {number} should be `{kind}` labelled `{label}`, "
                f"found `{item.kind}` labelled `{item.label}`"
            )
        if not item.milestones:
            errors.append(f"{where}: item {number} has no \\milestones line after it")

    labels = {item.label for item in items if item.label}
    graph: dict[str, list[str]] = {}
    for item in items:
        if not item.label:
            continue
        graph[item.label] = item.uses
        for used in item.uses:
            if used == item.label:
                errors.append(f"{rel}:{item.line}: `{item.label}` uses itself")
            elif used not in labels:
                errors.append(f"{rel}:{item.line}: `{item.label}` uses unknown label `{used}`")
    cycle = find_cycle(graph)
    if cycle:
        errors.append(f"{rel}: dependency cycle: {' -> '.join(cycle)}")

    for error in errors:
        print(f"error: {error}")
    if errors:
        print(f"check_blueprint: {len(errors)} problem(s)")
        return 1
    edges = sum(len(v) for v in graph.values())
    print(f"check_blueprint: OK ({len(items)} numbered items, {edges} dependency edges)")
    if args.lean_decls is not None:
        names = lean_names(text)
        args.lean_decls.parent.mkdir(parents=True, exist_ok=True)
        args.lean_decls.write_text("".join(f"{name}\n" for name in names), encoding="utf-8")
        print(f"check_blueprint: wrote {len(names)} \\lean name(s) to {args.lean_decls}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
