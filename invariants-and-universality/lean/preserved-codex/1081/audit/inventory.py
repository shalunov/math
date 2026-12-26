#!/usr/bin/env python3
"""Generate or check the exact source closure with Lean's header parser.

From the source bundle, with pinned Lean on PATH and IU_MATHLIB set (env.sh):

  python3 audit/inventory.py --workspace /workspace
  python3 audit/inventory.py --checkout REPO [--fixed-checkout SECOND_REPO]

Generation uses the §10.8.2 source receipt and flat workspace sources.
Verification reads the bundled manifest, recomputes the import DAG and
checks every byte against the current source or the local Git objects.
The checkout may contain both revisions. No network access is needed.
"""
import argparse
import csv
from functools import cache
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

BUNDLE = Path(__file__).resolve().parents[1]
ROOT = "IUAll1081"
BASE = "82903b205a993e1e8a71ee65e5aea1df28e53111"
FIXED = "109106462002c994ec83910e5de2da654e3cef9e"
FIXED_DIR = "invariants-and-universality/lean/preserved-codex/1082/src"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PRIOR = "7b94f22d6a69036f073616367ce9c7147327647473b83ffa5a99a686007c75b7"
FIELDS = "order kind module path git_revision git_blob sha256 bytes direct_imports".split()


def require(ok, detail):
    if not ok:
        raise SystemExit(f"Verification failed at {detail}")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest()


def read_tsv(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def write_tsv(path, fields, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def command(*args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


@cache
def prefix():
    return Path(command("lean", "--print-prefix")).resolve()


def arguments(strict=False):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--workspace", type=Path, help="original flat workspace")
    mode.add_argument("--checkout", type=Path, help="local shalunov/math checkout")
    parser.add_argument("--fixed-checkout", type=Path, help="optional §10.8.2 checkout")
    parser.add_argument("--root", default=ROOT, help="a test root restricts the manifest")
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--mathlib", type=Path, default=os.environ.get("IU_MATHLIB"))
    if strict:
        parser.add_argument("work", type=Path, nargs="?", help="new empty build directory")
        parser.add_argument("--reuse-public", action="store_true",
                            help="verify and copy the prior workspace objects")
        parser.add_argument("--dry-run", action="store_true", help="validate inputs only")
    else:
        parser.add_argument("--check", action="store_true", help="verify without writing")
    args = parser.parse_args()
    if not args.manifest and args.root != ROOT:
        parser.error("supply a distinct --manifest path for a test root")
    args.manifest = args.manifest or BUNDLE / "receipts/modules.tsv"
    if args.workspace:
        args.workspace = args.workspace.resolve()
        args.receipts = args.workspace / "delivery/Section-10.8.2/receipts"
        args.mathlib = args.mathlib or args.workspace / "mathlib"
    if not args.mathlib:
        parser.error("source audit/env.sh MATHLIB or pass --mathlib MATHLIB")
    args.mathlib = args.mathlib.resolve()
    require(command("lean", "--githash") == LEAN, "Lean commit")
    require(command("git", "-C", args.mathlib, "rev-parse", "HEAD") == MATHLIB, "Mathlib commit")
    args.packages = [args.mathlib] + sorted(p for p in
        (args.mathlib / ".lake/packages").iterdir() if p.is_dir())
    return args


def providers(args):
    if args.workspace:
        prior = args.receipts / "modules.tsv"
        require(sha(prior.read_bytes()) == PRIOR, prior)
        rows = read_tsv(prior)
        for r in rows:
            fixed = r["kind"] == "new"
            r["git_revision"] = FIXED if fixed else BASE
            if fixed:
                r["path"] = f"{FIXED_DIR}/{r['module']}.lean"
    else:
        rows = [r for r in read_tsv(args.manifest) if r["kind"] == "public"]
    result = {}
    for r in rows:
        m, rev = r["module"], r["git_revision"]
        path = Path(r["path"])
        require(rev in (BASE, FIXED) and re.fullmatch(r"\w+", m) and m not in result, m)
        require(path.name == m + ".lean" and ".." not in path.parts and
                path.parts[:2] == ("invariants-and-universality", "lean"), path)
        if rev == FIXED:
            require(path.parent.as_posix() == FIXED_DIR, path)
        result[m] = r
    return result


def public_source(args, r):
    rev, path = r["git_revision"], r["path"]
    if args.workspace:
        src = args.workspace / ("src" if rev == FIXED else "deps") / Path(path).name
        data = src.read_bytes()
    else:
        repo = (args.fixed_checkout if rev == FIXED else None) or args.checkout
        src = repo / path
        data = src.read_bytes() if src.is_file() else b""
        if sha(data) != r["sha256"]:
            # Read only locally available objects, including when the checkout is partial.
            env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="",
                       GIT_TERMINAL_PROMPT="0", GIT_NO_REPLACE_OBJECTS="1")
            data = subprocess.check_output(["git", "-C", repo, "cat-file", "blob",
                                            f"{rev}:{path}"], env=env)
    require((blob(data), sha(data)) == (r["git_blob"], r["sha256"]), path)
    return data


def imports(src, roots, source):
    """Convert resolved filenames to module names and reject shadowed providers."""
    flag, var = ("--src-deps", "LEAN_SRC_PATH") if source else ("--deps", "LEAN_PATH")
    env = dict(os.environ)
    env[var] = os.pathsep.join(map(str, roots))
    builtin = prefix()
    dirs = list(roots) + ([builtin / "src/lean/lake", builtin / "src/lean"] if source
                          else [builtin / "lib/lean"])
    dirs.sort(key=lambda p: len(p.parts), reverse=True)
    names = []
    output = command(builtin / "bin/lean", flag, src.name, env=env, cwd=src.parent)
    for line in dict.fromkeys(output.splitlines()):  # Lean can report Init twice.
        p = Path(line).resolve()
        root = next((d for d in dirs if p.is_relative_to(d)), None)
        require(root is not None and p.is_file(), f"{src.name} -> {line}")
        rel = p.relative_to(root)
        matches = [d / rel for d in dirs if (d / rel).is_file()]
        require(matches == [p], f"{src.name} -> {rel} has providers {matches}")
        names.append(".".join(rel.with_suffix("").parts))
    return names


def inventory(args, src, generate=False):
    old = providers(args)
    new = {p.stem: p for p in sorted((BUNDLE / "src").glob("IUAll*.lean"))}
    require(args.root in new and not old.keys() & new.keys(), "source names and root")
    for m, r in old.items():
        (src / f"{m}.lean").write_bytes(public_source(args, r))
    for m, p in new.items():
        (src / f"{m}.lean").write_bytes(p.read_bytes())
    direct, active = {}, set()

    def visit(m):
        if m in direct:
            return
        require(m not in active, f"cyclic import of {m}")
        active.add(m)
        deps = imports(src / f"{m}.lean", [src, *args.packages], True)
        if m in old:
            require(deps == old[m]["direct_imports"].split(), f"{m} public imports")
        for n in deps:
            if n in old or n in new:
                visit(n)
            else:
                require(n.split(".")[0] in {"Init", "Lean", "Std", "Mathlib", "Batteries"},
                        f"unknown dependency {m} -> {n}")
        active.remove(m)
        direct[m] = deps

    visit(args.root)
    if args.root == ROOT:
        require(new.keys() <= direct.keys(), f"unreachable sources {new.keys() - direct.keys()}")
    order = [m for m in old if m in direct] + [m for m in direct if m in new]
    rows, done = [], set()
    for i, m in enumerate(order, 1):
        require(set(direct[m]) & direct.keys() <= done, f"out-of-order module {m}")
        data = (src / f"{m}.lean").read_bytes()
        r = old.get(m)
        rows.append(dict(order=str(i), kind="public" if r else "new", module=m,
                         path=r["path"] if r else f"src/{m}.lean",
                         git_revision=r["git_revision"] if r else "-",
                         git_blob=blob(data), sha256=sha(data), bytes=str(len(data)),
                         direct_imports=" ".join(direct[m])))
        done.add(m)
    if generate:
        write_tsv(args.manifest, FIELDS, rows)
    saved = read_tsv(args.manifest)
    require(len(rows) == len(saved), f"manifest length {args.manifest}")
    for row, prev in zip(rows, saved):
        if row != prev:
            fields = [k for k in FIELDS if row[k] != prev.get(k)]
            require(False, f"{row['module']} {fields} changed in {args.manifest}")
    print(f"{args.root}: {len(done & old.keys())} public, {len(done & new.keys())} new, "
          f"{sum(map(len, direct.values()))} direct imports. Manifest {args.manifest}", flush=True)
    return rows


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as directory:
        inventory(args, Path(directory).resolve(), bool(args.workspace and not args.check))
