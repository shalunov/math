#!/usr/bin/env python3
"""Strict rebuild and separate replay for the complete Edition XII A.5.3 proof."""
from pathlib import Path
import argparse, os, re, subprocess, sys

ROOT = Path(__file__).resolve().parent
FLAGS = ["--trust=0", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true"]

def require(v, msg):
    if not v:
        raise SystemExit(msg)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mathlib", type=Path, required=True, help="built pinned Mathlib git checkout")
    ap.add_argument("--work", type=Path, required=True, help="fresh directory")
    ap.add_argument("--six", action="store_true", help="also export and run six checkers")
    args = ap.parse_args()
    work, mathlib = args.work.resolve(), args.mathlib.resolve()
    os.chdir(ROOT)
    subprocess.run(["sha256sum", "--check", "--quiet", "sources.sha256"], check=True)
    if Path("SHA256SUMS").exists():
        subprocess.run(["sha256sum", "--check", "--quiet", "SHA256SUMS"], check=True)
    libs = []
    for row in Path("pins.tsv").read_text().splitlines():
        name, rev, _ = row.split("\t")
        pkg = mathlib if name == "mathlib" else mathlib / ".lake/packages" / name
        got = subprocess.check_output(["git", "-C", pkg, "rev-parse", "HEAD"], text=True).strip()
        require(got == rev, f"wrong revision of {name}: {got}")
        libs.append(str(pkg / ".lake/build/lib/lean"))
    edges, mods = [], set()
    for f in Path("build-order.txt").read_text().splitlines():
        mod = f[:-5].replace("/", ".")
        require(mod not in mods, "duplicate module " + mod)
        text = (ROOT / "src" / f).read_text()
        for d in re.findall(r"^(?:public )?import ([\w.]+)", text, re.M):
            require(d in mods or d.startswith("Mathlib."), "out-of-order dependency " + d)
            edges.append(mod + "\t" + d)
        mods.add(mod)
    require(edges == Path("imports.tsv").read_text().splitlines(), "direct imports differ")
    require(len(mods) == 22 and "G53Main" in mods, "module inventory mismatch")
    work.mkdir(parents=True, exist_ok=False)
    obj = work / "obj"
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1",
               IU_MATHLIB_ROOT=str(mathlib), IU_MATHLIB_LEAN_PATH=os.pathsep.join(libs))
    print("PINS_AND_DIRECT_IMPORTS_OK", flush=True)
    with (work / "strict.log").open("w") as log:
        subprocess.run(["bash", "checks/strict.sh", obj], env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT)
    report = (work / "strict.log").read_text()
    print(report, end="", flush=True)
    audited = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", report, re.M)
    expected = set(re.findall(r"^#print axioms (\S+)", Path("checks/Contract.lean").read_text(), re.M))
    require(len(expected) == 13 and {n for n, _ in audited} == expected, "incomplete audit")
    for n, ax in audited:
        require(set(ax.split(", ")) == {"propext","Classical.choice","Quot.sound"}, "axioms " + n)
    env["LEAN_PATH"] = os.pathsep.join([str(obj)] + libs)
    physical = subprocess.check_output(["lean", *FLAGS, "checks/Closure.lean"], env=env, text=True)
    expected = [m for file in ("mathlib", "other") for m in
                Path("evidence/" + file + ".txt").read_text().splitlines()]
    require(sorted(physical.splitlines()) == sorted(expected), "physical import closure differs")
    print("AXIOMS_AND_CLOSURE_OK", len(expected), flush=True)
    if args.six:
        subprocess.run([sys.executable, "-u", "checks/export.py", work / "export"], env=env, check=True)
    print("A53_OK", flush=True)

if __name__ == "__main__":
    main()
