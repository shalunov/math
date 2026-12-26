#!/usr/bin/env python3
"""Verify the current 4.35 port. For the 4.33.1 release see README.md."""
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ENDPOINTS = ("Paper3.Pass6.strictThermalPressure", "Paper3.Palomar.strictThermalPressure")


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def check(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Hash mismatch: {path}")


def verify_inputs():
    check(ROOT / "lake-manifest.json", "521a5ab8d8d63d64363439441b2ca3f557c89d17deed4238769a4f65c04c2d42")
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise SystemExit("Expected Lean 4.35.0")
    if output("lake", "env", "lean", "--githash") != LEAN:
        raise SystemExit("Unexpected Lean compiler")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        path = ROOT / manifest["packagesDir"] / package["name"]
        if (output("git", "-C", path, "rev-parse", "HEAD") != package["rev"]
                or output("git", "-C", path, "status", "--porcelain")):
            raise SystemExit(f"Unexpected checkout: {path}")

    ledger = SRC / "SHA256SUMS"
    check(ledger, "fb33d643e2ada2eeef0c2e76fb7464550249b62d412bfb92710c6b09d5349ae3")
    hashes = {name: sha for sha, name in
              (line.split("  ", 1) for line in ledger.read_text().splitlines())}
    with (ROOT / "SOURCE-PORT.tsv").open() as file:
        port = {row["file"]: row for row in csv.DictReader(file, delimiter="\t")}
    with (ROOT / "CURRENT-PORT.tsv").open() as file:
        for row in csv.DictReader(file, delimiter="\t"):
            name = row["file"]
            if (hashes[name] != row["ported_sha256"] or
                    any(row[k] != port[name][k] for k in ("release_sha256", "ported_sha256"))):
                raise SystemExit(f"Broken provenance: {name}")
            hashes[name] = row["current_sha256"]
    if set(hashes) != {str(p.relative_to(SRC)) for p in SRC.rglob("*.lean")}:
        raise SystemExit("Source inventory mismatch")
    for name, sha in hashes.items():
        check(SRC / name, sha)
    print(f"Checked {len(hashes)} current sources and all dependency pins.", flush=True)


def main():
    verify_inputs()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import Solution\n" + "".join(f"#print axioms {n}\n" for n in ENDPOINTS))
        report = output("lake", "env", "lean", audit)
        print(report, flush=True)
        for name in ENDPOINTS:
            match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            if not match or set(map(str.strip, match[1].split(","))) != {
                    "propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"Unexpected axiom closure for {name}")
    subprocess.run(["lake", "env", "leanchecker", "-v", "Pass6StrictThermalPressure", "Solution"],
                   cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
