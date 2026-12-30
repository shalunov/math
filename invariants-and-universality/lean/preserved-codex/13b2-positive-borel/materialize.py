"""Materialize the exact public source closure of §13.B.2."""
import argparse
import csv
import hashlib
from pathlib import Path

COUNT = 5859
PACKAGE = Path("invariants-and-universality/lean/preserved-codex/13b2-positive-borel")
HEADER = ["module", "source_path", "git_blob", "source_sha256",
          "recorded_object_sha256", "ordered_imports_excluding_Init"]

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

def git_blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("repo", type=Path, help="public shalunov/math checkout")
    args.add_argument("output", type=Path, help="new source directory")
    a = args.parse_args()
    repo = a.repo.resolve()
    manifest = Path(__file__).resolve().with_name("SOURCE-ORDER.tsv")
    with manifest.open(newline="", encoding="utf-8") as f:
        rows = list(csv.reader(f, delimiter="\t"))
    require(rows[0] == HEADER, "manifest schema")
    rows = rows[1:]
    require(len(rows) == COUNT and rows[-1][0] == "B2OwnUnpadMain", "closure count")
    seen = set()
    data = {}
    new = 0
    for row in rows:
        require(len(row) == len(HEADER), "manifest row")
        name, loc, blob, source, obj, imports = row
        require(name.isidentifier() and name not in seen, "invalid or duplicate module")
        p = Path(loc)
        require(not p.is_absolute() and ".." not in p.parts and
                p.name == name + ".lean" and
                p.is_relative_to(Path("invariants-and-universality/lean")), name)
        full = (repo / p).resolve()
        require(full.is_relative_to(repo), name + ": source path escapes checkout")
        if p.is_relative_to(PACKAGE / "src"):
            new += 1
        require(all(x in seen or x.startswith("Mathlib.")
                    for x in imports.split(",") if x), name + ": order")
        b = full.read_bytes()
        require(hashlib.sha256(b).hexdigest() == source and
                git_blob(b) == blob, name + ": source identity")
        seen.add(name)
        data[name] = b
    require(new == 2841, "new provider count")
    a.output.mkdir(exist_ok=False)
    for name, b in data.items():
        with (a.output / (name + ".lean")).open("xb") as f:
            f.write(b)
    print(f"Verified and materialized {len(data)} Lean sources "
          f"({COUNT-new} existing public paths, {new} package sources)")

if __name__ == "__main__":
    main()
