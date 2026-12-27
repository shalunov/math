import hashlib
import pathlib
import re

root = pathlib.Path(".")
r = root / "receipts"
run = (r / "compile.log").read_text()
fresh = (r / "import.log").read_text()
kernel = (r / "kernel.log").read_text()
mods = sorted(root.glob("IU631*.lean"))
assert len(mods) == 6
strict = "lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true"
for path in [*root.glob("*.lean"), *pathlib.Path("../../src").glob("*.lean"),
             *pathlib.Path("..").glob("*.lean"), root / "category.tsv", pathlib.Path("../../Choice-on-Quotients.tex")]:
    assert hashlib.sha256(path.read_bytes()).hexdigest() + "  " + str(path) in run, path
for path in mods:
    assert strict + " -o " + path.stem + ".olean " + path.name in run, path
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", path.read_text()), path
assert strict + " CheckConclusion.lean" in run
assert "All new modules compiled, exit 0" in run and "Fresh client passed, exit 0" in run
assert "All named modules replayed, exit 0" in run
assert not re.search(r"(error|warning)(\(|:)", fresh + run + kernel)
assert sorted(re.findall(r"^replaying (\S+)", kernel, re.M)) == [p.stem for p in mods]
names = re.findall(r"^#print axioms (\S+)", (root / "CheckConclusion.lean").read_text(), re.M)
assert len(names) == len(set(names)) == 2 + sum(len(re.findall(r"^theorem ",p.read_text(),re.M)) for p in mods)
ax = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",fresh)
empty = re.findall(r"'([^']+)' does not depend on any axioms",fresh)
assert sorted(names) == sorted([n for n,_ in ax] + empty)
trusted = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for n, values in ax:
    used = {a.strip().removesuffix(".{u}") for a in values.split(",")}
    assert used <= trusted, (n, used)
    seen.update(used)
print("All input and client hashes agree with the strict compiler receipt.")
print("Strict build and fresh client passed for", len(mods), "new modules.")
print("Named leanchecker replay passed for", len(mods), "new modules.")
print("All", len(names), "named theorem axiom reports verified including 2 public imports,", len(empty), "axiom-free.")
print("Observed", sorted(seen))
