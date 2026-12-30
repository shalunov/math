"""Check dependency separation of the concrete receiver from the general scheme."""
import csv
from pathlib import Path
import sys

source = Path(sys.argv[1]) / "terms.tsv"
root = "FirstJump.Internal.Estimates."
with source.open() as f:
    reader = csv.reader(f, delimiter="\t")
    next(reader)
    deps = {n: (m, k, ds.split()) for m, n, k, ds in reader}
stack = [root+"coded_receiver"]
seen = set()
while stack:
    n = stack.pop()
    if n in seen:
        continue
    seen.add(n)
    stack.extend(deps[n][2])
for n in ["for_receiver","key_lower","key_outside","key_separation","separated_claim",
          "direct_separation","four_lanes","scalar_joint","repack","true_price",
          "late_prefix","early_prefix","fiber_bound","joint_average","live_match"]:
    if root+n not in seen:
        raise ValueError(f"Missing dependency {n}")
for n in ["Compatible", "Scheme", "Represents", "receive", "reject_events"]:
    if root+n in seen:
        raise ValueError(f"Unexpected dependency {n}")
print("module\tname\tkind")
for name in sorted(seen):
    print(deps[name][0],name,deps[name][1],sep="\t")
