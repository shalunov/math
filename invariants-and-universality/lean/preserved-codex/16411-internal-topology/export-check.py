"""Check the named theorem, donor use and axiom set in Lean's JSON export."""
import collections
import json
import sys

names = {0: ''}
axioms, theorems = set(), set()
kinds = collections.Counter()
with open(sys.argv[1], encoding='utf-8') as f:
    meta = json.loads(next(f))['meta']
    if meta['lean']['githash'] != 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc':
        raise SystemExit('Wrong Lean revision')
    for line in f:
        if '"ie":' in line or '"il":' in line:
            continue
        obj = json.loads(line)
        if 'in' in obj:
            info = obj.get('str') or obj['num']
            parent = names[info['pre']]
            part = info.get('str', str(info.get('i')))
            names[obj['in']] = (parent + '.' if parent else '') + part
            continue
        for kind, info in obj.items():
            kinds[kind] += 1
            if isinstance(info, dict) and info.get('isUnsafe'):
                raise SystemExit('Unsafe declaration in export')
            if kind == 'axiom':
                axioms.add(names[info['name']])
            if kind == 'thm' and 'value' in info:
                theorems.add(names[info['name']])

print('Export records', dict(kinds))
print('Exported axioms', sorted(axioms))
if axioms != {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit('Unexpected axioms')
wanted = ["IU16411.Top."+s for s in ("powers","Grid.weight","Grid.sin","Grid.initial","pointwise",
    "Base.small","factors","Scale.quotient","Scale.classes","Uniform.metric","Uniform.weight","Steps.roster")]
wanted.append("IU16411.internal_topology")
if sys.argv[2] == 'topology':
    wanted+=["IU16411.Top.pullback","IU16411.Top.pseudometric_refinement"]
    if "IU16411.beyond_metrizable_same_models" in theorems:
        raise SystemExit("Unexpected comparison proof in the topology-only check")
else:
    wanted+=["IU16411.internal_comparison","IU16411.model_transfer",
        "IU16410.Hull.prepare","IU16410.forcing_of_realization","IU16410.MetricInputs.toSources",
        "IU16410.negativeSources_of_central","IU16411.beyond_metrizable_same_models",
        "IU16410.fixed_cardinal_consistency_contrast"]
    if sys.argv[2] == 'whole':
        wanted+=["IU16411.beyond_metrizable_hosts_conditional","IU16411.beyond_metrizable_hosts_16411",
            "InvariantsUniversality.OmittedGroup.Metric.central_involution_nonseparation",
            "InvariantsUniversality.OmittedGroup.fixedK_metrizableSIN_positive"]
for name in wanted:
    if name not in theorems:
        raise SystemExit("Missing named proof " + name)
    print("Proof present",name)
