"""Check the identities of theorem roots in a Lean 3.1.0 NDJSON export."""
import json
import sys

names = {0: ""}
proofs = {}
axioms = set()
targets = set(sys.argv[2:])
with open(sys.argv[1], 'rb') as stream:
    meta = json.loads(next(stream))['meta']
    print('Lean', meta['lean']['version'], meta['lean']['githash'])
    print('Exporter', meta['exporter']['name'], meta['exporter']['version'])
    for row in stream:
        if not row.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
            continue
        record = json.loads(row)
        if 'in' in record:
            part = record.get('str') or record['num']
            pre = names[part['pre']]
            atom = part['str'] if 'str' in part else str(part['i'])
            names[record['in']] = (pre + '.' if pre else '') + atom
        elif 'thm' in record:
            thm = record['thm']
            name = names[thm['name']]
            if name in targets:
                proofs[name] = (thm['type'], thm['value'])
        else:
            axioms.add(names[record['axiom']['name']])
if axioms != {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit('unexpected axioms ' + repr(sorted(axioms)))
if not targets or targets != proofs.keys():
    raise SystemExit('missing theorem bodies ' + repr(sorted(targets - proofs.keys())))
print('Axioms', *sorted(axioms))
for name in sorted(proofs):
    print(name, 'type', proofs[name][0], 'proof', proofs[name][1])
