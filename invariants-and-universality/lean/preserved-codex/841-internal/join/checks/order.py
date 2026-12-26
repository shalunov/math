from pathlib import Path
import graphlib,re
imports={f.stem:re.findall(r'^import (\w+)',f.read_text(),re.M) for f in sorted(Path('work').glob('*.lean'))}
order=graphlib.TopologicalSorter({k:set(v)&set(imports) for k,v in imports.items()})
for k in order.static_order(): print(k)
