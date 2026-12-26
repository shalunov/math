import re,pathlib
P=pathlib.Path
modules=P('new-order.txt').read_text().splitlines()
public=[t.split('\t')[0] for t in P('order.tsv').read_text().splitlines()[1:]]
origin=["IU823FO.Model","IU823FO.N","IU823FO.Real","IU823FO.degree","IU823FO.join","IU823FO.TLe","IU823FO.AD","IU823FO.D.formula","IU823FO.Machine.degree_order_iff","IU823FO.printed_eventual_membership_8_2_3"]
out=['import IU222Scope','open Lean','set_option maxHeartbeats 6000000','run_cmd do','  let env ← getEnv','  let mods := env.header.moduleNames','  for m in mods do','    if m.toString.startsWith "IU" || m == `CohenModel then','      IO.println s!"MODULE {m}"']
for v in origin:
 out += [f'  let some idx ← pure (env.getModuleIdxFor? `{v}) | throwError "missing {v}"',f'  IO.println s!"PUBLIC {v} {{mods[idx.toNat]!}}"']
for m in modules:
 out += ['run_cmd do','  let env ← getEnv','  let mods := env.header.moduleNames']
 for name in re.findall('^(?:theorem|def|structure) ([^ (\n{]+)',P(m+'.lean').read_text(),re.M):
  n='IU222FO.'+name
  out += [f'  let some ix ← pure (env.getModuleIdxFor? `{n}) | throwError "missing {n}"', f'  unless mods[ix.toNat]! == `{m} do throwError "origin {n}"',f'  IO.println s!"OWN {n} {{mods[ix.toNat]!}}"']
out+=['  for k in [:mods.size] do','    if mods[k]!.toString.startsWith "IU222" then','      for c in env.header.moduleData[k]!.constants do','        let n := c.name','        let deps ← collectAxioms n','        for ax in deps do','          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do','            throwError "unexpected axiom {ax} in {n}"','        IO.println s!"AUDITED {mods[k]!} {n} {deps}"','']
for m in modules:
 for n in re.findall('^theorem ([^ (\n{]+)',P(m+'.lean').read_text(),re.M):
  out += ['#check @IU222FO.'+n,'#print axioms IU222FO.'+n]
for n in 'FairFacts FiniteSlices Sections CaptureFor Captured Unordered Decomposition Fixed Partition Singleton Essential'.split():
 out += ['#print IU222FO.'+n]
P('Audit.lean').write_text('\n'.join(out)+'\n')
