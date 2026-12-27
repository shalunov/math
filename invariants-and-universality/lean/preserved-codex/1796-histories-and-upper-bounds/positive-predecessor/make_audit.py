from pathlib import Path
import re
src=Path('src')
names=[]
mods=[]
p=src/'PositiveProducts1796.lean'
while p.exists():
    mods.insert(0,p.stem)
    p=src/(p.read_text().splitlines()[0].split()[1]+'.lean')
assert p.stem=='DenseSubgroup16411'
assert len(mods)==40 and len(set(mods))==40
for m in mods:
    names.extend(['IU1796.Ground.'+s for s in re.findall(r'^theorem ([^ \n]+)',(src/(m+'.lean')).read_text(),re.M)])
assert len(names)==160
cmds=''.join(f'#check {n}\n#print axioms {n}\n' for n in names)
audit="""import PositiveProducts1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000

"""+cmds+"""
open Lean in
run_cmd do
  let env ← getEnv
  let proofModules := #[NAMES]
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut total : Nat := 0
  let modNames := env.header.moduleNames
  unless env.header.trustLevel == 0 do throwError "Expected trust level zero"
  logInfo m!"Trust level {env.header.trustLevel}"
  for (decl, ci) in env.constants do
    let some i := env.getModuleIdxFor? decl | continue
    let mod := modNames[i.toNat]!
    unless proofModules.contains mod do continue
    if ci.isUnsafe then throwError "Unsafe declaration {decl}"
    let ax ← collectAxioms decl
    for a in ax do
      unless standard.contains a do throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"Checked {mod} {decl} {ax}"
    seen := seen.insert mod
    total := total + 1
  for m in proofModules do
    unless seen.contains m do throwError "Missing proof module {m}"
  logInfo m!"Axiom audit passed on {total} new declarations across {proofModules.size} modules"
  for m in modNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {m} imports {deps}"
""".replace('NAMES',', '.join('`'+m for m in mods))
(src/'AuditPositive1796.lean').write_text(audit)
Path('manifest/theorems.txt').write_text('\n'.join(names)+'\n')
Path('manifest/new-order.txt').write_text('\n'.join(mods+['AuditPositive1796'])+'\n')
