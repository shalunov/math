from pathlib import Path
import re,sys,subprocess
first,last,aud=sys.argv[1:]
modules=[]
m=last
while m!=first:
 modules.append(m)
 m=re.search(r'^import (\w+)',Path('src',m+'.lean').read_text()).group(1)
modules.reverse()
p=Path('src',aud+'.lean')
with p.open('x') as file:
 def out(s):print(s,file=file)
 out(f'''import {last}
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
''')
 for m in modules:
  for name in re.findall(r'^theorem ([a-zA-Z0-9_.]+)',Path('src',m+'.lean').read_text(),re.M):
   if m=="RealLineGroup1796":name="AxisField."+name
   out('#check IU1796.Lower.'+name)
   out('#print axioms IU1796.Lower.'+name)
 out('''
open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`'''+', `'.join(modules)+''']
  let accept := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  unless env.header.trustLevel == 0 do throwError "Nonzero trust"
  logInfo m!"Trust level {env.header.trustLevel}"
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless targets.contains mod do continue
    if info.isUnsafe then throwError "Unsafe {decl}"
    let deps ← collectAxioms decl
    for ax in deps do
      unless accept.contains ax do throwError "Unexpected axiom {ax} for {decl}"
    logInfo m!"Checked {mod} {decl} {deps}"
    found := found.insert mod
    count := count + 1
  for mod in targets do
    unless found.contains mod do throwError "Missing {mod}"
  logInfo m!"Axiom audit passed on {count} new declarations across {targets.size} modules"
  for mod in env.header.moduleNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {mod} imports {deps}"''')
subprocess.run(['./check-whole',aud],check=True)
print(Path('logs',aud+'.log').read_text().splitlines()[-2])
