from pathlib import Path
import subprocess,os,json
root=Path('mathsrc').resolve()
os.environ['LEAN_SRC_PATH']=str(root)
mods={}
def visit(name):
 if name in mods:return
 path=root/(name.replace('.','/')+'.lean')
 z=subprocess.run(['lean','--src-deps',str(path)],text=True,capture_output=True)
 if z.returncode:raise RuntimeError((name,z.stderr[:900],z.stdout[-500:]))
 deps=list(dict.fromkeys('.'.join(Path(s).relative_to(root).with_suffix('').parts) for s in z.stdout.splitlines() if s.startswith(str(root)+'/')))
 for n in deps:visit(n)
 mods[name]=deps
visit('Mathlib.Basic.ExistsUnique')
Path('metadata/math-deps.json').write_text(json.dumps(mods,indent=2))
print(len(mods))
