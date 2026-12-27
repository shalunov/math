"""Record verification of the new source only. Run with the pinned Lean on PATH and LEAN_PATH=$PWD/obj."""
from pathlib import Path
import hashlib, os, re, subprocess, shlex, sys, csv
out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
assert os.environ["LEAN_PATH"] == str(Path.cwd() / 'obj')
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def run(label, cmd, inputs):
    log = out / (label + '.log')
    with log.open('x') as f:
        f.write('LEAN_PATH=$PWD/obj\n')
        for p in inputs:
            f.write(sha(p) + '  ' + str(p) + '\n')
        f.write('$ ' + shlex.join(cmd) + '\n')
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        f.write(proc.stdout)
        f.write('exit ' + str(proc.returncode) + '\n')
    print(label, proc.returncode, flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)
    return proc.stdout

base = ['lean','-t0','-j2','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-R','src']
name = 'IU8113Images'
src = 'src/'+name+'.lean'
obj = 'obj/'+name+'.olean'
rows = list(csv.DictReader(Path('pin/public.tsv').open(), delimiter='\t'))
with (out/'objects.tsv').open('x') as f:
    f.write('module\tsource_sha256\tolean_sha256\n')
    for r in rows:
        m = r['module']
        assert sha('providers/'+m+'.lean') == r['source_sha256']
        f.write(m+'\t'+r['source_sha256']+'\t'+sha('obj/'+m+'.olean')+'\n')
v = run('toolchain',['lean','--version'],['pin/lean-toolchain','pin/lake-manifest.json'])
assert 'version 4.35.0' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in Path('pin/lake-manifest.json').read_text()
run('strict',base+['-o',obj,src],[src, 'pin/public.tsv',out/'objects.tsv'])
run('kernel',base+['--run','src/Kernel8113.lean'],[src,obj,'src/Kernel8113.lean'])
audit = run('axioms',base+['src/Audit8113.lean'],[src,obj,'src/Audit8113.lean'])
assert not re.search(r'sorryAx|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler',audit)
roots = re.findall(r'^(?:theorem|def) ([\w.]+)',Path(src).read_text(),re.M)
assert all(("'"+"IU8113."+x+"'") in audit for x in roots)
allowed = {'propext','Classical.choice','Quot.sound'}
for line in re.findall(r'depends on axioms:\s*\[(.*?)\]',audit,re.S):
    assert {x.strip() for x in line.split(',')} <= allowed,line
print('OK',len(roots),'named declarations, only standard axioms')
