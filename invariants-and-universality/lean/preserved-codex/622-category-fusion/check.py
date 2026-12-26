#!/usr/bin/env python3
"""Strict isolated build, named kernel checks, and a second fresh import of the new delta only."""
import hashlib, json, os, pathlib, re, subprocess, sys, tempfile
Path=pathlib.Path
root=Path(__file__).resolve().parent
prior,public=map(lambda p:Path(p).resolve(),sys.argv[1:3])
modules=["IU622Correspondence","IU622Dense","IU622Tree","IU622Embedding","IU622Mycielski","IU622Omission","IU622CodeChoice","IU622Arity","IU622Board","IU622Response","IU622Horizontal","IU622KU","IU622Joint","IU622Compact","IU622Perfect","IU622Cardinal","IU622FusionAudit"]
pinned=[["IU823Sem","invariants-and-universality/lean/preserved-codex/823/src/IU823Sem.lean","cbe1f725be043e444e5f16257b3625948aee1e46","4cb6f50c726d314ff74e493964bbcfde26fc9b3f7353d0ee11c8d014f5164577"],["IU823Def","invariants-and-universality/lean/preserved-codex/823/src/IU823Def.lean","590329502d94524a0f5e310e65634da085d601c2","10493a889a5726900be8d571989af845ad28865df50437004d4bfcdcc2d3d9d2"],["IU823LogicFO","invariants-and-universality/lean/preserved-codex/823/src/IU823LogicFO.lean","f1d5c945d1f4ab8b11a8af43592fa0671de8864c","5b15212e3b6f11a9d5a48f0e7a3828e18716bc75f43190081ef11209cce7191b"],["IU823Tac","invariants-and-universality/lean/preserved-codex/823/src/IU823Tac.lean","fbab570149ef30650115948853feb036fbb24dd0","1a8c3f139869261eb50ffc862cb955b949a53eb93b18a3313692bfc04bd8448b"],["IU823Ord","invariants-and-universality/lean/preserved-codex/823/src/IU823Ord.lean","0aacf3510308f6da722fa3ab4dee36abf358e2ee","5a8f02cdbae1a204c06d44f23bd343a32fdbd94847249ccafa54104c9a2ba5cd"],["IU823IterFO","invariants-and-universality/lean/preserved-codex/823/src/IU823IterFO.lean","4f665897eb7e04d1a05bf33e2e8eb68e8c9d2740","f8b0c09d73519d4d4adc4cf58538323459cbe5f3f4eba07d5ad7894c9917e926"],["IU823Pair","invariants-and-universality/lean/preserved-codex/823/src/IU823Pair.lean","c337d5733c2f308800504325a1af84f53e937f04","0e5430bb8d66e6b1aacc9d61a458b1bcb71a057e457fd9bbb3bd8f31e7d8571d"],["IU823Functions","invariants-and-universality/lean/preserved-codex/823/src/IU823Functions.lean","4118a61b37cb5d19c2829739b2ba75c1d3599904","c17a687e881057b07f3dc9d0ddc92bcf8cda407721703680d17cde803fb54e15"],["IU823Machine","invariants-and-universality/lean/preserved-codex/823/src/IU823Machine.lean","79cb20afce8c94ab8deb4f48557ab46aa69cda13","4a6eb097d84ad16001e248dd46bb1b735389170a4c8b3bd69d0d6edd7a41f5a2"],["IU823Finite","invariants-and-universality/lean/preserved-codex/823/src/IU823Finite.lean","4500f2b836ac0909f461bc6bff4677ac3b94c74e","6ea99d63de44585b6e4807f954e00d393959537a840b4bec771fb312956abe16"],["IU823PC","invariants-and-universality/lean/preserved-codex/823/src/IU823PC.lean","0c2ff0ca0af4bbe16e8edc6e58d14934ce67111f","c7b5e7d46b42caf2aa4b2cebf0b110939b776ed9fc436af6586d942ba0b9f654"],["IU823Ops","invariants-and-universality/lean/preserved-codex/823/src/IU823Ops.lean","ba310a8c62d5ab6e1dc7586002a79a0ccc935655","73488dc40854e9aee42e4352e5d82dc6dfb2e70192cd473aa62b442829a06362"],["IU823Real","invariants-and-universality/lean/preserved-codex/823/src/IU823Real.lean","5efb79e40a770da1efc09dc8f4bf46e5dc627636","8c12acb3be63c034cef8ea79e9d127fd29c0fc9a2712dcd0c21ac3137380c563"],["IU823Join","invariants-and-universality/lean/preserved-codex/823/src/IU823Join.lean","0e3e373a79c7ee683a3ed7f7d6badf1860d970aa","ccfcb16090a6be6f4290dcdf1babdbfd1215f85341028a1ec532bb3898b76532"],["IU823WordsFO","invariants-and-universality/lean/preserved-codex/823/src/IU823WordsFO.lean","7302a803b688a7a8c343dfecd85630608e43e35e","c4d29db54477a633bf20d42cd3dffafe962728cbc22eeb082f10a736061239fc"],["IU823Game","invariants-and-universality/lean/preserved-codex/823/src/IU823Game.lean","30837ef7650427f6b7d20ba69038cc237fa2ef87","3f64a077c84f804c83e3a978f8d2d518fd55ccb2d27af0696713b20555d6b0e7"],["IU823Runs","invariants-and-universality/lean/preserved-codex/823/src/IU823Runs.lean","7b6a56a7b72c29f69524da3679e1b03cf1116ad1","35dd2ce235f5c72dee898706fa0caf371155f5274adf3ce8228893976b6f9e76"]]
flags=["--trust=0","-j1","-DwarningAsError=true","-DautoImplicit=false","-DrelaxedAutoImplicit=false"]
records=[]
def sha(s):
    return hashlib.sha256(s).hexdigest()
def inventory(file):
    data=file.read_bytes()
    assert data.endswith(b"\n")
    return dict(file=file.name,bytes=len(data),sha256=sha(data),
        git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
        imports=re.findall('^import (.*)$',data.decode(),flags=re.MULTILINE))
def cmd(*args,stdin=None):
    result=subprocess.run(list(args),cwd=work,env=env,input=stdin,capture_output=True)
    entry=dict(command=list(args),status=result.returncode,stdout=result.stdout.decode(),stderr=result.stderr.decode())
    if stdin is not None: entry["stdin"]=stdin.decode()
    records.append(entry)
    print(" ".join(args),"exit",result.returncode,flush=True)
    if result.returncode:
        print(entry['stdout'][-3000:],entry['stderr'][-3000:])
        raise SystemExit(result.returncode)
    return entry["stdout"]
def check_names(data,receipt):
    names=re.findall("^#print axioms (.*)$",data.decode(),flags=re.MULTILINE)
    rows=re.findall("^'([^']+)' (.*)$",receipt,flags=re.MULTILINE)
    assert len(names)==len(set(names))==141 and [n for n,r in rows]==names
    for name,r in rows:
        if r=="does not depend on any axioms": continue
        assert r.startswith("depends on axioms: [") and r.endswith("]"),(name,r)
        assert set(r.split("[")[1][:-1].split(", ")) <= {"propext","Quot.sound","Classical.choice"}
prior_sha="4effaf399d6fd1f2a4dd166e3c207a3ffda6f1aab0bb19efd47bbfec464a8e8e"
old=json.loads((prior/'receipts.json').read_text())['sources']
assert len(old)==15
previous = prior/'IU622-verified-internal-aggregation.zip'
if previous.exists(): assert sha(previous.read_bytes())==prior_sha
imports=[]
with tempfile.TemporaryDirectory(prefix='iu622-fusion-') as temp:
    work=Path(temp)
    env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=str(work))
    def use(base,entry,rev,path):
        file=entry['file']
        assert inventory(base/file)==entry
        assert all(x in used for x in entry["imports"])
        used.add(file[:-5])
        obj=(base/file).with_suffix('.olean')
        (work/obj.name).symlink_to(obj)
        imports.append({**entry,'revision':rev,'path':path,'olean_sha256':sha(obj.read_bytes())})
    used={'Lean'}
    for entry in old[:-1]:
        cohen=entry['file']=="CohenModel.lean"
        use(prior,entry,"20c85d4946d403a572a096174cfb6f3b859b6839" if cohen else "d2ea88cabffc3b2f3ad094d927bb1affed06cfad",
            'invariants-and-universality/lean/preserved-codex/'+('16410-scoped/' if cohen else '622-internal/')+entry['file'])
    assert old[-1]['file']=="IU622Audit.lean"
    for mod,path,blob,digest in pinned:
        e=inventory(public/(mod+'.lean'))
        assert e['git_blob']==blob and e['sha256']==digest
        use(public,e,"c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32",path)
    new=[]
    for mod in modules:
        file=root/(mod+'.lean')
        item=inventory(file)
        assert all(x in used for x in item["imports"])
        used.add(mod)
        data=file.read_bytes()
        assert not re.search(rb'\b(?:axiom|opaque|unsafe|sorry|admit)\b',re.sub(rb'/\-[\s\S]*?\-/|--[^\n]*',b'',data))
        new.append(item)
        (work/file.name).write_bytes(data)
    assert "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in cmd("lean","--version")
    for mod in modules:
        output=cmd("lean",*flags,"-o",mod+".olean",mod+".lean")
    audit=(work/'IU622FusionAudit.lean').read_bytes()
    check_names(audit,output)
    for mod in modules:
        cmd("leanchecker","--verbose",mod)
    again=cmd("lean",*flags,"--stdin",stdin=audit)
    check_names(audit,again)
    assert output==again
manifest=dict(repo="https://github.com/shalunov/math",manuscript_revision="6fcbf322f7427c66d562949b1380a8b2cf5c36c9",
    manuscript_file="invariants-and-universality/Source/Choice-on-Quotients.tex",
    manuscript_blob="63ec319ed6295e03f9e68cec7e45691162bf90e3",manuscript_lines=[[97,124],[150,193]],
    mathlib_pin="56a005855ea17e0b0958f73ec801ae140b0a1679",mathlib_imports=[],
    unchanged_prior_archive_sha256=prior_sha,prior_unimported_audit=old[-1],
    readonly_imports_in_order=imports,new_sources_in_order=new,script_sha256=sha(Path(__file__).read_bytes()))
dest=root/'manifest.json'
dest.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n")
out=dict(profile="§6.2.2 partial, no printed endpoint",manifest_sha256=sha(dest.read_bytes()),
    environment={"LEAN_NUM_THREADS":"1","LEAN_PATH":"empty temporary directory populated with only the listed olean imports and new sources"},
    runs=records)
dest=root/'receipts.json'
dest.write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n")
print("passed",len(records),"commands, 141 named axioms audits twice, receipts SHA256",sha(dest.read_bytes()))
