#!/usr/bin/env python3
"""Plan source-only Lean replays from exact public recorded source mappings.

This is a static planner, not a kernel verification. It never executes Lean,
Lake, package scripts, or shell commands. Proposed shell commands are printed
only after all selected project imports are resolved without conflicting
source identities. It reads committed Git blobs, not working-tree files.
"""
import argparse, collections, hashlib, json, os, pathlib, posixpath, re, shlex, subprocess, sys

PREFIX='invariants-and-universality/lean/'
STOCK={'Mathlib','Init','Lean','Std','Lake','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Cli'}
MOD=re.compile(r'^[A-Za-z_][A-Za-z0-9_\u0080-\uffff]*(?:\.[A-Za-z_][A-Za-z0-9_\u0080-\uffff]*)*$')
HASH=re.compile(r'^[0-9a-f]{40}$')
SHA=re.compile(r'^[0-9a-f]{64}$')
class Repo:
 def __init__(self, root, rev):
  self.root=root
  self.rev=self.git('rev-parse',rev+'^{commit}').strip()
  self.files={}
  for line in self.git('-c','core.quotepath=false','ls-tree','-r',self.rev,PREFIX).splitlines():
   meta,p=line.split('\t',1); mode,kind,oid=meta.split();
   if kind=='blob' and mode in ('100644','100755'):self.files[p[len(PREFIX):]]=oid
  self.proc=subprocess.Popen(['git','-C',root,'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
  self.cache={};self.man_cache={};self.import_cache={}; self.paths_by_oid=collections.defaultdict(list); self.by_basename=collections.defaultdict(list)
  for path,oid in self.files.items():
   if path.endswith('.lean'):
    self.paths_by_oid[oid].append(path);self.by_basename[path.rsplit('/',1)[-1]].append(path)
 def git(self,*args): return subprocess.check_output(['git','-C',self.root,*args],text=True)
 def read(self,p):
  oid=self.files[p]
  if oid not in self.cache:
   self.proc.stdin.write((oid+'\n').encode());self.proc.stdin.flush();head=self.proc.stdout.readline().split()
   if len(head)!=3 or head[1]!=b'blob':raise ValueError('missing blob '+p)
   n=int(head[2]); data=self.proc.stdout.read(n); self.proc.stdout.read(1)
   self.cache[oid]=data
  return self.cache[oid]
 def close(self):self.proc.stdin.close();self.proc.wait()
 def imports(self,p):
  oid=self.files[p]
  if oid in self.import_cache:return self.import_cache[oid]
  # Strip nested block comments and line comments, then inspect header import
  # commands only. Any nonstandard module syntax is rejected, not guessed.
  s=self.read(p).decode('utf-8-sig'); i=0; depth=0; clean=[]
  while i<len(s):
   if s.startswith('/-',i):depth+=1;i+=2;continue
   if depth:
    if s.startswith('-/',i):depth-=1;i+=2;continue
    if s[i]=='\n':clean.append('\n')
    i+=1;continue
   if s.startswith('--',i):
    j=s.find('\n',i);i=len(s) if j<0 else j;continue
   clean.append(s[i]); i+=1
   # Stop once a reasonable header window has been read; later source lines
   # are not used to infer imports. Large module doc comments remain supported.
   if len(clean)>150000:break
  out=[]
  for l in ''.join(clean).splitlines():
   l=l.strip()
   if not l or l in ('module','prelude'):continue
   m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)',l)
   if not m:break
   mods=m.group(1).split()
   if not all(MOD.fullmatch(x) for x in mods):raise ValueError('unsupported import syntax '+p+': '+l)
   out.extend(mods)
  self.import_cache[oid]=tuple(out);return tuple(out)

def package(p):
 parts=p.split('/'); return '/'.join(parts[:2]) if parts[0].startswith('preserved-') else parts[0]
def candidates(repo,pkg):
 for p in repo.files:
  if not p.startswith(pkg+'/'):continue
  name=p.rsplit('/',1)[-1].lower()
  if ('.tsv' in name or (re.search(r'(source|order|provider|closure|import|manifest|pins|modules|delivery|dependencies)',name) and ('.txt' in name or name.endswith('.sha256') or name in ('order','new-order') or name.endswith('.order')))):
   yield p

def resolve(repo, manifest, raw, pkg):
 raw=raw.strip().strip('`"\'')
 if raw.startswith(PREFIX): opts=[raw[len(PREFIX):]]
 elif raw.startswith('lean/'):opts=[raw[5:]]
 elif raw.startswith('/'):return None
 else:opts=[raw,posixpath.join(posixpath.dirname(manifest),raw),posixpath.join(pkg,raw)]
 valid=[]
 for q in opts:
  q=posixpath.normpath(q)
  if q in repo.files and q.endswith('.lean') and q not in valid:valid.append(q)
 if not valid and not raw.startswith('/'):
  matches=[p for p in repo.by_basename.get(raw.rsplit('/',1)[-1],[]) if p.startswith(pkg+'/') and p.endswith('/'+raw)]
  if len({repo.files[p] for p in matches})==1:valid=matches
 if len({repo.files[x] for x in valid})!=1:return None
 return valid[0] if valid else None

def parse(repo,path,pkg):
 if path in repo.man_cache:return repo.man_cache[path]
 pkg=package(path)
 rows=[]
 if path.endswith('/providers.json.part-001'):
  parts=sorted(q for q in repo.files if q.startswith(path[:-3]))
  for mod,revision,raw,sha,oid,imports in json.loads(b''.join(repo.read(q) for q in parts)):
   q=resolve(repo,path,raw,pkg)
   if q is None or repo.files[q]!=oid or hashlib.sha256(repo.read(q)).hexdigest()!=sha:continue
   rows.append((mod,q,path))
  repo.man_cache[path]=rows;return rows
 data=repo.read(path)
 try:lines=data.decode('utf-8-sig').splitlines()
 except UnicodeDecodeError:return []
 header=None
 for line in lines:
  if not line or line.startswith('#'):continue
  fs=line.split('\t') if '\t' in line else line.strip().split()
  if not fs:continue
  norm=[re.sub('[^a-z]','',x.lower()) for x in fs]
  if (any(x in ('module','logicalmodule','modulename','logicalname') for x in norm) or (any(x in ('path','source','repositorypath','publicpath') for x in norm) and any(x in ('sha','sha256','sourcesha256','gitblob','sourcegitblob') for x in norm))) and not any(x.endswith('.lean') for x in fs):
   header=norm;continue
  paths=[(i,x) for i,x in enumerate(fs) if x.strip('`"\'').endswith('.lean')]
  gitcols=[i for i,x in enumerate(header or []) if x in ('gitblob','sourcegitblob','sourceblob','blob','sourcegitsha','sourcegit','gitsha','sourcegitobject','git')]
  pins={fs[i] for i in gitcols if i<len(fs) and HASH.fullmatch(fs[i])}
  if header is None:
   pins={x for x in fs if HASH.fullmatch(x) and x in repo.paths_by_oid}
  if len(pins)>1:continue
  mi=next((i for i,x in enumerate(header or []) if x in ('module','logicalmodule','modulename','logicalname')),None)
  shacols=[i for i,x in enumerate(header or []) if x in ('sourcesha','sha','sha256','sourcesha256')]
  source_shas={fs[i] for i in shacols if i<len(fs) and SHA.fullmatch(fs[i])}
  if header is None and ((len(fs)==2 and (fs[0].endswith('.lean') or fs[1].endswith('.lean'))) or (MOD.fullmatch(fs[0]) and len(fs)>1 and SHA.fullmatch(fs[1]))):source_shas={fs[1] if SHA.fullmatch(fs[1]) else fs[0]}
  if not paths and len(fs) in (1,2) and 'order' in path.rsplit('/',1)[-1].lower():
   mod=fs[-1]; numbered_ok=len(fs)==1 or fs[0].rstrip('.').isdigit()
   if numbered_ok and MOD.fullmatch(mod):
    suffix='/'+mod.replace('.','/')+'.lean'
    matches=[q for q in repo.by_basename.get(suffix.rsplit('/',1)[-1],[]) if q.startswith(pkg+'/') and q.endswith(suffix)]
    if len({repo.files[q] for q in matches})==1:
     rows.append((mod,sorted(matches,key=lambda q:(not q.startswith(posixpath.dirname(path)+'/'),len(q),q))[0],path))
    continue
  potential=[]
  for j0,raw in paths:
   q=resolve(repo,path,raw,pkg)
   if q is not None:potential.append((j0,q))
  if pins:
   potential=[(j,q) for j,q in potential if repo.files[q] in pins]
   if not potential:
    potential=[(len(fs),q) for q in repo.paths_by_oid.get(next(iter(pins)),[])]
  elif not potential and source_shas and paths:
   potential=[(j,q) for j,raw in paths for q in repo.by_basename.get(raw.rsplit('/',1)[-1],[]) if hashlib.sha256(repo.read(q)).hexdigest() in source_shas]
  elif not potential and source_shas and ((mi is not None and mi<len(fs) and MOD.fullmatch(fs[mi])) or (header is None and MOD.fullmatch(fs[0]))):
   suffix='/'+fs[mi if mi is not None else 0].replace('.','/')+'.lean'
   potential=[(len(fs),q) for q in repo.by_basename.get(suffix.rsplit('/',1)[-1],[]) if q.endswith(suffix) and hashlib.sha256(repo.read(q)).hexdigest() in source_shas]
  if source_shas:potential=[(j,q) for j,q in potential if hashlib.sha256(repo.read(q)).hexdigest() in source_shas]
  if len({repo.files[q] for j,q in potential})!=1:continue
  j,p=sorted(potential,key=lambda jq:(not jq[1].startswith(pkg+'/'),jq[0],len(jq[1]),jq[1]))[0]
  # Prefer a named logical-module column. Without one, only accept an exact
  # module name paired with the path, or a single path-only order entry.
  mi=next((i for i,x in enumerate(header or []) if x in ('module','logicalmodule','modulename','logicalname')),None)
  if mi is not None and mi<len(fs):mod=fs[mi]
  elif len(fs)==1 or (len(fs)==2 and source_shas) or (header is not None and (pins or source_shas) and paths):mod=pathlib.PurePosixPath(fs[j] if j<len(fs) else p).stem
  elif header is None and (pins or source_shas) and MOD.fullmatch(fs[0]):mod=fs[0]
  else:
   ms=[x for x in fs[:j] if MOD.fullmatch(x) and (p.endswith('/'+x.replace('.','/')+'.lean') or p==x.replace('.','/')+'.lean')]
   if len(set(ms))!=1:continue
   mod=ms[0]
  if mod.endswith('.lean'):mod=mod[:-5]
  if not MOD.fullmatch(mod):continue
  if mi is None and not (pins or source_shas or p.endswith('/'+mod.replace('.','/')+'.lean') or p==mod.replace('.','/')+'.lean'):continue
  if mi is not None and not (pins or source_shas or p.endswith('/'+mod.replace('.','/')+'.lean') or p==mod.replace('.','/')+'.lean'):continue
  # A manifest with a named source identity must match exactly. Historical
  # object hashes are deliberately not treated as source hashes.
  shacols=[i for i,x in enumerate(header or []) if x in ('sourcesha','sha','sha256','sourcesha256')]
  if pins and next(iter(pins))!=repo.files[p]:
   matching=repo.paths_by_oid.get(next(iter(pins)),[])
   if not matching:continue
   p=sorted(matching,key=lambda x:(not x.startswith(pkg+'/'),len(x),x))[0]
  if any(i<len(fs) and SHA.fullmatch(fs[i]) and fs[i]!=hashlib.sha256(repo.read(p)).hexdigest() for i in shacols):continue
  rows.append((mod,p,path))
 repo.man_cache[path]=rows;return rows

def package_manifests(repo,pkg):
 paths=list(candidates(repo,pkg))
 for entry in getattr(repo,'extra_manifests',{}).get(pkg,[]):
  if entry not in repo.files:raise ValueError('extra manifest absent: '+entry)
  if entry not in paths:paths.append(entry)
 # Explicit local README links can name an external package's exact manifest.
 for name in (pkg+'/README.md',pkg+'/VERIFICATION.md'):
  if name in repo.files:
   for link in re.findall(r'\]\(([^)#]+)(?:#[^)]*)?\)',repo.read(name).decode('utf-8','replace')):
    if '://' in link:continue
    path=posixpath.normpath(posixpath.join(pkg,link))
    if path in repo.files and any(w in path.rsplit('/',1)[-1].lower() for w in ('order','provider','closure','manifest','imports')) and path not in paths:paths.append(path)
 return paths

def plan(repo,rootpath):
 pkg=package(rootpath); mans=package_manifests(repo,pkg); byfile={}; groups=collections.defaultdict(list)
 for m in mans:
  for mod,p,origin in parse(repo,m,pkg):
   byfile.setdefault(p,set()).add(mod)
   groups[re.sub(r'\.part[-.]?\d+(?:\.tsv)?$','',m)].append((mod,p,origin))
 # The explicit indexed endpoint gives the path. A path not in a manifest
 # can only be treated as its basename module if no recorded mapping disagrees.
 for mod,src,oid in getattr(repo,'extra_manifests',{}).get('_providers',{}).get(pkg,[]):
  if repo.files.get(src)!=oid:raise ValueError('explicit provider pin mismatch: '+src)
  groups['explicit immutable provider identities'].append((mod,src,'Source-replay-manifests.json'))
 rootmods=byfile.get(rootpath,{pathlib.PurePosixPath(rootpath).stem})
 nominal=pathlib.PurePosixPath(rootpath).stem
 if nominal in rootmods or all(x==nominal+'.lean' or x in {'new','endpoint_source_git_blob','source_git_blob'} for x in rootmods):rootmods={nominal}
 if len(rootmods)!=1:return None,'conflicting endpoint module names'
 rootmod=next(iter(rootmods))
 if not MOD.fullmatch(rootmod):return None,'unresolved logical endpoint module name'
 def attempt(entries):
  mapping=collections.defaultdict(dict)
  for mod,p,m in entries:mapping[mod].setdefault(repo.files[p],(p,m))
  if rootmod in mapping and repo.files[rootpath] not in mapping[rootmod]:return None,'endpoint identity absent/conflicting'
  mapping[rootmod][repo.files[rootpath]]=(rootpath,'indexed endpoint')
  order=[];seen=set();active=set();stock=set()
  def visit(mod):
   if mod in seen:return
   if mod.split('.')[0] in STOCK:
    if mapping.get(mod):raise ValueError('recorded stock-library overlay '+mod+'; use package-specific source-order procedure')
    stock.add(mod);return
   if mod in active:raise ValueError('project import cycle '+mod)
   choices=mapping.get(mod,{})
   if not choices:
    # A unique source under the receiving package's own source directory is
    # an exact source-only plan at this commit, not a reconstructed object pin.
    suffix='/'+mod.replace('.','/')+'.lean'
    local=[q for q in repo.by_basename.get(suffix.rsplit('/',1)[-1],[]) if q.startswith(pkg+'/') and q.endswith(suffix)]
    if len({repo.files[q] for q in local})==1:
     q=min(local,key=lambda q:(len(q),q));choices={repo.files[q]:(q,'unique package-local source at selected commit')}
   if len(choices)!=1:raise ValueError(('missing' if not choices else 'ambiguous')+' project import '+mod)
   oid,(p,m)=next(iter(choices.items()));active.add(mod)
   for dep in repo.imports(p):visit(dep)
   active.remove(mod);seen.add(mod);order.append((mod,p,oid,m))
  try:visit(rootmod)
  except ValueError as e:return None,str(e)
  return {'endpoint':rootpath,'module':rootmod,'order':order,'stock':sorted(stock)},''
 # Rank exact recorded groups ahead of a union; never silently choose a group
 # if two successful mappings disagree on a source identity.
 good=[];last='no usable recorded source mapping'
 for entries in groups.values():
  result,error=attempt(entries)
  if result:good.append(result)
  elif error:last=error
 if good:
  signatures={tuple((x[0],x[2]) for x in g['order']) for g in good}
  if len(signatures)==1:return good[0],''
  return None,'conflicting successful manifest scopes'
 result,error=attempt([e for es in groups.values() for e in es])
 if result:return result,''
 return None,error or last

def existing_groups(repo):
 result={}
 drivers=repo.read('replay.sh').decode(),repo.read('verified/replay.sh').decode()
 for group in 'valency sparse measure transport marked ordinal group product-monge'.split():
  lane='transport-endpoints/one-target' if group=='product-monge' else group
  order=lane+('/product-monge-build-order.txt' if group=='product-monge' else '/build-order.txt')
  if order in repo.files:
   result['bash replay.sh '+group]={lane+'/'+x.strip() for x in repo.read(order).decode().splitlines() if x.strip().endswith('.lean')}
 for path in repo.files:
  if not re.fullmatch(r'verified/[^/]+-order\.tsv',path):continue
  group=path.rsplit('/',1)[-1][:-10]
  if not re.search(r'(?:[| ])'+re.escape(group)+r'(?:[|)])',drivers[1]):continue
  result['bash verified/replay.sh '+group]=set(re.findall(r'(?:^|\t)([^\t\n]+\.lean)(?=\t|\n|$)',repo.read(path).decode(),re.M))
 return result

def rows(repo):
 for line in repo.read('Recent-coverage.md').decode().splitlines():
  if not re.match(r'\| (?:\d|A\.)',line):continue
  cells=line.split(' | '); num=cells[0][2:];endpoints=[]
  for x in re.findall(r'\]\(([^)]+\.lean)(?:#[^)]*)?\)',cells[1]):
   if x not in repo.files:raise ValueError('indexed path absent at selected commit: '+x)
   if x not in endpoints:endpoints.append(x)
  command=re.findall(r'`([^`]*(?:bash|\.sh)[^`]*)`',cells[-1]);yield num,endpoints,command

def shell(repo,plans):
 print('# Generate separate isolated source/object directories for each endpoint.')
 print('# Run from the repository monograph lean/ directory with pinned Lake environment prepared.')
 print('# This is a source recompilation recipe, not the original kernel receipt.')
 print('set -euo pipefail')
 print("test \"$(lean --githash)\" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc")
 print("test \"$(git -C .lake/packages/mathlib rev-parse HEAD)\" = 56a005855ea17e0b0958f73ec801ae140b0a1679")
 print('root=$(git rev-parse --show-toplevel)')
 manifest=json.loads(repo.read('lake-manifest.json'))
 for dep in manifest['packages']:
  print('test "$(git -C '+shlex.quote('.lake/packages/'+dep['name'])+' rev-parse HEAD)" = '+shlex.quote(dep['rev']))
 stocks=sorted({m for p in plans for m in p['stock'] if m.split('.')[0] not in {'Lean','Init','Std','Lake'}})
 if stocks: print('lake build '+' '.join(map(shlex.quote,stocks)))
 print('stock=$(lake env printenv LEAN_PATH)')
 print('case "$stock" in /*) ;; *) echo "Lake LEAN_PATH must be absolute" >&2; exit 2;; esac')
 for p in plans:
  print('\n# '+p['endpoint']);print('out=$(mktemp -d "${TMPDIR:-/tmp}/iu-source-replay.XXXXXX")');print('mkdir -p "$out/src" "$out/obj"')
  for mod,src,oid,m in p['order']:
   rel=mod.replace('.','/'); dst=shlex.quote(rel+'.lean');obj=shlex.quote(rel+'.olean');d=shlex.quote(posixpath.dirname(rel) or '.')
   print(f'mkdir -p "$out/src"/{d} "$out/obj"/{d}')
   print('git -C "$root" cat-file blob '+oid+' > "$out/src"/'+dst)
   print('test "$(git hash-object "$out/src"/'+dst+')" = '+oid)
   print('LEAN_PATH="$out/obj:$stock" lean --trust=0 -j1 -R "$out/src" -o "$out/obj"/'+obj+' "$out/src"/'+dst)
  print('endpoint='+shlex.quote(p['module']))
  print('LEAN_PATH="$out/obj:$stock" leanchecker --verbose "$endpoint"')
  print('printf "Objects and sources retained in %s\\n" "$out"')

def main():
 sys.setrecursionlimit(30000)
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('result',nargs='?');ap.add_argument('--repo',default=str(pathlib.Path(__file__).resolve().parents[2]));ap.add_argument('--revision',default='HEAD');ap.add_argument('--inventory',action='store_true');ap.add_argument('--mapping',help='JSON package-to-additional-manifest map; each file must be in the selected public revision');ap.add_argument('--json',action='store_true');a=ap.parse_args()
 repo=Repo(a.repo,a.revision)
 try:
  if a.mapping:
   repo.extra_manifests=json.loads(pathlib.Path(a.mapping).read_text())
  elif 'Source-replay-manifests.json' in repo.files:
   repo.extra_manifests=json.loads(repo.read('Source-replay-manifests.json'))
  found=False
  groups=existing_groups(repo)
  for num,ends,cmd in rows(repo):
   if a.result and num not in a.result.split(','):continue
   if not a.inventory and num!=a.result:continue
   found=True; ps=[]; failures=[]
   # Prefer an existing package-independent group when its actual order
   # explicitly includes all indexed paths. Repair incomplete existing routes
   # by adding the smallest known group covering each omitted endpoint.
   if not cmd and ends:
    hits=[c for c,paths in groups.items() if set(ends)<=paths]
    if hits:cmd=[min(hits,key=lambda c:(len(groups[c]),c))]
   if cmd:
    covered=set().union(*(groups.get(c,set()) for c in cmd))
    for e in ends:
     if e not in covered:
      hits=[c for c,paths in groups.items() if e in paths]
      if hits:
       c=min(hits,key=lambda c:(len(groups[c]),c));cmd.append(c);covered.update(groups[c])
      else:failures.append('existing command has no direct order entry for '+e)
    status='existing-command' if not failures else 'partial-plan'
   elif not ends:status='unresolved';failures=['no indexed source endpoint']
   else:
    for e in ends:
     p,err=plan(repo,e)
     if p:ps.append(p)
     else:failures.append(e+': '+err)
    status='manifest-plan' if not failures else 'partial-plan' if ps else 'unresolved'
   record={'result':num,'status':status,'endpoints':ends,'existing_commands':cmd,'plans':ps,'unresolved':failures}
   if a.inventory: print(json.dumps({'result':num,'status':status,'endpoints':ends,'packages':sorted({package(x) for x in ends}),'existing_commands':cmd,'planned_modules':[len(p['order']) for p in ps],'unresolved':failures}),flush=True)
   elif a.json:print(json.dumps(record,indent=2))
   elif status=='existing-command':print('\n'.join(cmd))
   elif failures:
    print('No complete automatic replay plan. Consult the indexed package instructions and verification record.',file=sys.stderr)
    for e in failures:print(e,file=sys.stderr)
    return 2
   else:shell(repo,ps)
  if not found:ap.error('unknown numbered result')
 finally:repo.close()
 return 0
if __name__=='__main__':sys.exit(main())
