from index import *
assert all(blob(base/'src'/(m+'.lean'))==rows[m]["git_blob"] and sha(base/'src'/(m+'.lean'))==rows[m]["source_sha256"] for m in missing)
env=dict(os.environ,LEAN_PATH=str(base/'obj')+':'+os.environ['LEAN_PATH'])
print(len(old),'retained imports',flush=True)
for m in missing:
 f=base/'src'/(m+'.lean')
 o=base/'obj'/(m+'.olean')
 if o.exists():
  assert (base/'install'/(m+'.log')).is_file()
  continue
 args=['lean','-t0','-j1','-DwarningAsError=true','-R',str(base/'src'),'-o',str(o),str(f)]
 r=subprocess.run(args,env=env,capture_output=True,text=True)
 (base/'install'/(m+'.log')).write_text(str(args)+'\n'+r.stdout+r.stderr+'\nexit '+str(r.returncode))
 if r.returncode:
  print(m,(r.stdout+r.stderr)[-1200:],flush=True)
  sys.exit(r.returncode)
 print(m,'match' if sha(o)==rows[m]['olean_sha256'] else 'compiled',flush=True)
