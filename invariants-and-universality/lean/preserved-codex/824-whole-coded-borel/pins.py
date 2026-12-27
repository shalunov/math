"""Read-only review of the §8.2.4 inputs. Run with source ./env and python3 -B.
No compiler, checker, installation, extraction or network access is used.
"""
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
DEGREE = HERE.parent / 'degree'
DONOR = HERE / 'donor'
BOOK = Path('@ORIGINAL_WORKSPACE_ROOT@/scratch/brief/book/invariants-and-universality')
PUBLIC = 'invariants-and-universality/lean/preserved-codex/'
BOARD = PUBLIC + '8111-whole-cone-content/'
PIN = 'bb216c1b4a63260d65a8b60a0973bf8cefb3ffa4'
MANIFEST = DEGREE / 'checked/receipts/manifest.json'
MANIFEST_SHA = 'd0c34aca20fc4c57e086ededb6df2d2bd12641e432066c010cebdf32b30dd68d'
CHECKPOINTS = [
    ('relative', 'IU824_RelativeInner_20261227.zip', 341168, 209,
     'd29eb95f483e34af008021e9e2fdeff3c5aed02374c87e46d4e07271d3887b5d'),
    ('degree', 'IU824_Degree_20261227.zip', 273626, 245,
     'b4e61f47693a0512c2accfbc66550175413154a821e39dc4aa72a7a6dfb881dd'),
]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def file_record(path, expected=None):
    path = Path(path)
    digest = sha(path)
    if expected is not None:
        assert digest == expected, path
    return dict(path=str(path), bytes=path.stat().st_size, sha256=digest)


def git_blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def git(*args):
    # Work entirely from the existing bare object store, including in a partial clone.
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='',
               GIT_OPTIONAL_LOCKS='0', GIT_NO_REPLACE_OBJECTS='1')
    return subprocess.check_output(['git', '--git-dir=' + str(DONOR / 'public.git'), *args], env=env)


def checkpoints():
    results = {}
    for name, filename, size, count, expected in CHECKPOINTS:
        p = HERE.parents[1] / filename
        record = file_record(p, expected)
        assert record['bytes'] == size
        directory = HERE.parent / name
        with zipfile.ZipFile(p, 'r') as archive:
            members = archive.namelist()
            assert len(members) == len(set(members)) == count
            for member in members:
                assert archive.read(member) == (directory / member).read_bytes(), member
            assert {'delta.json', 'checked/receipts/manifest.json'} <= set(members)
        results[name] = dict(record, members=count, root=str(directory),
                             delta=file_record(directory / 'delta.json'),
                             manifest=file_record(directory / 'checked/receipts/manifest.json'))
    return results


def public_inputs():
    index = file_record(DONOR / 'index.py', 'c8ff55c00347994c5bebfb04e43dd9dd3cbebf07dcf6f261f4537db63f98a7ea')
    table = file_record(DONOR / 'order.tsv', 'a994b823181243346714c9986768ecc6b4d56b2e6d4356d6b7f86aa522be2679')
    needed = file_record(DONOR / 'needed.json', '4627b6331316c7a15b1741f8a0a3a1cd2b114fd4db8612e9bf9edc0d530c5b90')
    tree = {}
    for line in git('ls-tree', '-r', PIN, '--', PUBLIC).decode().splitlines():
        meta, path = line.split('\t', 1)
        tree[path] = meta.split()[-1]
    parts = [BOARD + 'source-order.tsv.part-%03d' % i for i in range(1, 4)]
    assert b''.join(git('cat-file', 'blob', tree[p]) for p in parts) == (DONOR / 'order.tsv').read_bytes()
    state = runpy.run_path(index['path'])
    order, old, missing = state['order'], state['old'], state['missing']
    assert state['pin'] == PIN and len(state['rows']) == 423 and len(order) == 419
    assert len(old) == 152 and len(missing) == 267
    assert json.loads((DONOR / 'needed.json').read_bytes()) == missing
    assert (DONOR / 'import.log').read_text().splitlines() == ['152 retained imports'] + [
        m + ' match' for m in missing]
    receipt = PUBLIC + '821/receipt.tsv'
    thin_data = git('cat-file', 'blob', tree[receipt])
    assert git_blob(thin_data) == tree[receipt] == 'd5c8ae7d5474bca312abec403dcd2e3ace570fe9'
    thin, = [row for row in csv.DictReader(io.StringIO(thin_data.decode()), delimiter='\t')
             if row['module'] == 'J821Thin']
    assert thin['imports'] == 'J821Optimal' and thin['strict_rc'] == thin['named_kernel_rc'] == '0'
    assert thin['git_blob'] == '3f97ee1c0fe82b222fbb771f902696fa8c562428'
    assert 'J821Thin' not in order
    donor = dict(commit=PIN, local_repository=str(DONOR / 'public.git'), index=index, table=table,
                 table_parts={p: tree[p] for p in parts}, needed=needed, selected=list(order),
                 omitted=sorted(state['rows'].keys() - order.keys()), retained_overlap=len(old),
                 installed=len(missing), import_log=file_record(DONOR / 'import.log'),
                 additional=dict(receipt_path=receipt, receipt_blob=tree[receipt], row=thin))
    rows = dict(order, J821Thin=dict(thin, revision=PIN, path=PUBLIC + '821/' + thin['path'],
                                    olean_sha256=thin['object_sha256']))
    return donor, rows, old, missing, tree


def verify_pins():
    """Return a JSON-ready import graph and receipts for the frozen dependencies only."""
    if not __debug__:
        raise RuntimeError('Verification requires assertions enabled')
    main = file_record(MANIFEST, MANIFEST_SHA)
    md = json.loads(MANIFEST.read_bytes())
    lean_path = os.pathsep.join([str(DONOR / 'obj'), str(HERE / 'obj'), md['LEAN_PATH']])
    assert os.environ.get('LEAN_PATH') == lean_path, 'source ./env before verification'
    assert os.environ.get('LEAN_NUM_THREADS') == '1'
    compiler = file_record(shutil.which('lean'), md['compiler_sha256'])
    checker = file_record(shutil.which('leanchecker'), md['checker_sha256'])
    assert '4.35.0' in md['lean'] and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in md['lean']
    assert md['mathlib'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
    lake = file_record(BOOK / 'lean/lake-manifest.json', md['mathlib_manifest_sha256'])
    assert [p['rev'] for p in json.loads(Path(lake['path']).read_bytes())['packages']
            if p['name'] == 'mathlib'] == [md['mathlib']]
    tex_path = BOOK / 'Source/InvariantChoice.tex'
    paper = file_record(tex_path, md['source_sha256'])
    assert paper['bytes'] == md['source_bytes']
    assert git_blob(tex_path.read_bytes()) == md['paper_git_blob'] == '2cc034353cd9a50c6549fd7924becdadce71f143'
    assert md['source_commit'] == '6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
    paper.update(commit=md['source_commit'], git_blob=md['paper_git_blob'])
    saved = checkpoints()
    delta = json.loads((DEGREE / 'delta.json').read_bytes())
    assert delta['manifest_sha256'] == MANIFEST_SHA
    manifests = {**md['prior_manifests'], str(MANIFEST): MANIFEST_SHA}
    for p, digest in manifests.items():
        assert sha(p) == digest, p
    # review.py invokes pooled() and the retained receipt reviews, never their build functions.
    scripts = [file_record(DEGREE / 'review.py', '1ec23f2cfff40b50b825f8ca80e718b7a6eb808b231e728a5cfe60219af6f9de'),
               file_record(DEGREE / 'verify.py', md['verification_sha256']),
               file_record(DEGREE / 'pooled.py', md['pooled_sha256'])]
    reviewed = subprocess.check_output([sys.executable, '-B', scripts[0]['path']], text=True)
    assert reviewed.strip().endswith(md['endpoint'] + ' ' + MANIFEST_SHA)
    donor, rows, old, missing, tree = public_inputs()
    base = delta['retained_input_metadata']
    retained = {r['module']: r for r in base + md['modules']}
    assert len(base) == 157 and len(md['modules']) == 56 and len(retained) == 213
    assert retained.keys() & rows.keys() == old.keys()
    stock = Path(compiler['path']).resolve().parents[1] / 'lib/lean'
    search = [*map(Path, lean_path.split(os.pathsep)), stock]
    modules = {}
    for m in dict.fromkeys(['Init', 'Lean', *retained, *rows]):
        obj = next(p / (m + '.olean') for p in search if (p / (m + '.olean')).is_file())
        info = dict(module=m, object=str(obj), object_bytes=obj.stat().st_size, object_sha256=sha(obj))
        if m in retained:
            local = retained[m]
            assert info['object_sha256'] == local['object_sha256'], m
            assert local.get('object', str(obj)) == str(obj), m
        if m in ('Init', 'Lean'):
            assert obj.parent == stock
            if m == 'Lean':
                assert info['object_sha256'] == '33890de9576dd549fbf7156dc134fbb2f5f95aada57eabfc95bb4415cad254a1'
            modules[m] = dict(info, stock=True, imports={})
            continue
        src = Path(retained[m]['source']) if m in retained else DONOR / 'src' / (m + '.lean')
        raw = src.read_bytes()
        info.update(source=str(src), bytes=len(raw), source_sha256=hashlib.sha256(raw).hexdigest(),
                    source_git_blob=git_blob(raw))
        deps = set(re.findall(r'^import (.+)$', raw.decode(), re.M)) | {'Init'}
        info['imports'] = {k: modules[k]['object_sha256'] for k in sorted(deps)}
        if m in retained:
            assert all(info[k] == local[k] for k in ['source_git_blob', 'source_sha256', 'bytes']), m
            assert set(local['imports']) == deps, m
            if isinstance(local['imports'], dict):
                assert info['imports'] == local['imports'], m
        if m in rows:
            row = rows[m]
            path = BOARD + row['path'] if row['revision'] == 'new' else row['path']
            assert tree[path] == row['git_blob'] == info['source_git_blob'], m
            assert info['source_sha256'] == row['source_sha256'], m
            assert info['object_sha256'] == row['olean_sha256'], m
            assert deps == set(filter(None, row['imports'].split(','))) | {'Init'}, m
            if m != 'J821Thin':
                assert info['object_bytes'] == int(row['olean_bytes']), m
            info.update(public_path=path, public_commit=PIN, table_revision=row['revision'])
            if m in old:
                assert old[m] == str(obj), m
            else:
                assert obj.parent == DONOR / 'obj'
                log = DONOR / 'install' / (m + '.log')
                if m == 'J821Thin':
                    assert sha(log) == donor['additional']['row']['strict_log_sha256']
                else:
                    assert path == missing[m]
                    cmd = md['flags'] + ['-R', str(src.parent), '-o', str(obj), str(src)]
                    outputs = {
                        'J821Statement': '830a62f7691122923743956dc317cea5b85d337df965f7084d12d5fece4a42f1',
                        'J821Category': 'e141df52139520b9ad553a9e0449c806c6a42960bf15f868e2d9bb4302d0a3da',
                    }
                    if m in outputs:
                        assert sha(log) == outputs[m], m
                        assert log.read_text().startswith(repr(cmd) + '\n')
                        assert log.read_text().endswith('\n\nexit 0')
                    else:
                        assert log.read_text() == repr(cmd) + '\n\nexit 0', m
                info['installation_log'] = file_record(log)
        modules[m] = info
    assert len(modules) == 482
    candidate = modules['Candidate']
    assert candidate['bytes'] == 4773
    assert candidate['source_sha256'] == 'e0a3403299d748c6a8c8ffebe15465c32ae0ec9d9f70c61638e70a7d25b2e9e4'
    assert modules['CohenModel']['source_git_blob'] == md['cohen_blob'] == 'cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9'
    assert modules['Degree824']['source_git_blob'] == '9eee0dc25c537ccd858e8fa92ab21be40fc689d2'
    assert modules['PositiveSelection824']['source_git_blob'] == 'd8c93228d83c43cf9acea4c640c5f9f0fbf6f656'
    return dict(lean=md['lean'], compiler=compiler, checker=checker, mathlib=md['mathlib'],
                lake_manifest=lake, LEAN_PATH=lean_path, paper=paper, candidate=candidate,
                cohen_commit=md['cohen_commit'], cohen_blob=md['cohen_blob'],
                public_imports=md['public_imports'], checkpoints=saved, prior_manifests=manifests,
                degree_manifest=main, degree_entry=md['entry'], degree_endpoint=md['endpoint'],
                review_scripts=scripts, donor=donor, modules=list(modules.values()))


if __name__ == '__main__':
    result = verify_pins()
    json.dumps(result, sort_keys=True)
    print('Verified 6 frozen manifests, 157 prior inputs, 56 degree modules, candidate and both ZIPs.')
    print('Verified 419 I8111Read dependencies including the entry (152 shared), plus J821Thin.')
    print(len(result['modules']), 'unique modules including stock Init and Lean. Hash review only.')
