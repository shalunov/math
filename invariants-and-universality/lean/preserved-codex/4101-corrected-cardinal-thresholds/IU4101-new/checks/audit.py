from pathlib import Path
import re, sys
modules=Path("changed.txt").read_text().split()
names=[]
for mod in modules:
    scopes=[]
    for x in Path("src",mod+".lean").read_text().splitlines():
        if x.startswith('namespace '): scopes.append(x.split()[1])
        if x.startswith('end '): assert scopes.pop()==x.split()[1]
        m=re.match(r"^(?:def|theorem|structure|instance) ([^ (]+)",x)
        if m: names.append('.'.join(scopes+[m[1]]))
    assert not scopes
assert len(set(names))==len(names)
if len(sys.argv)==1:
    with open("checks/Named.lean","w") as f:
        print("import IU4101Cardinal\nset_option autoImplicit false\nset_option relaxedAutoImplicit false",file=f)
        for name in names:print("#check @"+name+"\n#print axioms "+name,file=f)
        for name in "Scene Raw Computed TagTrace Along PrefixLower TailLower TailUpper Obstruction Circuit AtThreshold FamilyFailure Encodes BitChoice RealRelation".split():
            print("#print IU4101.Charts."+name,file=f)
        for name in "Both Tests Every Copies Threshold Simultaneous Common MapList RangeInto Core Defect".split():
            print("#print IU4101."+name,file=f)
else:
    log=Path("checks/named.log").read_text()
    matches=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    assert sorted(k for k,_ in matches)==sorted(names),(len(matches),set(names)-{k for k,_ in matches})
    ax={a.strip() for _,s in matches for a in s.split(',') if a.strip()}
    assert ax <= {'Classical.choice','propext','Quot.sound'},ax
    assert Path("checks/build.log").read_text().splitlines()[2::2]==['PASS '+x for x in modules]
    print(len(modules),"strict builds, trust level zero, warnings fatal")
    print(len(names),"named declarations, axioms",sorted(ax))
    for checker in ["leanchecker","leanchecker-paranoid"]:
        lines=Path("checks",checker+".log").read_text().splitlines()
        assert sorted(lines)==sorted("replaying "+m for m in modules),lines
        print(checker,len(lines),"named new modules replayed from imports")
