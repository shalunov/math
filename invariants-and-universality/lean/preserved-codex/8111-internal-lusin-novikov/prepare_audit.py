from pathlib import Path as P
import re,csv
order = 'LN8111Branches LN8111Readback LN8111Agreement LN8111Graphs LN8111Codes LN8111Coverage LN8111First LN8111Enumeration LN8111Witnesses LN8111Audit'.split()
P('order.txt').write_text(''.join(m+'\n' for m in order))
prefix='IU8111DC.LN.'
checks = ['every_branch','branch_iff_listed','least_visible','branch_digit','output_bit','slot_coded','collect_slots','slot_coverage','slots_for','first_series','restricted_borel','lusin_novikov','Enumeration.pairs','Enumeration.sections','Enumeration.decoded','witnesses_lusin_novikov']
lines = ['import LN8111Witnesses','import D8111Audit','', '']
lines += ['#check '+prefix+name for name in checks]
lines += ['']+['#print '+prefix+name for name in ('OnChart','CodeBook','BorelSeries','Enumeration')]+['']
decls=['declaration\tmodule\tkind']
for name in order[:-1]:
    s=P('src',name+'.lean').read_text()
    for kind,decl in re.findall(r'^(theorem|def|structure) ([\w.]+)',s,re.M):
        decls.append(prefix+decl+'\t'+name+'\t'+kind)
        if kind=='structure':
            for field in re.findall(r'^  (\w+) : ',s.split('structure Enumeration')[1].split('theorem lusin_novikov')[0],re.M):
                decls.append(prefix+decl+'.'+field+'\t'+name+'\tprojection')
for d in decls[1:]:lines+=['#print axioms '+d.split('\t')[0]]
P('src/LN8111Audit.lean').write_text('\n'.join(lines)+'\n')
P('declarations.tsv').write_text('\n'.join(decls)+'\n')
