"""Optional pure integer cross-check, never called by Lean. No evaluation of .m input."""
from pathlib import Path as P
from hashlib import sha256
import re
base=P(__file__).parent
def fetch(name,digest):
    b=(base/'data'/name).read_bytes()
    assert sha256(b).hexdigest()==digest
    return b.decode('ascii')
raw=fetch('RootOfP.txt','af8337124848f3053fef6b4805d2ff1ea3cc3e49a7352eeb82613944ee8bd372')
sp=fetch('EqMatrixSL3Z.m','2e7a4aec596ed3770095ccb8414b0ed57b63c5aa097ac1551474b01ca117ab0e')
Q=[list(map(int,x.split())) for x in raw.splitlines()]
assert len(Q)==112 and all(len(row)==121 for row in Q)
for row in Q: row[0]=-sum(row[1:])
Q=list(zip(*Q))
A=[]
for a,b,c in re.findall(r'SparseArray\[Automatic,\{121,121\},0,\{1,\{\{([\d,]+)\},\{([\d,{}]+)\}\},\{([\d,]+)\}\}\]', ''.join(sp.split())):
    rows=list(map(int,a.split(',')))
    cols=[int(i)-1 for i in re.findall(r'\d+',b)]
    assert c.split(',')==['1']*len(cols)
    A.append(tuple((i,cols[j]) for i in range(121) for j in range(rows[i],rows[i+1])))
assert len(A)==121**2 and len(set(A))==5455
def mul(a,b):
    return tuple(sum(a[i*3+k]*b[k*3+j] for k in range(3)) for i in range(3) for j in range(3))
one=(1,0,0,0,1,0,0,0,1)
gen=[tuple(x+(s if i==k else 0) for i,x in enumerate(one))for k in [1,2,5,3,6,7] for s in [1,-1]]
V,Vi=[one,*gen],[one,*[gen[i^1]for i in range(12)]]
codes=[0]*13
for t in range(13,121):
    i,j=next((i,j) for i,j in A[t] if i<=12 and j<=12)
    a,b=(i-1)^1,j-1
    V.append(mul(gen[a],gen[b]))
    Vi.append(mul(gen[b^1],gen[a^1]))
    codes.append(12*a+b)
def pack(t,w):
    assert all(0<=x<2**w for x in t)
    return sum(x<<(w*i) for i,x in enumerate(t))
ball=(base/'new'/'IU1075Ball.lean').read_text()
assert f'read 8 {hex(pack(codes,8))} i' in ball
source=(base/'new'/'IU1075Cert.lean').read_text()
def check(name,rows,w,bias=0):
    n=source.split('def '+name+' (k : Nat) : Nat :=\n')[1].splitlines()[0]
    assert [pack([x+bias for x in r],w) for r in rows]==[int(t,16) for t in re.findall('0x[0-9a-f]+',n)]
check('rootCol',Q,23,2**22)
check('matRow',V,3,3)
check('invRow',Vi,3,3)
d=[12]+[-1]*12+[0]*108
def adj(i,j):
    return 10**12*d[i]*d[j]-sum(x*y for x,y in zip(Q[i],Q[j]))
nxt,prev,flow=([[0]*121 for i in range(121)] for _ in range(3))
budget=[0]*121
for cl in set(A):
    u,v=cl[0]
    total=sum(adj(i,j)for i,j in cl)
    if (u,v)!=(0,0):budget[u]+=max(0,total)
    for t,(i,j) in enumerate(cl):
        assert A[i*121+j]==cl
        assert mul(Vi[i],V[j])==mul(Vi[u],V[v])
        k,l=cl[(t+1)%len(cl)]
        nxt[i][j],prev[k][l]=k*121+l,i*121+j
        flow[k][l]=flow[i][j]+adj(i,j)-(total if t==0 else 0)
        if t==len(cl)-1:assert flow[k][l]==0
        if i==0 and 0<j<=12:assert total<=-270000000000
check('nextRow',nxt,14)
check('prevRow',prev,14)
check('flowRow',flow,49,2**48)
check('budgetNat',[[b] for b in budget],50)
assert sum(budget)==10052709300
print('Exact data match. 112 x 121, 14641 products, 5455 classes, excess',sum(budget))
