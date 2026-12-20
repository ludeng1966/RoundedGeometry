"""Check the three path tests by direct interval images on the opening grid.

This code does not read certificates or use Lean. Covers all center strata on
the translated 20-by-20 box for the selected candidates and intermediate radii.
"""
from fractions import Fraction as F
from itertools import product
from bisect import bisect_left
from pathlib import Path
from functools import lru_cache
import json,sys

W=tuple(map(F,range(-2,19,4)))
A,B=W[0],W[-1]
def snap(t,side):
    n,tie=divmod(t,4)
    if side and tie==2:return 4*(n+int(side>0))
    return 4*round(t/4)

# which = +1 for open perturbation, 0 for a closed cube,
# -1 for closure of the unsafe set meeting a closed cube.
def interval(t,r,which):
    if t-r<A or t+r>B:return None
    if which==-1 and (t-r==A or t+r==B):return None
    return snap(t-r,which),snap(t+r,-which)

def active(x,y,a):
    return x is not None and y is not None and max(y[1]-x[0],x[1]-y[0])<=a

def pos(grid,x):
    j=bisect_left(grid,x)
    return 2*j-int(j==len(grid) or grid[j]!=x)

@lru_cache(None)
def solve(r,a,which):
    if which==1:assert r>0
    grid=sorted({A,B}|{x+d for x in W for d in (-r,r) if A<=x+d<=B})
    reps=[(grid[i//2]+grid[(i+1)//2])/2 for i in range(2*len(grid)-1)]
    images=[interval(t,r,which) for t in reps]
    p={(i,j):(i,j) for (i,u),(j,v) in product(enumerate(images),repeat=2) if active(u,v,a)}
    def root(x):
        while p[x]!=x:x=p[x]
        return x
    def faces(i):
        return (i-1,i,i+1) if i%2 else (i,)
    for i,j in p:
        for d in product(faces(i),faces(j)):
            if d in p:p[root(d)]=root((i,j))
    return grid,{x:root(x) for x in p}

def tests(r,a,p,q):
    bits=[];counts=[]
    for which in [-1,0,1]:
        if which==1 and not r:continue
        g,labels=solve(r,a,which)
        u,v=[tuple(pos(g,x) for x in pin) for pin in [p,q]]
        bits.append(int(u in labels and labels[u]==labels.get(v)))
        counts.append(len(set(labels.values())))
    return bits,counts

# Pin clearance computed from all bad original cells and the box exterior.
def clearance(pin,a):
    x,y=pin
    ans=min(x-A,B-x,y-A,B-y)
    strata=[(W[i//2],W[(i+1)//2]) for i in range(2*len(W)-1)]
    for (l,u),(v,w) in product(strata,repeat=2):
        if abs(snap((l+u)/2,0)-snap((v+w)/2,0))>a:
            ans=min(ans,max(l-x,x-u,v-y,y-w,0))
    return ans

def one(p,q,a):
    ds=sorted({(y-x)/2 for x,y in product(W,repeat=2) if y>=x}|
              {clearance(p,a),clearance(q,a)})
    rows=[]
    for j,r in enumerate(ds):
        bits,counts=tests(r,a,p,q)
        right=tests((r+ds[j+1])/2 if j+1<len(ds) else r+1,a,p,q)[0]
        assert bits==sorted(bits) and bits[0]==right[1] and len(set(right))==1
        if j>0:assert bits[-1]==last[1]
        last=right
        rows.append(dict(radius=str(r),answers=bits,components=counts))
    if rows[0]['answers'][1]==0:return 'empty',rows
    e=next(v for v in rows if v['answers'][0]==0)
    return ('[0,'+e['radius']+(']' if e['answers'][1] else ')')),rows

def main():
    pins=[(F(0),F(0)),(F(16),F(16)),(A,A),(F(1,3),F(1,3)),
          (F(5),F(6)),(F(0),F(8)),(F(2),F(3)),(F(14),F(14))]
    d={}; seen=set();total=0
    for h in [0,4,8,12]:
        for i,p in enumerate(pins):
            for j,q in enumerate(pins[i:],i):
                ans,rows=one(p,q,h)
                total+=1
                seen.update(tuple(a['answers']) for a in rows if a['radius']!='0')
                if (i,j)==(0,1) and h in (4,8):
                    assert ans==('[0,2)' if h==4 else '[0,2]')
                    at2=next(x for x in rows if x['radius']=='2')
                    assert at2['answers']==[0,int(h==8),1]
                    print('half-width',h,ans,at2)
                    d[str(h)]=dict(spectrum=ans,events=rows)
    assert seen=={(0,0,0),(0,0,1),(0,1,1),(1,1,1)}
    print('PASS',total,'scenes with fixed pins, all four positive-radius patterns')
    fp=Path(__file__).resolve().parent/'data/critical.json'
    s=json.dumps(d,indent=1)+'\n'
    if '--write' in sys.argv:fp.write_text(s,encoding='utf-8')
    assert fp.read_text(encoding='utf-8')==s
if __name__=='__main__':main()
