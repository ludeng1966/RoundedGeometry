"""Independent cell complex for the negative serial and parallel families.
Read only guard output endpoints, bounds, precision, anchor indexing and probe ranks.
Neither inverse wall thresholds nor slice rectangles from the original solver are used.
"""
from record import here,finish
import sys
sys.path.insert(0,str(here.parent))
from collections import Counter
from itertools import product
from functools import lru_cache
from bisect import bisect_right
from rows import serial
from geometry import scan

@lru_cache(None)
def interval(f,box,k,lo,hi):
    L=1<<f
    def index(x):
        assert x<=-L
        shift=(-x).bit_length()-1-f
        assert -x%(1<<shift)==0
        return -(shift*L+((-x)>>shift))
    a,b=map(index,box)
    def rounded(i):
        exponent,mantissa=divmod(-i-L,L)
        # exact sum tick magnitude, then round directly with integer remainder
        t=((L+mantissa)<<exponent)-(L+k)
        assert t>=L
        step=1<<(t.bit_length()-1-f)
        n,d=divmod(t,step)
        return -(n+int(d*2>step or (d*2==step and n%2==1)))*step
    def cut(goal):
        left,right=a,b+1
        while left<right:
            mid=(left+right)//2
            if rounded(mid)<goal:left=mid+1
            else:right=mid
        assert (left==a or rounded(left-1)<goal) and (left>b or rounded(left)>=goal)
        return left
    l,r=cut(lo),cut(hi+1)
    return (l,r) if l<r else None

offsets=[s for s in product((-1,0,1),repeat=3) if any(s)]
def solve(g):
    blocks=[]
    xs=set()
    zs=set()
    for k in range(g.N):
        for a,b,c,d in g.output_words:
            x=interval(g.f,g.box[0],k+g.start,a,b)
            z=interval(g.f,g.box[1],k+g.start,c,d)
            if x and z:
                xs.update(x)
                zs.update(z)
                blocks.append((k,x,z))
    X,Z=sorted(xs),sorted(zs)
    def idx(cuts,p):return bisect_right(cuts,p)-1
    def span(cuts,p):return range(idx(cuts,p[0]),idx(cuts,p[1]))
    occupied={(k,i,j) for k,x,z in blocks for i in span(X,x) for j in span(Z,z)}
    pins=[(g.probe_slice,idx(X,x),idx(Z,z)) for x,z in g.probes]
    assert all(v in occupied for v in pins)
    def fill(raw):
        unseen=occupied.copy()
        count=0
        labels={}
        while unseen:
            stack=[unseen.pop()]
            count+=1
            while stack:
                k,i,j=stack.pop()
                labels[k,i,j]=count
                for a,b,c in offsets:
                    v=(k+a,i+b,j+c)
                    if v not in unseen:continue
                    if abs(a)+abs(b)+abs(c)>1:
                        if not raw:continue
                        # Each changed axis must give its common wall to the
                        # same incident brick. A side owns its even end rank.
                        own=[]
                        if a:own.append((g.start+k)%2)
                        if b:own.append((X[i] if b<0 else X[i+1]-1)%2)
                        if c:own.append((Z[j] if c<0 else Z[j+1]-1)%2)
                        if min(own)!=max(own):continue
                    unseen.remove(v)
                    stack.append(v)
        return (count,labels[pins[0]]==labels[pins[1]])
    return [fill(True),fill(False)],len(occupied)

def family():
    for r in (1,2,3):
        clauses=[tuple(i*sign for i,sign in enumerate(s,1) if sign)
                 for s in product(((-1,1) if r==3 else (-1,0,1)),repeat=r) if any(s)]
        for cs in product(clauses,repeat=2):
            yield r,cs
    for sign in [1,-1]:
        yield 4,((1,2,3),(sign,2,4))
def truth(r,cs):
    N=1<<r
    D=K=P=0
    for x in product((-1,1),repeat=r):
        q=[sum(x[abs(i)-1]*i>0 for i in c) for c in cs]
        D+=q.count(0)
        K+=int(all(q))
        P+=1+int(all(q))+sum(max(0,t-1) for t in q)
    return D,K,[N+D,1+D,2+D-N+K-int(K>0),P]
def main():
    records=[]
    summary=Counter()
    for r,cs in family():
        items=[]
        for kind in range(4):
            g=serial(r,cs,kind%3,kind==3)
            ref,n=solve(g)
            old,boxes=scan(g)
            items.append(dict(bricks=n,boxes=boxes,f=g.f,flood=ref,sweep=old))
        D,K,expected=truth(r,cs)
        for j,v in enumerate(items):
            assert v['flood']==v['sweep'],(r,cs,j,v)
            assert all(c==expected[j] and (j!=2 or b==bool(K)) for c,b in v['flood']),(cs,j,v,expected)
        summary[r]+=1
        records.append(dict(r=r,rows=cs,D=D,K=K,expected=expected,tests=items))
    for r,num in summary.items():
        group=[i for t in records if t['r']==r for i in t['tests']]
        print(r,num,len(group),sum(i['bricks'] for i in group),sum(i['boxes'] for i in group),
              sum(t['K']==0 for t in records if t['r']==r))
    finish('flood',records)
if __name__=='__main__':main()
