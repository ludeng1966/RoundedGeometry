"""Validate the five-dimensional obstruction from the original statement and a split tree."""
from collections import Counter
from fractions import Fraction as Q
import json
from exact import ROOT, read, bands, accepts, inside, solve, image, hull, wall

data=ROOT/'data'
B,W,(p,q)=read(data/'oblique_detour_5d.stmt')
M=bands(W)
e=Q(29)
arms=json.loads((data/'projection.json').read_text())
arms={k:list(map(Q,v)) for k,v in arms.items()}
assert p==arms['p'] and q==arms['q']
for point in arms.values():
    box=hull(point,point,e)
    assert inside(box,B) and solve(M,image(box))[0] is None
for i in range(1,5):
    v=arms[f'arm{i}']
    assert v==p[:i]+[q[i]]+p[i+1:]
    tube=hull(p,v,e)
    assert inside(tube,B) and solve(M,image(tube))[0] is None
mid=[(a+b)/2 for a,b in zip(p,q)]
assert solve(M,image(hull(mid,mid,e)))[0] is not None

record=json.loads((data/'BarrierTree.json').read_text())
a,b=record['normal'],record['beta']
assert a==[1,4,4,4,4] and b==16106143744 and e==record['radius']
dot=lambda z:sum(t*u for t,u in zip(a,z))
assert dot(p)<b<dot(q)
counts=Counter()
def verify(box,node):
    tag=node[0]
    counts[tag]+=1
    if tag=='split':
        _,i,c,L,R=node
        lo,hi=box[i]
        assert lo<c<hi
        verify(box[:i]+[(lo,c)]+box[i+1:],L)
        verify(box[:i]+[(c,hi)]+box[i+1:],R)
    elif tag=='below':
        assert sum(max(t*l,t*h) for t,(l,h) in zip(a,box))<b
    elif tag=='above':
        assert sum(min(t*l,t*h) for t,(l,h) in zip(a,box))>b
    else:
        assert tag=='unsafe' and len(node[1])==len(B)
        assert not accepts(M,tuple(node[1]))
        for k,(l,h) in zip(node[1],box):
            low,high=wall(k-1),wall(k)
            assert (low<l+e and h-e<high) if k%2 else (low<=l+e and h-e<=high)
verify(B,record['tree'])
assert counts==dict(split=21,below=4,above=5,unsafe=13)
print('PASS four complete arms, six centers, one failed midpoint, split tree',dict(counts))
