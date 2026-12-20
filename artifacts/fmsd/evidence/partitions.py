"""Construct the full elementary partition, including all singleton faces."""
import sys
from pathlib import Path

from exact import *
Q=O=ROOT/"data"
eps=F(29)
from itertools import product
from collections import deque
from bisect import bisect_left

def axis(l,u,e):
    cuts = {l,u}
    for k in range(rank(l),rank(u)):
        cuts.update([wall(k)-e,wall(k)+e])
    cuts.update([l+e,u-e])
    grid = sorted(x for x in cuts if l<=x<=u)
    data = []
    for i in range(2*len(grid)-1):
        x = (grid[i//2]+grid[(i+1)//2])/2
        data.append('lo' if x-e<l else 'hi' if x+e>u else (rank(x-e),rank(x+e)))
    return grid,data

def locate(grid,x):
    i = bisect_left(grid,x)
    return 2*i-int(grid[i]!=x)

def star(c):
    return product(*[(v,) if v%2 else (v-1,v,v+1) for v in c])

def components(safe,p,q):
    # Connect every incident safe pair, even across a missing intermediate face.
    adj = {c:[] for c in safe}
    for c in safe:
        for t in star(c):
            if t!=c and t in safe:
                adj[c].append(t)
                adj[t].append(c)
    ids = {}
    count = 0
    for c in sorted(safe):
        if c in ids:
            continue
        count += 1
        ids[c] = count
        queue = deque([c])
        while queue:
            for t in adj[queue.popleft()]:
                if t not in ids:
                    ids[t] = count
                    queue.append(t)
    return (count,int(p in ids and ids[p]==ids.get(q))),ids

def build(file,e,expected,single=False):
    B,W,P = read(file)
    W = bands(W)
    grids,axes = zip(*(axis(l,u,e) for l,u in B))
    pins = [tuple(map(locate,grids,p)) for p in P]
    proofs,lookup,cells,safe = [],{},[],set()
    @cache
    def witness(R):
        if single:
            failures = []
            for i,w in enumerate(W):
                bad,t = solve((w,),R)
                if not bad:
                    return ['Safe',R,['word',i]]
                failures.append(bad)
            return ['Unsafe',R,failures]
        bad,t = solve(W,R)
        return ['Unsafe',R,bad] if bad else ['Safe',R,t]
    for c in product(*(range(len(a)) for a in axes)):
        R = tuple(a[i] for a,i in zip(axes,c))
        exit_axis = next((j for j,v in enumerate(R) if isinstance(v,str)),None)
        key = R if exit_axis is None else (exit_axis,R[exit_axis])
        if key not in lookup:
            lookup[key] = len(proofs)
            proofs.append(witness(R) if exit_axis is None else ['Unsafe','exit',*key])
        idx = lookup[key]
        if proofs[idx][0]=='Safe':
            safe.add(c)
        cells.append([c,idx])
    interior = {c for c in safe if all(t in safe for t in star(c))}
    r0,id0 = components(safe,*pins)
    r1,id1 = components(interior,*pins)
    result = r0+r1
    name = file.stem+('_single' if single else '')
    print(name,result,len(cells),len(safe),len(interior))
    assert result==expected
    for row in cells:
        row.extend([id0.get(row[0],0),id1.get(row[0],0)])
    return [name,str(e),len(cells),len(safe),len(interior),*result]

def main():
    rows = [build(Q/'seam_handoff_2d.stmt',F(1,2**26),(1,1,1,1)),
            build(Q/'seam_handoff_2d.stmt',F(1,2**26),(2,0,2,0),True),
            build(Q/'pair_open.stmt',F(2),(3,0,4,0)),
            build(Q/'pair_max.stmt',F(2),(1,1,1,0)),
            build(O/'oblique_detour_5d.stmt',eps,(2,0,2,0))]
    assert [v[2:5] for v in rows]==[[91,27,7],[91,21,4],[169,15,4],[169,51,25],[102487,2067,34]]
    return rows

if __name__=='__main__':
    main()
