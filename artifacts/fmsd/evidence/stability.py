"""Check the map on components induced by inclusion, including all faces.
The default compares the table with the supplied TeX. --write regenerates it.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from collections import defaultdict
import sys
import critical

def relation(s,t,width,mode):
    small,low=critical.solve(s,width,mode)
    large,high=critical.solve(t,width,mode)
    # Name both partitions on a common refinement, respecting wall ownership.
    grid=sorted(set(small)|set(large))
    reps=[(grid[i//2]+grid[(i+1)//2])/2 for i in range(2*len(grid)-1)]
    points=[(critical.pos(small,x),critical.pos(large,x)) for x in reps]
    labels=defaultdict(set)
    visited=0
    for (i,k),(j,l) in product(points,repeat=2):
        if (k,l) in high:
            assert (i,j) in low
            visited+=1
            labels[high[k,l]].add(low[i,j])
    assert set(labels)==set(high.values()) and all(len(v)==1 for v in labels.values())
    mapping={a:next(iter(b)) for a,b in labels.items()}
    return mapping,set(low.values()),visited

def main():
    assert __debug__
    walls=critical.W
    events=sorted({(b-a)/2 for a,b in product(walls,repeat=2) if a<b})
    assert events==list(range(2,11,2))
    rows=[]
    totals=[0]*4
    for width in (0,4,8,12):
        tests=live=matched=strata=0
        for b in events:
            s,t=b-Q(3,2),b-Q(1,2)
            assert 0<s<t and not any(s<=a<=t for a in events)
            for mode in (-1,0,1):
                mapping,target,n=relation(s,t,width,mode)
                image=list(mapping.values())
                assert len(set(image))==len(image) and set(image)==target
                tests+=1
                live+=bool(mapping)
                matched+=len(mapping)
                strata+=n
        data=(tests,live,matched,strata)
        totals=[x+y for x,y in zip(totals,data)]
        print('Half-width',width,*data)
        rows.append((width,*data))
    print('Total',*totals)
    # A pin can disappear at clearance one inside a regular interval.
    for r in (Q(1,2),Q(3,2)):
        grid,parts=critical.solve(r,4,0)
        z=critical.pos(grid,-1)
        assert ((z,z) in parts)==(r<1)
        assert len(set(parts.values()))==1
    print('At the two regular radii: one component each, pin (-1,-1) lost')
    # At the excluded endpoint, identify the two original components
    # carrying the fixed pins and trace their image into the lower level.
    p,q=(0,0),(16,16)
    M,L,n=relation(Q(3,2),Q(2),4,0)
    grid,H=critical.solve(Q(2),4,0)
    a,b=(H[tuple(critical.pos(grid,v) for v in point)] for point in (p,q))
    print('At the collision',len(M),'->',len(L),'components, equal images:',M[a]==M[b])
    assert a!=b and M[a]==M[b]
    rows.append(('All',*totals))
    tab=''.join(' & '.join(f'{x:,}' if isinstance(x,int) else x for x in row)+r' \\'+'\n'
                for row in rows)
    f=Path(__file__).resolve().parents[1]/'supplement/stability.tex'
    if '--write' in sys.argv:
        f.write_text(tab,encoding='utf-8',newline='\n')
    assert tab==f.read_text(encoding='utf-8')
    print('PASS component maps via common refinements and collision control')
if __name__=='__main__':
    main()
