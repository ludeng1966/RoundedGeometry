"""A second implementation of the two-coordinate opening, on quarter ticks.
Explicit forbidden strata (including ties) + incidence flood fill, compared at
every stratum with the article's interval-extrema algorithm and union-find.
"""
from record import here,finish
import sys
sys.path.insert(0,str(here.parent))
from fractions import Fraction
from collections import Counter
from itertools import product,combinations_with_replacement
import critical

walls=tuple(range(-8,73,16))
A,B=walls[0],walls[-1]
def strata(w):
    return [(w[i//2],w[(i+1)//2]) for i in range(2*len(w)-1)]
def image(a,b):
    v,m=divmod((a+b)//2,16)
    return v+int(m>8 or (m==8 and v%2==1))
atoms=strata(walls)
bad={h:[(i,j) for i,s in enumerate(atoms) for j,t in enumerate(atoms)
        if 4*abs(image(*s)-image(*t))>h] for h in (0,4,8,12)}
def partition(r,h,mode):
    cuts=sorted({A,B}|{u+s*r for u in walls for s in (-1,1) if A<=u+s*r<=B})
    rep=[(a+b)//2 for a,b in strata(cuts)]
    def intersect(x,a,b):
        left=max(x-r,a)
        right=min(x+r,b)
        if left!=right:return left<right
        return (mode<0 or a==b or a<left<b) and (mode<=0 or x-r<left<x+r)
    hits={}
    for i,x in enumerate(rep):
        if x-r<A or x+r>B or (mode<0 and (x-r==A or x+r==B)):continue
        hits[i]={u for u,s in enumerate(atoms) if intersect(x,*s)}
    nodes={(i,j) for i,j in product(hits,repeat=2)
           if all(a not in hits[i] or b not in hits[j] for a,b in bad[h])}
    labels={}
    n=0
    while nodes:
        n+=1
        stack=[nodes.pop()]
        while stack:
            i,j=stack.pop()
            labels[i,j]=n
            for a,b in product((-1,0,1),repeat=2):
                if a and b and (i-j)%2:continue
                if (i+a,j+b) in nodes:
                    stack.append((i+a,j+b))
                    nodes.remove((i+a,j+b))
    return cuts,labels

def canonical(labels):
    groups={}
    return [groups.setdefault(v,len(groups)+1) if v is not None else 0 for v in labels]

def check(r,h,mode):
    c,L=partition(r,h,mode)
    u,M=critical.solve(Fraction(r,4),h,mode)
    assert c==[4*v for v in u]
    pts=list(product(range(2*len(c)-1),repeat=2))
    assert canonical(L.get(v) for v in pts)==canonical(M.get(v) for v in pts)
    pin=[next(i for i,(a,b) in enumerate(strata(c)) if a==b==x or a<x<b) for x in range(A,B+1,4)]
    assert pin==[critical.pos(u,x) for x in range(-2,19)]
    groups=canonical(L.get(t) for t in product(pin,repeat=2))
    return groups,dict(r2=r//2,mode=mode,total=len(pts),active=len(L),components=len(set(L.values())),
                       pins=groups)

def main():
    records=[]
    for h in bad:
        data=[]
        answers={}
        for r in range(0,43,2):
            for mode in (-1,0,1):
                if r==0 and mode==1: continue
                answers[r,mode],record=check(r,h,mode)
                data.append(record)
            if r%4==2:
                assert answers[r,-1]==answers[r,0]==answers[r,1]==answers[r-2,-1]
            elif r:assert answers[r,1]==answers[r-2,0]
        assert not any(answers[42,0])
        hist=Counter()
        for a,b in combinations_with_replacement(range(441),2):
            def yes(r,m):
                p=answers[r,m]
                return p[a]!=0 and p[a]==p[b]
            if not yes(0,0):
                hist['empty']+=1
                continue
            j=next(i for i in range(11) if not yes(i*4,-1))
            if j:assert yes(j*4,1)
            hist['[0,'+str(j)+(']' if yes(j*4,0) else ')')]+=1
        assert sum(hist.values())==441*442//2
        stats=[hist['empty'],hist['[0,0]'],sum(v for k,v in hist.items() if k.endswith(')')),
               sum(v for k,v in hist.items() if k.endswith(']') and k!='[0,0]')]
        print(h,stats,sum(x['total'] for x in data),dict(hist))
        records.append(dict(halfwidth=h,events=data,spectra=hist,counts=stats))
    finish('endpoints',records)
if __name__=='__main__':main()
