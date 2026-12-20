"""Compile small signed CNFs into three-dimensional guard lists and invert the rounded tests.

The independent truth calculation only supplies an expected answer, after scan().
Results include all guard endpoints in integer ticks for the two opening examples.
"""
import sys,json
from itertools import product
from random import Random
from pathlib import Path
from geometry import Geometry,scan
from collections import Counter

def serial(r,cs,b,parallel=False):
    m=len(cs); assert r>=1 and m>=1 and b in range(3)
    J=(2*m-2 if parallel else 6*m-2)
    f=r+(J+1).bit_length()+10
    X=1<<(r+3)
    g=Geometry(f,0,4*(1<<r),X); L=g.L
    ends=[(-2*X*L,(-X-2)*L),(-7*L,-4*L)]
    span=ends[0][0],ends[1][1]
    def cut(lit):
        T=1<<(abs(lit)+3)
        return -T*L+L//2+int((lit>0)!=parallel)*(T//2)
    for c,row in enumerate(cs):
        if parallel:
            g.strip(*span,2*c,[cut(l) for l in row])
            if c+1<m:
                for e in ends:g.strip(*e,2*c+1)
            continue
        assert 1<=len(row)<=3
        for j,l in enumerate(tuple(row)+(row[0],)*(3-len(row))):
            g.strip(*span,6*c+2*j,[cut(l)])
        for a in [1,3]:
            for e in ends:g.strip(*e,6*c+a)
        if c+1<m:g.strip(*ends[1-c%2],6*c+5)
    if b>=1:g.add(*ends[0],-5*L,-7*L//2+2)
    if b>=2:g.add(*ends[m%2],-7*L//2+4*J+2,-3*L)
    left=-3*X*L//2; right=-13*L//2
    g.probes=[(g.rk(left),g.rk(-9*L//2)),
              (g.rk((left,right)[m%2]),g.rk(-9*L//2+4*J))]
    if b==2:
        g.probes=[(g.rk(left),g.rk(-19*L//4+L//64)),
                  (g.rk((left,right)[m%2]),g.rk(-17*L//4-L//64))]
    return g

def evaluate(r,rows,save=False):
    hist=Counter()
    # Literal truth in the Boolean problem, independent of anchor phase and order.
    for a in product((False,True),repeat=r):
        hist[tuple(any(a[abs(l)-1]==(l>0) for l in c) for c in rows)]+=1
    N=1<<r
    D=sum(row.count(False)*v for row,v in hist.items())
    K=hist[(True,)*len(rows)]
    expected=[N+D,1+D,2+D-N+K-int(K>0)]
    results=[]
    for b in range(3):
        g=serial(r,rows,b)
        ans,V=scan(g)
        for count,reach in ans:
            assert count==expected[b] and (b!=2 or reach==(K>0)),(r,rows,b,count,expected)
        if save:
            results.append(dict(pillars=b,precision=g.f+1,fraction_width=g.f,
                    anchor_ranks=g.N,target_box_ticks=g.box,words=g.output_words,
                    slice_boxes=V,raw=ans[0],interior=ans[1]))
    return dict(variables=r,clauses=rows,tt_tf_ft_ff=[hist[u] for u in product((True,False),repeat=2)],
                N=N,D=D,K=K,expected=expected,realizations=results)

def check_parallel(r,rows):
    ans,V=scan(serial(r,rows,0,True))
    total=0
    for a in product((False,True),repeat=r):
        cuts=[sum(a[abs(l)-1]==(l>0) for l in set(c)) for c in rows]
        total+=1+int(all(cuts))+sum(max(0,v-1) for v in cuts)
    assert all(c==total for c,_ in ans),(rows,ans,total)

def main():
    data=[]
    for sign in [1,-1]:
        rows=[(1,2,3),(sign,2,4)]
        d=evaluate(4,rows,True)
        print(rows,d['tt_tf_ft_ff'],[(v['precision'],len(v['words']),v['slice_boxes'],v['raw'],v['interior']) for v in d['realizations']])
        data.append(d)
    text=json.dumps(data,indent=1)+'\n'
    target=Path(__file__).resolve().parent/'opening.json'
    if '--write' in sys.argv:target.write_text(text,encoding='utf-8')
    assert target.read_text(encoding='utf-8')==text
    gen=Random(42516);n=0
    for r in range(1,6):
        for m in range(1,5):
            for k in range(4):
                cs=[tuple(gen.choice((-1,1))*gen.randrange(1,r+1)
                    for _ in range(gen.randint(1,3))) for j in range(m)]
                b=evaluate(r,cs)
                e=evaluate(r+1,cs)
                assert (e['expected'][-1]-2-e['D']+e['N']+1)//2==b['K']
                check_parallel(r,cs)
                n+=1
    print('PASS',n,'seeded inputs, each with 3 original and 3 doubled serial instances and one parallel instance')
if __name__=='__main__':main()
