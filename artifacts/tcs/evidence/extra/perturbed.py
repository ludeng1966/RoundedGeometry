"""Instrumented copy of evidence/eight.py::build. The precision uses the original shift.
link deletes the inter-clause end connectors. swap exchanges the universal bit groups.
bypass removes the test on the fourth row. gap moves only the second copy.
"""
from geometry import Geometry

def build(q,rows,merge=False,translated=False,fault='',gap=34):
    assert q[0]=='E' and len(rows)>0 and len(rows)%2==0
    rows=[tuple(c)+(c[0],)*(3-len(c)) for c in rows]
    n,m=len(q),len(rows)
    ds=[16*8**i for i in range(n+1)]
    P=ds[n]
    H=16*(n+2)
    J=H+8*m+40
    U=2*J+8
    f=P.bit_length()-1+(U+1).bit_length()+16
    g=Geometry(f,P//2,P,P)
    L=g.L
    A=[-3*d*L//2+(d if fault!='even' else 0) for d in ds]
    def t(i):return 8*(n+2-i)
    def hole(T,bit):return -T*L+L//2+int(bit)*(T//2)
    def copy(s,bridge):
        def Z(r):return -7*L//2+4*(r+s)+2
        def station(i,a,b):g.add(A[i],A[i],Z(a),Z(b))
        def strip(pair,r,cuts=()):g.strip(pair[0],pair[1],r,cuts,s)
        for i in range(n+1):
            station(i,0,t(i+1))
            station(i,H-t(i+1),H)
            if i and q[-i]=='A':station(i,t(i),H-t(i))
        if bridge:station(n,0,H)
        for i in range(1,n+1):
            pair=A[i],A[i-1]
            filt=[] if fault=='no_filter' else [hole(ds[i]//4,0)]
            if q[-i]=='E':
                for r in (0,H):strip(pair,r,filt)
            else:
                for r,b in [(0,1),(t(i),0),(H-t(i),1),(H,0)]:
                    strip(pair,r,filt+[hole(ds[i],(1-b if fault=="swap" else b))])
        far=(-2*P*L,-7*P*L//4)
        near=(A[0],-20*L)
        for c,cl in enumerate(rows):
            a=-8-8*c
            for j,x in enumerate(cl):
                strip((far[0],near[1]),a-2*j,[hole(ds[abs(x)],x>0)])
            strip((far[0],near[1]),a-6,[] if fault=="bypass" else [hole(P//4,1)])
            for r in (a-1,a-3,a-5):
                strip(far,r);strip(near,r)
            if c<m-1 and fault!="link":strip(far if c%2==0 else near,a-7)
        bottom=-8*m-6
        for r in range(-7,1):strip(near,r)
        for r in range(bottom+1,H):strip((-8*L,-7*L),r)
        for r in (H,bottom):strip((A[0],-7*L),r)
    copy(0,merge)
    if translated:copy(J+gap-34,True)
    # Both probes are interior: lambda=P/2+2; use the live-row offsets 3,H-3.
    k=P//2+2
    g.probes=[(g.rk(A[n]-L-P),g.rk(-9*L//2+4*r-(k-2))) for r in (3,H-3)]
    return g

