"""Canonical inverse for Proposition 5.5 and exact regression tests.

Input is a parsed unary format (p, emin, emax), a rational 3D box, an
unordered sequence of guard rectangles in *signed output ranks*, and the
optional prescribed rational probes (y,x,z).  No slice scan in decode().
The row generator and two geometric solvers are only used by the tests.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

@dataclass(frozen=True)
class Instance:
    fmt: tuple
    box: tuple
    guards: tuple
    probes: tuple = ()

def require(ok):
    if not ok:
        raise ValueError("outside the requested canonical family")

def point_rank(x, f):
    # Negative normal values of magnitude >= 1 in integer ticks.
    e = (-x).bit_length()-1-f
    require(x<0 and e>=0 and (-x)%(1<<e)==0)
    return -((e+f)*(1<<f)+((-x)>>e))

def frame(f, r):
    L, X = 1<<f, 1<<(r+3)
    return ((1,1+Q(4*(1<<r)-1,L)),(-2*X,-6),(Q(-19,4),Q(-17,4)))

def pins(f,r,m):
    X=1<<(r+3)
    a=1+Q(2,1<<f)
    x=Q(-3*X,2)
    return ((a,x,Q(-19,4)+Q(1,64)),
            (a,Q(-13,2) if m%2 else x,Q(-17,4)-Q(1,64)))

def dictionary(f,r,parallel):
    L=1<<f
    return {point_rank(-T*L+L//2+bit*(T//2),f):
            (t+1)*(1 if bool(bit)!=parallel else -1)
            for t in range(r) for T in [1<<(t+4)] for bit in (0,1)}

def emit(r,f,rows,b,parallel,probed):
    L, X = 1<<f, 1<<(r+3)
    rank=lambda x:point_rank(x,f)
    dic={t:x for x,t in dictionary(f,r,parallel).items()}
    left=(rank(-2*X*L),rank((-X-2)*L))
    right=(rank(-7*L),rank(-4*L))
    z=lambda i:rank(-7*L//2+4*i+2)
    m=len(rows)
    rect=[]
    def strip(i,literals):
        x=left[0]
        for g in sorted({dic[t] for t in literals}):
            if x<g:
                rect.append((x,g-1,z(i),z(i)))
            x=g+1
        rect.append((x,right[1],z(i),z(i)))
    def pad(i,span):
        rect.append((*span,z(i),z(i)))
    for c,row in enumerate(rows):
        if parallel:
            strip(2*c,row)
            if c+1<m:
                for edge in left,right:
                    pad(2*c+1,edge)
        else:
            for i,t in enumerate(row):
                strip(6*c+2*i,[t])
            for i in 1,3:
                for edge in left,right:
                    pad(6*c+i,edge)
            if c+1<m:
                pad(6*c+5,left if c%2 else right)
    if b>=1:
        rect.append((*left,rank(-5*L),z(0)))
    if b==2:
        rect.append((*(right if m%2 else left),z(6*m-2),rank(-3*L)))
    return Instance((f+1,-f,r+5),frame(f,r),tuple(sorted(rect)),pins(f,r,m) if probed else ())

def decode(data,parallel,w=None):
    """Return (r,f,rows,b) or raise ValueError. Format and rationals are parsed."""
    require(len(data.fmt)==3 and all(type(k) is int for k in data.fmt))
    p,emin,emax=data.fmt
    f,r=p-1,emax-5
    require(r>=1 and f>=r+11 and emin==-f)
    require(data.box==frame(f,r))
    require((parallel and type(w) is int and w>=0) or (not parallel and w is None))
    L=1<<f
    start=point_rank(-7*L//2+2,f)
    groups=defaultdict(list)
    b=0
    for rect in data.guards:
        require(len(rect)==4 and all(type(k) is int for k in rect))
        x,y,z,t=rect
        require(x<=y and z<=t)
        if z!=t:
            b+=1
            continue
        # Z_i has spacing 2h in the output binade, so rank(Z_i)=rank(Z_0)+2i.
        i,rem=divmod(z-start,2)
        require(rem==0 and i>=0)
        groups[i].append((x,y))
    require(groups and b<=2 and (not parallel or b==0))
    require(not data.probes or b==2)
    J=max(groups)
    m,rem=divmod(J+2,2 if parallel else 6)
    require(rem==0 and 1<=m<=len(data.guards))
    require(f>=r+(J+1).bit_length()+10)
    dic=dictionary(f,r,parallel)
    cuts=[]
    for i in range(0,J+1,2):
        row=sorted(groups[i])
        require(row)
        budget=min(w,2*r) if parallel else 1
        miss=[]
        for (_,a),(z,_) in zip(row,row[1:]):
            require(1<=z-a-1<=budget-len(miss))
            for k in range(a+1,z):
                require(k in dic)
                miss.append(dic[k])
        require(parallel or len(miss)==1)
        cuts.append(tuple(sorted(miss)))
    rows=cuts if parallel else [tuple(cuts[i+j][0] for j in range(3)) for i in range(0,len(cuts),3)]
    out=emit(r,f,rows,b,parallel,bool(data.probes))
    require(tuple(sorted(data.guards))==out.guards and data.probes==out.probes)
    return r,f,rows,b

def benchmark(g,probed,rng):
    # Convert an independently emitted tick list to the paper's input encoding.
    f,L=g.f,g.L
    rect=[tuple(point_rank(a,f) for a in row) for row in g.output_words]
    rng.shuffle(rect)
    box=((1,1+Q(g.N-1,L)),)+tuple((Q(lo,L),Q(hi,L)) for lo,hi in g.box)
    def coordinate(j):
        e,q=divmod(-j-L,L)
        return -Q((L+q)<<e,L)
    probes=tuple((1+Q(g.probe_slice,L),coordinate(a),coordinate(b)) for a,b in g.probes) if probed else ()
    X=-g.box[0][0]//(2*L)
    return Instance((f+1,-f,X.bit_length()+1),box,tuple(rect),probes)

def check():
    from dataclasses import replace
    from geometry import Geometry,scan
    from extra.flood import solve
    from rows import serial
    rng=Random(174)
    reject=ps=ss=metric=0
    def invalid(data,parallel,w=None):
        nonlocal reject
        try:
            decode(data,parallel,w)
        except ValueError:
            reject+=1
        else:
            raise AssertionError("invalid list accepted")
    for r in range(1,6):
        alphabet=[x for i in range(1,r+1) for x in (i,-i)]
        for l in range(3):
            for lits in combinations(alphabet,l):
                g=serial(r,[lits],0,parallel=True)
                d=benchmark(g,False,rng)
                assert decode(d,True,2)==(r,g.f,[tuple(sorted(lits))],0)
                invalid(replace(d,guards=d.guards+d.guards[:1]),True,2)
                if l:
                    invalid(d,True,l-1)
                ps+=1
        for m in range(1,5):
            for b in range(3):
                for _ in range(8):
                    rows=[tuple(rng.choices(alphabet,k=rng.randint(1,3))) for _ in range(m)]
                    g=serial(r,rows,b)
                    d=benchmark(g,b==2,rng)
                    padded=[c+(c[0],)*(3-len(c)) for c in rows]
                    assert decode(d,False)==(r,g.f,padded,b)
                    invalid(replace(d,guards=d.guards+d.guards[:1]),False)
                    invalid(replace(d,box=d.box[:-1]),False)
                    if b==2:
                        invalid(replace(d,probes=d.probes[::-1]),False)
                        k=sum(all(any(bits[abs(t)-1]==(t>0) for t in row) for row in rows)
                              for bits in product((False,True),repeat=r))
                        offset=sum(1<<(r-len(set(row))) for row in rows
                                   if not any(-t in row for t in row))
                        v=2+offset-(1<<r)+k-int(k>0)
                        assert scan(g)[0]==[(v,k>0)]*2
                        v2=scan(serial(r+1,rows,b))[0]
                        assert all((n-2-2*offset+(2<<r)+1)//2==k for n,_ in v2)
                        metric+=1
                    ss+=1
    print('PASS shuffled canonical lists:',ps,'parallel,',ss,'serial;',metric,'two-way queries')
    for f in (14,16,20):
        g=Geometry(f,0,32,64)
        L=g.L
        g.strip(-128*L,-4*L,0,[-32*L])
        g.probes=[(g.rk(-96*L),g.rk(-9*L//2)),(g.rk(-13*L//2),g.rk(-9*L//2))]
        invalid(benchmark(g,False,rng),True,1)
        assert scan(g)[0]==solve(g)[0]==[(14,False)]*2
    for f in (19,24):
        rows=[(-1,1),(),(-2,)]
        d=emit(3,f,rows,0,True,False)
        assert decode(d,True,2)==(3,f,rows,0)
        a,b,c,e=d.guards[0]
        for t in [(b,a-1,c,e),(a,b,c+1,e+1),(a,b,c+2**500,e+2**500),(a,b-2**500,c,e)]:
            invalid(replace(d,guards=(t,)+d.guards[1:]),True,2)
        invalid(replace(d,fmt=(f+1,-f+1,8)),True,2)
    print('PASS additional frames, adjacent gaps, off-dictionary count 14 on both tracks;',
          reject,'noncanonical inputs rejected')

if __name__=='__main__':
    import sys
    if not __debug__:
        sys.exit('Use Python without -O.')
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent/'extra'))
    check()

