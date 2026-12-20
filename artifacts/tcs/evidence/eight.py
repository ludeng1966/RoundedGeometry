"""Eight-row construction, including two changed-wiring controls.
The scanner only receives rounded interval tests, the box and the two probes.
"""
from geometry import Geometry,scan
from itertools import product
import sys, json
from pathlib import Path

def truth(q, rows):
    # Prefix written OUTSIDE to INSIDE. Variable n is outermost.
    def rec(j, code):
        if not j:
            return all(any(((code >> (abs(x)-1)) & 1) == (x>0) for x in row)
                       for row in rows)
        a=rec(j-1,code)
        b=rec(j-1,code | (1<<(j-1)))
        return (a or b) if q[-j]=='E' else (a and b)
    return rec(len(q),0)
def canonical(n,mask):
    return tuple(tuple(-(j+1) if v>>j&1 else j+1 for j in range(n))
                 for v in range(2**n) if not (mask>>v)&1)


def build(q,rows,merge=False,translated=False,fault=''):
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
                    strip(pair,r,filt+[hole(ds[i],b)])
        far=(-2*P*L,-7*P*L//4)
        near=(A[0],-20*L)
        for c,cl in enumerate(rows):
            a=-8-8*c
            for j,x in enumerate(cl):
                strip((far[0],near[1]),a-2*j,[hole(ds[abs(x)],x>0)])
            strip((far[0],near[1]),a-6,[hole(P//4,1)])
            for r in (a-1,a-3,a-5):
                strip(far,r);strip(near,r)
            if c<m-1:strip(far if c%2==0 else near,a-7)
        bottom=-8*m-6
        for r in range(-7,1):strip(near,r)
        for r in range(bottom+1,H):strip((-8*L,-7*L),r)
        for r in (H,bottom):strip((A[0],-7*L),r)
    copy(0,merge)
    if translated:copy(J,True)
    # Both probes are interior: lambda=P/2+2; use the live-row offsets 3,H-3.
    k=P//2+2
    g.probes=[(g.rk(A[n]-L-P),g.rk(-9*L//2+4*r-(k-2))) for r in (3,H-3)]
    return g

def normalize(q,rows):
    if q[0]!='E':q='E'+q
    rows=list(rows)
    if not rows:rows=[(1,-1)]
    if len(rows)%2:rows.append((1,-1))
    return q,rows

def test(prefix,clauses):
    expected=truth(prefix,clauses)
    q,rows=normalize(prefix,clauses)
    assert truth(q,rows)==expected
    details=[]
    for cut,joined in [(False,False),(True,False),(False,True)]:
        g=build(q,rows,cut,joined)
        pair,nodes=scan(g)
        assert pair[0]==pair[1]
        details.append((pair[0][0],pair[0][1],nodes))
    (c,a,_),(d,b,_),(k,t,_)=details
    assert a==expected==t and b and c-d==int(not a) and k==c+d and k%2==int(not a), (q,rows,details,expected)
    return [prefix,clauses,q,expected,details]

def main():
    cases=[]
    for n in [1,2]:
        for mask in range(1<<(1<<n)):
            for prefix in product('EA',repeat=n):
                cases.append((''.join(prefix),canonical(n,mask)))
    xor=((1,2),(-1,-2))
    cases.extend([('EA',xor),('AE',xor),('EAE',((3,-2),(2,-1),(-3,1)))])
    short='--quick' in sys.argv
    if short and '--write' in sys.argv:
        raise SystemExit('Use --write only for the complete run.')
    tested=cases[-3:-1] if short else cases
    ans=[]
    for j,(q,rows) in enumerate(tested):
        a=test(q,rows)
        if short or j>=len(cases)-3:print('example',a,flush=True)
        ans.append(a)
    print('eight-row + bridge + separated union',len(ans),'true',sum(a[3] for a in ans),
          'total boxes',sum(d[2] for a in ans for d in a[-1]),flush=True)
    s=json.dumps(ans,indent=1)+'\n'
    target=Path(__file__).resolve().parent/'eight_row.json'
    if '--write' in sys.argv:target.write_text(s,encoding='utf8')
    stored=target.read_text(encoding='utf8')
    if short:
        assert json.loads(s)==json.loads(stored)[-3:-1]
    else:
        assert s==stored and len(ans)==75 and sum(a[3] for a in ans)==37
    assert not truth('EA',xor)
    for fault,count in [('no_filter',1),('even',257)]:
        pair,n=scan(build('EA',xor,fault=fault))
        print('control',fault,pair,flush=True)
        assert pair==[(count,True),(count,True)]
    print('PASS')

if __name__=='__main__':main()
