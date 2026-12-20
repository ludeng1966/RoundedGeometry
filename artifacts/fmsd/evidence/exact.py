"""Exact finite binary32 rank arithmetic for the bounded benchmark domains."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import struct, json

ROOT = Path(__file__).resolve().parent
D = 1 << 23

@cache
def value(k):
    assert abs(k) <= 0x7f7fffff
    if k < 0:
        return -value(-k)
    e,m = divmod(k,D)
    return F(m + (D if e else 0))*F(2)**(max(1,e)-150)

@cache
def rank(x):
    if x < 0:
        return -rank(-x)
    if not x:
        return 0
    e = x.numerator.bit_length()-x.denominator.bit_length()
    e = max(-126,e-int(x < F(2)**e))
    k = (126+e)*D + round(x/F(2)**(e-23))
    assert k <= 0x7f7fffff
    return k

def wall(k):
    return (value(k)+value(k+1))/2

@cache
def add(a,b):
    return rank(value(a)+value(b))

def bits(k):
    return f'{abs(k)+(1<<31 if k<0 else 0):08x}'

def encode(x):
    h = struct.pack('>d',float(x)).hex()
    assert decode(h)==x
    return h

def decode(h):
    return F(struct.unpack('>d' if len(h)==16 else '>f',bytes.fromhex(h))[0])

def save(path,data):
    path.write_text(json.dumps(data,default=str,separators=(',',':'))+'\n',encoding='utf8')

def flatten(rows):
    return [x for row in rows for x in row]

def statement(path,B,W,P,scale=None):
    def coord(x):
        if scale is None:
            return encode(x)
        assert int(x*scale)==x*scale
        return str(int(x*scale))
    tokens = ['U' '11E' if scale is None else 'RSTMT',str(len(B)),str(len(W)),'2']
    if scale:
        tokens.append(str(scale))
    tokens += list(map(coord,flatten(B)))
    for w in W:
        for x in flatten(w):
            assert value(rank(x))==x
            tokens.append(str(rank(x)) if scale else bits(rank(x)))
    tokens += list(map(coord,flatten(P)))
    path.write_text(' '.join(tokens)+'\n',encoding='ascii')
    assert read(path)==(B,W,P)

def read(path):
    t = iter(path.read_text().split())
    tag = next(t)
    d,m,n = (int(next(t)) for _ in range(3))
    assert tag in ('U' '11E','RSTMT') and n==2
    den = int(next(t)) if tag=='RSTMT' else None
    def coord():
        return F(int(next(t)),den) if den else decode(next(t))
    B = [(coord(),coord()) for _ in range(d)]
    def guard():
        return value(int(next(t))) if den else decode(next(t))
    W = [[(guard(),guard()) for _ in range(d-1)] for _ in range(m)]
    P = [[coord() for _ in range(d)] for _ in range(n)]
    assert not list(t)
    return B,W,P

def image(B):
    return tuple((rank(l),rank(u)) for l,u in B)

def hull(x,y,e):
    return [(min(a,b)-e,max(a,b)+e) for a,b in zip(x,y)]

def inside(A,B):
    return all(l<=a<=b<=u for (a,b),(l,u) in zip(A,B))

def bands(W):
    return tuple(tuple((rank(l),rank(u)) for l,u in w) for w in W)

@cache
def accepts(W,k):
    return any(all(l<=add(k[0],r)<=u for (l,u),r in zip(w,k[1:])) for w in W)

def solve(W,R):
    """Prune whole rank boxes by monotonicity. A failed leaf returns its low corner."""
    a,b = R[0]
    spans = [(add(a,l),add(b,u)) for l,u in R[1:]]
    for i,w in enumerate(W):
        if inside(spans,w):
            return None, ['word',i]
    k = tuple(l for l,u in R)
    if not accepts(W,k):
        return k, ['bad',k]
    axes = {0} | {j for w in W for j,s in enumerate(spans,1) if not inside([s],[w[j-1]])}
    j = max(axes,key=lambda j:R[j][1]-R[j][0])
    l,u = R[j]
    assert l<u
    mid = (l+u)//2
    tree = ['split',j,mid]
    for part in ((l,mid),(mid+1,u)):
        bad,t = solve(W,R[:j]+(part,)+R[j+1:])
        if bad:
            return bad,t
        tree.append(t)
    return None,tree

