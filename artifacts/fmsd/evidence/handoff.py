"""Re-prove the 8-D tube envelopes and encode a joint max certificate.

Use python handoff.py --write to regenerate the witness.  No third-party modules.
"""
from fractions import Fraction as F
from pathlib import Path
from math import prod
from functools import lru_cache
import json,sys
data=Path(__file__).resolve().parent/'data'
scene=json.loads((data/'path.json').read_text(encoding='utf-8'))
radius=F(scene['rho'])
B=[list(map(F,p)) for p in scene['B']]
W=[[list(map(F,p)) for p in row] for row in scene['W']]
V=[list(map(F,p)) for p in scene['V']]

@lru_cache(None)
def value(k):
    if k<0: return -value(-k)
    e,n=divmod(k,1<<23)
    assert e<255
    if e==0: return F(n,1<<149)
    return (n+(1<<23))*F(2)**(e-150)

def key(x):
    if x<0: return -key(-x)
    if not x: return 0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**e: e-=1
    if e < -126: return round(x*2**149)
    assert e<128
    return (e+126)*(1<<23)+round(x/F(2)**(e-23))

def ranks(box):return [(key(l),key(h)) for l,h in box]
def check(box,tree):
    if tree[0]=='word':
        w=W[tree[1]]
        for j,(a,b) in enumerate(w,1):
            for side in (0,1):
                y=value(key(value(box[0][side])+value(box[j][side])))
                assert a<=y<=b,(j,a,b,y)
        return 1
    _,i,k,L,R=tree
    a,b=box[i]
    assert a<=k<b
    return check(box[:i]+[(a,k)]+box[i+1:],L)+check(box[:i]+[(k+1,b)]+box[i+1:],R)

def hull(x,y,r):
    return [(min(a,b)-r,max(a,b)+r) for a,b in zip(x,y)]

def tick(x):
    a=x*1000*2**1074
    assert a.denominator==1
    return a.numerator
def wall(k):return (value(k)+value(k+1))/2

def fit(a,b):
    for w,row in enumerate(W):
        if all(wall(key(l)-1)<value(a[j])+value(a[0])
            and value(b[j])+value(b[0])<wall(key(h))
            for j,(l,h) in enumerate(row,1)):
            return w
    return None
def vec(it):return ','.join(map(str,it))

def leg(x,y,depth=0):
    extra=F(1,1000*2**1074)
    span=ranks(hull(x,y,radius+extra))
    a,b=zip(*span)
    w=fit(a,b)
    cost=0
    if w is None:
        if depth<4:
            m=[(u+v)/2 for u,v in zip(x,y)]
            return leg(x,m,depth+1)+leg(m,y,depth+1)
        a,b=zip(*ranks(hull(x,y,radius)))
        cost=prod(hi-lo+1 for lo,hi in zip(a,b))
    tag='qband' if w is not None else 'qwalk'
    dest='end' if y==V[-1] else vec(map(tick,y))
    return [(':'.join([tag,str(w or 0),'0',dest,vec(a),vec(b),vec([0]*8)]),cost)]

def run():
    raw=(data/'sensor_handoff_8d.rstmt').read_text().split()
    assert raw[:5]==['RSTMT','8','3','2','1000']
    expected=[int(t*1000) for z in B for t in z]+[key(t) for w in W for j in w for t in j]
    expected += [int(t*1000) for v in [V[0],V[-1]] for t in v]
    assert expected==list(map(int,raw[5:]))
    parts=[]; leaves=[]
    for x,y,t in zip(V,V[1:],scene['tubes']):
        box=hull(x,y,radius)
        assert all(a<=l<=h<=b for (a,b),(l,h) in zip(B,box))
        assert [list(z) for z in box]==[list(map(F,z)) for z in t['box']]
        assert [list(z) for z in ranks(box)]==t['ranks']
        leaves.append(check(ranks(box),t['proof']))
        parts+=leg(x,y)
    assert leaves==[66,19,50]
    assert len(parts)==21 and sum(bool(c) for _,c in parts)==7 and sum(c for _,c in parts)==398400
    offending=V[0][7]+radius
    assert offending==F(2097152)+F(1,8)
    k=key(offending)
    assert k%2==0 and wall(k)==offending
    y=value(key(value(k+1)+value(key(V[0][0]))))
    assert all(not (w[-1][0]<=y<=w[-1][1]) for w in W)
    print('PASS 8-D rational segment covers',leaves,'first higher output',y)
    print('pieces',len(parts),'multi-mode pieces',sum(bool(c) for s,c in parts),'tuples',sum(c for s,c in parts))
    neg=(data/'upper.cert').read_text().strip().split(';')[1]
    return 'max;'+'|'.join(s for s,c in parts)+';'+neg+'\n'

if __name__=='__main__':
    out=data/'sensor_max.cert'
    text=run()
    if '--write' in sys.argv:out.write_text(text,encoding='utf-8')
    assert text==out.read_text(encoding='utf-8')
