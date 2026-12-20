"""Exact checks of the displacement runs, two right-edge probes and stored trial medians."""
from pathlib import Path
from fractions import Fraction as Q
from statistics import median
from exact import value, rank
from decimal import Decimal, ROUND_HALF_UP
from struct import unpack_from,unpack,pack
from itertools import groupby
import csv,json,sys
root=Path(__file__).resolve().parent
data=root/'data'
def rn(x,p=24):
    x=Q(x)
    if not x:return x
    if x<0:return -rn(-x,p)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<Q(2)**e:e-=1
    assert -126 <= e < 127
    step=Q(2)**(e-p+1)
    return round(x/step)*step

def floatbits(x):
    return Q(unpack('>d' if len(x)==16 else '>f',bytes.fromhex(x))[0])

def read_scene():
    x=(data/'cloud.las').read_bytes()
    off,_,fmt,step,n=unpack_from('<IIBHI',x,96)
    assert (fmt,step,n)==(3,34,1065)
    assert unpack_from('<6d',x,131)==(.01,.01,.01,0.,0.,0.)
    xs=[unpack_from('<i',x,off+i*step)[0] for i in range(n)]
    ids=[i for i,t in enumerate(xs) if 8*t%100<75]
    assert len(ids)==772
    print('LAS, selected zero-based record indices',ids[:16])
    lines=(data/'voxel_16pts.las100').read_text().splitlines()
    st=(data/'voxel_16pts.stmt').read_text().split()
    assert lines[1].split()==st[1:]
    cm=list(map(int,lines[0].split()[1:]))
    assert cm==[-63700000]+[xs[i] for i in ids[:16]]
    P=list(map(floatbits,st[-34:-17]))
    E=list(map(floatbits,st[-17:]))
    dec=[Q(x,100) for x in cm]
    assert P==[rn(t,53) for t in dec]
    assert E==[p+(-2 if i==0 else 2) for i,p in enumerate(P)]
    assert list(map(floatbits,st[4:38]))==[x for p,q in zip(P,E)
                for x in [min(p,q)-Q(1,16),max(p,q)+Q(1,16)]]
    G=list(map(floatbits,st[38:70]))
    for i,x in enumerate(dec[1:]):
        b=(x*8//1)/Q(8)+P[0]
        l,h=G[2*i:2*i+2]
        assert l==b and b+Q(1,16)<=h<b+Q(1,8)
        assert h==value(rank(b+Q(1,8))-1)
    return dec,P

def motion(points):
    res=[(t*800)%100 for t in points[1:]]
    theta=75-max(res)
    assert 0<theta<=8 and min(res)>0
    assert min(res)-theta>-25
    assert 25+2*theta<50
    # Enumerate *all* singleton ties and intervening open intervals, at 1/800 m scale.
    cuts={Q(0),Q(1600)}
    for r in [Q(0)]+res:
        for i in range(35):
            wall=25+50*i-r
            if 0<wall<1600: cuts.add(wall)
    cuts=sorted(cuts)
    def bad(u):
        vals=[rn(t+u/800) for t in [-points[0]]+points[1:]]
        return any(rn(y-vals[0]) not in (b,b+Q(1,16))
                   for y,b in zip(vals[1:],[Q((t*8)//1,8)+points[0] for t in points[1:]]))
    atoms=[]
    for i,v in enumerate(cuts):
        if i:
            a=cuts[i-1]
            atoms.append((bad((a+v)/2),a,v,0))
        atoms.append((bad(v),v,v,1))
    good=0;runs=[]
    for flag,group in groupby(atoms,key=lambda t:t[0]):
        items=list(group)
        if flag:
            runs.append((items[0][1],items[-1][2],items[0][-1],items[-1][-1]))
        else:good+=1
    assert good==33 and len(runs)==32
    assert runs==[w for k in range(0,1600,100)
                     for w in [(k+theta,k+25,1,1),(k+theta+50,k+75,0,0)]]
    length=sum(b-a for a,b,_,_ in runs)/800
    print('theta',theta,'supremum',theta/800,'good / bad',good,len(runs),'bad length',length)
    return dict(residues=list(map(str,res)),supremum=str(theta/800),good=good,
                bad_length=str(length),runs_in_ticks=[[str(a),str(b),m,n] for a,b,m,n in runs])

def engine():
    extension=rn(Q(1,10)); e=rn(Q('0.00005'),53)
    for residue,word in [(Q('511.90004'),'44000001'),(Q(536870737,2**20),'44000664')]:
        y=rn(residue,53); a=rn(rn(y)+extension)
        lo,hi=[rn(rn(rn(y+extension,53)+sign*e,53)) for sign in (-1,1)]
        assert lo<a==hi and pack('>f',float(a)).hex()==word
        print('mixed precision',str(residue),float(a),word)
    assert Q(2)**-17+2*Q(2)**-16+Q(2)**-44<e
    rows=list(csv.reader((data/'box2d_rebasing_control.csv').read_text().splitlines()))[1:]
    assert [[sum(int(r[j]) for r in rows[a::2]) for j in range(2,6)] for a in range(2)]==[
             [2667,203,85,0],[20288,19048,19394,0]]
    trials=json.loads((data/'paired_refinement_165_trials.json').read_text(),parse_float=Decimal)
    expected={
        'bench_m32_wide': ('24.05','23261.79','83.53','278.48'),
        'bench_walk_4400': ('22.33','2057.55','49.48','41.58'),
        'bench_walk_4400_late_neg': ('22.26','2050.06','47.96','42.75'),
        'bench_d32_m8_mix_walk': ('21.05','271.45','113.97','2.38')}
    def show(a):return str(Decimal(a).quantize(Decimal('0.01'),rounding=ROUND_HALF_UP))
    ratios=[]
    assert expected.keys()<=trials.keys()
    assert len(trials)==11
    for name,x in trials.items():
        groups=[x[k+'_trials_ms'] for k in ['cpp','baseline_lean','refined_lean']]
        assert all(len(s)==5 for s in groups)
        med=[median(t) for t in groups]
        ratios.append(Decimal(med[1])/Decimal(med[2]))
        row=tuple(map(show,med+[ratios[-1]]))
        if name in expected:assert row==expected[name],(row,name)
        print(name,*row)
    assert (show(min(ratios)),show(max(ratios)))==('2.38','278.48')
if __name__=='__main__':
    a,b=map(motion,read_scene())
    assert (a['supremum'],a['bad_length'])==('7/800','18/25')
    assert (b['supremum'],b['bad_length'])==('9395241/1073741824','24159191/33554432')
    text=json.dumps([a,b],indent=2)+'\n'
    target=data/'displacement.json'
    if '--write' in sys.argv:target.write_text(text,encoding='utf-8')
    assert target.read_text(encoding='utf-8')==text
    engine()
