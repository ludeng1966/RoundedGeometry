"""Exact one-cell examples for Theorem 7.1. No floating-point comparison is used."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
if not __debug__:
    sys.exit('Use Python assertions.')
eps=Q(1)
p,emin,emax=3,5,6
step=Q(2)**(emin-(p-1))
assert step==8
rows=[]
for w in (Q(3,2),Q(2),Q(5,2),Q(3),Q(4),Q(6)):
    a=w/2
    # Each input is in the interior of the rank-zero cell.
    assert a < step/2
    # Every extremum of x + [-eps,eps] must belong to the target interval.
    lo,hi=-a+eps,a-eps
    closed=int(lo<=hi)
    interior=int(lo<hi)
    def survives(t,strict):
        return all((-a<q<a if strict else -a<=q<=a) for q in (t-eps,t+eps))
    for t in {lo,hi,Q(0),-a,a}:
        for strict in (True,False):
            assert survives(t,strict)==(lo<t<hi if strict else lo<=t<=hi)
    if w==2:
        assert lo==hi==0 and closed==1 and interior==0
    if w>2:assert closed==interior==1
    def interval(l,h,strict):
        if l>h or (strict and l==h):return r'\varnothing'
        if l==h:return r'\{0\}'
        return ('(' if strict else '[')+str(l)+','+str(h)+(')' if strict else ']')
    vals=[str(w),interval(lo,hi,False),interval(lo,hi,True),str(closed),str(interior)]
    rows.append(' & '.join('$'+a+'$' for a in vals)+r' \\')
s='\n'.join(rows)+'\n'
path=Path(__file__).resolve().parents[1]/'supplement'/'width.tex'
if '--write' in sys.argv:path.write_text(s,encoding='utf8',newline='\n')
assert s==path.read_text(encoding='utf8')
print('PASS six rational clipped cubes, strict and closed tracks')
