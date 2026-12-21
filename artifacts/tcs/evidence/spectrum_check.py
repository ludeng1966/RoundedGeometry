"""Check the local midpoint and station arithmetic. No path decision is inferred from a mesh."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from eight import build, normalize, truth
import json

root = Path(__file__).resolve().parent.parent

def checks():
    assert round(Q(-5,2)) == -2 and round(Q(7,2)) == 4
    hist = Counter()
    records = json.loads((root/'evidence/eight_row.json').read_text(encoding='utf8'))
    for prefix, clauses, standard, expected, _ in records:
        q, rows = normalize(prefix, clauses)
        assert q == standard and truth(q,rows) == expected
        g = build(q,rows)
        assert g.start == g.N//2 and g.N == 16 * 8**len(q)
        assert g.start%4 == 0 and g.L == 2**g.f
        # Divide all coordinates by the shifted anchor spacing. The anchor
        # indices are L+lambda. round(Fraction) implements exact ties-to-even.
        count = 0
        for k in range(g.start+2, g.start+g.N, 4):
            r = g.L+k
            for sign in (-1,1):
                assert round(Q(2*r+sign,2)) == r
                assert round(Q(4*r+3*sign,4)) == r+sign
                assert (k+sign)%4 != 2 and g.start <= k+sign < g.start+g.N
            count += 1
        assert count == g.N//4
        # A target index a=u+2-l has nominal sum -7/2+(4a+lambda)h.
        # The output spacing is 2h and Z_u=-7/2+(4u+2)h.
        for u in [0,8,16,16*(len(q)+2)-8]:
            l= g.start//4
            a=u+2-l
            for k in range(4*l+2,4*l+7):
                raw=Q(-7*g.L,2)+4*a+k
                output=round(raw/2)*2
                assert Q(-7*g.L,2)+4*u+2 <= output <= Q(-7*g.L,2)+4*(u+8)+2
        for t in (0,g.f+1):
            radius=Q(2**t,2*g.L)
            assert radius == Q(2**t,2**(g.f+1))
            if t: assert radius == 1
        hist[len(q),g.f,expected] += 1
        hist['live'] += count
    assert len(records) == 75
    keys = sorted({(d,f) for d,f,b in [k for k in hist if isinstance(k,tuple)]})
    out = []
    for d,f in keys:
        yes,no=hist[d,f,True],hist[d,f,False]
        out.append(f'{d} & {f} & {yes} & {no} & {yes+no} & $2^{{-{f+1}}}$ & $1$'+r'\\')
    ntrue=sum(hist[d,f,True] for d,f in keys)
    nfalse=sum(hist[d,f,False] for d,f in keys)
    assert (ntrue,nfalse,hist['live'])==(37,38,79232)
    out.extend([r'\midrule',f'Total & & {ntrue} & {nfalse} & {ntrue+nfalse} & & '+r'\\'])
    rows='\n'.join(out)+'\n'
    print(rows, 'Live slices',hist['live'])
    assert (root/'supplement/spectrum.tex').read_text(encoding='utf8')==rows
    print('PASS midpoint and band tests, 75 normalized inputs')

if __name__=='__main__':
    checks()
