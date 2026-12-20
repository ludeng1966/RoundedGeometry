"""Finite checks of the displayed examples, separate from the general proofs."""
from fractions import Fraction as Q
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
figures = root.parent / 'figures'


def merged(blocks):
    # Transitive closure of overlapping classes, including singleton ports.
    classes = []
    for ports in blocks:
        current = set(ports)
        for previous in classes[:]:
            if previous & current:
                current.update(previous)
                classes.remove(previous)
        classes.append(current)
    return {''.join(sorted(p)) for p in classes}


def ports():
    left = ['au', 'bv', 'wx']
    right = ['duv', 'wx', 'e']
    joined = merged(left + right)
    public = set('abde')
    surviving = {''.join(sorted(set(group) & public))
                 for group in joined if public.intersection(group)}
    hidden = {group for group in joined if not public.intersection(group)}
    assert surviving == {'abd', 'e'} and hidden == {'wx'}
    assert merged(right+left) == joined
    assert merged([set(g) & public for g in left+right if set(g) & public]) != surviving
    src = (figures / 'join.tex').read_text(encoding='utf8')
    assert all(term in src for term in [r'\{a,b,d\}', r'\{e\}', r'\{w,x\}', r'\nu=1'])
    print('PASS Figure 3: two surviving classes and one newly sealed class')


def thickness():
    src = (figures / 'thick.tex').read_text(encoding='utf8')
    assert '(5,2) rectangle (7,4)' in src and '(3,3)--(9,3)' in src
    row = re.search(r'\\foreach \\y/\\x/\\t in \{([^}]+)\}', src).group(1)
    centers = [Q(entry.split('/')[1]) for entry in row.split(',')]
    assert centers == [Q(13,2), Q(15,2), Q(9)]
    # In the section [0,12] x [0,6], unit half-width. Endpoints of each
    # affine coordinate reach their extrema at the ends of the segment.
    assert all(0 < t-1 and t+1 < 12 and 0 < 3-1 < 3+1 < 6 for t in (3, 9))
    for left_owns_wall in (True, False):
        def ranks(t):
            assert 0 < t-1 < t+1 < 12
            low = (t-1 < 6 or (t-1 == 6 and left_owns_wall))
            high = (t+1 > 6 or (t+1 == 6 and not left_owns_wall))
            return {n for n, yes in ((1,low),(2,high)) if yes}
        assert [ranks(t) for t in centers] == [{1,2},{2},{2}]
        # The only contact event on this move is at center 7.
        event = Q(7)
        a, b = centers[0], centers[-1]
        tests = [a,(a+event)/2,event,(event+b)/2,b]
        assert all(ranks(y) <= ranks(x) for x,y in zip(tests,tests[1:]))
    print('PASS Figure 9: midpoint segment and three windows, both tie assignments')


def example():
    records = json.loads((root / 'eight_row.json').read_text(encoding='utf8'))
    target = [[1,2],[-1,-2]]
    examples = {p: (q,b,tuple(t[0] for t in values))
                for p, clauses, q, b, values in records if clauses == target and len(p) == 2}
    values = [[(x or y) and not (x and y) for x in (0,1)] for y in (0,1)]
    assert sum(map(sum,values)) == 2
    assert examples['EA'] == ('EA',any(map(all,values)),(298,297,595))
    assert examples['AE'] == ('EAE',all(map(any,values)),(2372,2372,4744))
    print('PASS two-variable example: same two passing assignments, distinct root decisions')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    ports()
    thickness()
    example()
