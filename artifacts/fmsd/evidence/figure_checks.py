"""Check the plot data in Figures 3 and 8 using exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
import re

from critical import active, interval
from exact import ROOT, bands, hull, image, read, solve, value, wall

fig = ROOT.parent / 'figures'
curves = (fig / 'profiles.tex').read_text(encoding='utf8')
drawing = (fig / 'barrier.tex').read_text(encoding='utf8')


def data(key, index):
    return re.findall(r'\\def\\' + key + r'\{([^}]+)\}', curves)[index]


def points(s):
    return [tuple(map(int, xy)) for xy in re.findall(r'\((\d+),(\d+)\)', s)]


def edges(s):
    return {(x, y) for part in s.split() for x, y in
            zip(points(part), points(part)[1:])}


for panel, width in enumerate((4, 8)):
    vertices = points(data('profile', panel))
    solid = edges(data('solidpart', panel))
    dashed = edges(data('openpart', panel))
    marks = {}
    for key in ('openpoints', 'closedpoints'):
        for xy in data(key, panel).split(','):
            xy = tuple(map(int, xy.split('/')))
            assert xy not in marks
            marks[xy] = key == 'closedpoints'
    assert set(marks) == set(vertices)
    assert vertices[0][0] == 0 and vertices[-1][0] == 16
    assert not solid & dashed and solid | dashed == set(zip(vertices, vertices[1:]))
    for (x, y), (u, v) in zip(vertices, vertices[1:]):
        assert u > x and abs(v-y) == u-x and (x+y) % 2 == 0
        # At slope +/-1 a moving endpoint t +/- r crosses an even wall
        # only at an integer t. Test each such point and each open stratum.
        for j in range(2*x, 2*u+1):
            t = Q(j, 2)
            r = y + (t-x)*(v-y)/(u-x)
            hit = marks.get((t, r), ((x, y), (u, v)) in solid)
            for flag, expected in [(-1, False), (0, hit), (1, True)]:
                z = interval(t, r, flag)
                assert active(z, z, width) == expected, (t, r, flag)
print('PASS Figure 3: both clearance profiles, their segments and all endpoint flags')


def combine(parts):
    """Union of intervals (left, right, left_included), all right closed."""
    result = []
    for lo, hi, closed in sorted(parts, key=lambda p: (p[0], not p[2])):
        if result and lo <= result[-1][1]:
            result[-1][1] = max(hi, result[-1][1])
        else:
            result.append([lo, hi, closed])
    return result


box, words, pins = read(ROOT / 'data' / 'oblique_detour_5d.stmt')
modes = bands(words)
offset = [(lo+hi)/2 for lo, hi in box]
assert [(hi-lo)/2-29 for lo, hi in box] == [1, 33, 33, 33, 33]
(a, b), *targets = image(box)
assert a == b and value(a) == offset[0]
for i, (lo, hi) in enumerate(targets, 1):
    assert hi == lo+1 and lo % 2 == 0 and wall(lo) == offset[i]
# At radius 29 the rank range is constant on each of these three intervals.
pieces = [(-33, -29, True), (-29, 29, False), (29, 33, False)]
single, joint = [], []
for cells in product(pieces, repeat=4):
    z = [offset[0]] + [m+r for m, (_, r, _) in zip(offset[1:], cells)]
    if solve(modes, image(hull(z, z, Q(29))))[0] is not None:
        continue
    left, right, flags = zip(*cells)
    single.append((left[0]-1, right[0]+1, flags[0]))
    joint.append((4*sum(left)-1, 4*sum(right)+1, all(flags)))
assert combine(single) == [[-34, 34, True]]
assert combine(joint) == [[-529, -215, True], [215, 529, False]]
assert r'\draw[band] (-34,0)--(34,0)' in drawing
assert r'\draw[band] (-529,0)--(-215,0) (215,0)--(529,0)' in drawing
assert r'fill=white,line width=1pt] (215,0)' in drawing
p, q = pins
for i in range(1, 5):
    arm = p[:i]+[q[i]]+p[i+1:]
    for z, expected in zip([p, arm, q], [(-32, -512), (32, -256), (32, 512)]):
        e, *d = [t-m for t, m in zip(z, offset)]
        assert (d[i-1]-e, e+4*sum(d)) == expected
print('PASS Figure 8: 81 target strata, both projected sets, the pins and four arm tips')
