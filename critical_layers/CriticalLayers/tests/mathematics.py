"""One-dimensional controls, canonical partitions, symmetries and graph motion."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random
from grid import canonical, contains, raw_checker
from physical import A, AXES, M, Y, Case, elementary, meets, mid, scalar


def intervals(cuts, predicate):
    atoms = elementary(cuts)
    accepted = [predicate(mid(a)) for a in atoms]
    result = []
    i = 0
    while i < len(atoms):
        if not accepted[i]:
            i += 1
            continue
        j = i
        while j+1 < len(atoms) and accepted[j+1]:
            j += 1
        result.append((atoms[i][0], atoms[j][1], i % 2 == 0, j % 2 == 0))
        i = j+1
    return result


def line(walls, safe, r, mode):
    """All centre cells on a line. The two outer intervals are unsafe."""
    r = F(r)
    lo, hi = min(walls)-r-2, max(walls)+r+2
    holes = [a for a in elementary([lo, hi] + list(walls)) if not safe(mid(a))]
    def good(x):
        if mode == "closed" or (mode == "limit" and r == 0):
            return not any(meets(a, x-r, x+r) for a in holes)
        if mode == "strict":
            return not any(a <= x+r and x-r <= b for a,b in holes)
        return not any(a < x+r and x-r < b for a,b in holes)
    return intervals([lo, hi]+[w+v for w in walls for v in (-r, r)], good)


def gap(walls, a, b):
    return 0 <= a < b and not any(a < F(y-x,2) < b for x in walls for y in walls if x < y)


def line_tests():
    b = F(1, 2)
    split = lambda x: -1 <= x <= 1 and x != 0
    assert gap([-1,0,1], 0, b)
    assert line([-1,0,1], split, b, "closed") == []
    assert line([-1,0,1], split, b, "limit") == [(-b,-b,True,True),(b,b,True,True)]
    def two(x):
        return -b if x < 0 else b
    for k in range(2, 32):
        x = F(1, 2**k)
        assert abs(-x-two(-x)) == abs(x-two(x)) == b-x
        assert two(x)-two(-x) == 1
    closed = lambda x: 0 <= x <= 10
    assert line([0,10], closed, b, "closed") == [(b,10-b,True,True)]
    assert line([0,10], closed, 2, "closed") == [(2,8,True,True)]
    left_open = lambda x: 0 < x <= 10
    assert line([0,10],closed,1,"closed") == [(1,9,True,True)]
    assert line([0,10],left_open,1,"closed") == [(1,9,False,True)]
    for mode in ("limit","strict"):
        assert line([0,10],closed,1,mode) == line([0,10],left_open,1,mode)
    walls = [0, 0, 10, 10]
    assert gap(walls,0,5)
    assert line(walls, closed, 5, "limit") == [(5,5,True,True)]
    for empty in (lambda _: False, lambda x: x == 0):
        assert not line(walls, empty, 0, "strict")
        assert not line(walls, empty, b, "limit")
    def c(x):
        return min(x, 10-x)
    def push(x, t):
        return min(10-t, max(t,x))
    triples = 0
    times = [F(j,4) for j in range(21)]
    for x in (F(i,4) for i in range(1,40)):
        assert push(x,c(x)) == x and push(x,5) == 5
        for u in times:
            for v in (t for t in times if t >= u):
                a, y = push(x,u), push(x,v)
                assert c(a) == max(u,c(x)) and c(y) == max(v,c(x))
                assert abs(y-a) == c(y)-c(a)
                assert push(a,v) == push(y,u) == y
                triples += 1
    assert not gap([0,2],0,2) and gap([0,2],0,1) and gap([0,2],1,2)
    assert line([0,2],lambda x: 0 <= x <= 2,1,"closed") == [(1,1,True,True)]
    assert not line([0,2],lambda x: 0 <= x <= 2,F(5,4),"closed")
    return {"A-R1": {"core":["-1/2","1/2"], "closed":[], "approach_pairs":30},
            "A-R2": {"intervals":["[1/2,19/2]","[2,8]"], "pin_1_exits":True, "equal_field_at_one":["[1,9]","(1,9]"]},
            "A-R3": {"triples":triples, "empty_cases":2, "repeated_walls":True},
            "A-R4": {"rejected":[0,2], "split_at":1}}


def packing(packed):
    report = []
    for n in range(1,7):
        capacities = [n//j for j in range(1,n+1)]
        reps = {canonical(x) for x in product(range(n),repeat=n)}
        assert reps == {q for q in packed if len(q)==n}
        assert len(reps) == [1,2,5,15,52,203][n-1]
        base = [j for j,w in enumerate(capacities) for _ in range(w)]
        marked = [sum(capacities[:j]) for j in range(n)]
        needed = [0]*n
        for f in sorted(reps):
            order = sorted(range(n), key=lambda j: (-f.count(j), j))
            sizes = [f.count(j) for j in order]
            needed = list(map(max, needed, sizes))
            assert all(a <= b for a,b in zip(sizes, capacities))
            target = [marked[order.index(q)] + f[:i].count(q) for i,q in enumerate(f)]
            positions = list(range(len(base)))
            for i in reversed(range(n)):
                j = positions.index(target[i])
                positions[marked[i]], positions[j] = positions[j], positions[marked[i]]
            assert sorted(positions)==list(range(len(base)))
            actual = packed[f]
            assert actual == tuple(base[i] for i in positions)
            assert canonical(actual[i] for i in marked) == f
            assert Counter(actual)==Counter(base)
        assert needed == capacities
        report.append(dict(n=n, functions=n**n, partitions=len(reps), bits=(len(reps)-1).bit_length(),
                           capacities=capacities, positions=sum(capacities), dimension=len(base)+2))
    return report


def permutation_trials():
    rng = Random(966731)
    trials = changed = pairs = 0
    first = None
    for n in range(2,7):
        edges = tuple(product(range(n), range(n,2*n)))
        def case(f, inside):
            return Case(2*n, edges, sum(1 << (n*i+v) for i,v in enumerate(f)), inside)
        for k in range(24):
            f = [rng.randrange(n) for _ in range(n)]
            L, R = list(range(n)), list(range(n))
            rng.shuffle(L)
            rng.shuffle(R)
            g = [0]*n
            for i in range(n):
                g[L[i]] = R[f[i]]
            for i in range(n):
                for j in range(n):
                    assert (f[i]==f[j]) == (g[L[i]]==g[L[j]])
                    pairs += 1
            diff = canonical(f) != canonical(g)
            if diff and first is None:
                first = dict(assignment=f, moved=g, left_image=L, right_image=R,
                             before=canonical(f), fixed_labels_after=canonical(g))
            changed += diff
            for phase in (False, True):
                old, new = case(f, phase), case(g, phase)
                axes = L+[n+j for j in R]
                axes += ([2*n+n*L[i]+R[j] for i in range(n) for j in range(n)] if phase else [2*n])
                def perm(x):
                    w = [None]*len(x)
                    for i,j in enumerate(axes):
                        w[j] = x[i]
                    return tuple(w)
                assert Counter(map(perm, old.words()))==Counter(new.words())
                assert perm(old.base[1:])==new.base[1:]
                for i in range(2*n):
                    assert perm(old.pin(i)[1:]) == new.pin(axes[i])[1:]
                trials += 1
    assert first and changed > 0
    return dict(seed=966731, programs=trials, label_pair_comparisons=pairs,
                fixed_label_changes=changed, first_change=first)


def projection(case, r, x):
    top = max(0, *x)
    allowed = case.edges if r < case.rho else case.live if r == case.rho else ()
    ans = []
    for i, z in enumerate(x):
        score = F(0)
        for j in range(case.n):
            if i != j and tuple(sorted((i,j))) not in allowed:
                continue
            rest = max([0]+[v for k,v in enumerate(x) if k!=i and k!=j])
            score = max(score, min(16+z-top, 4*(z-rest)))
        ans.append(score)
    return tuple(ans)


def motion_trial(case, words, r):
    xdata = scalar("X",r)
    pdata = tuple(scalar(t,r) for t in case.ports)
    actual = raw_checker(case, words, xdata, pdata)
    @cache
    def xindex(x):
        return contains(xdata[0], x)
    @cache
    def pindex(i,t):
        return contains(pdata[i][0], t)
    def accepted(x):
        assert -3+r <= x[0] <= 3-r
        yy = actual(tuple(xdata[2][xindex(t)] for t in x[1:case.n+1]))
        return yy and all(y >> pindex(i,t) & 1 for i,(y,t) in enumerate(zip(yy,x[case.n+1:])))
    def blend(x,y,t):
        return tuple(a+(b-a)*t for a,b in zip(x,y))
    levels = [F(0),F(1,4),F(1,2),F(3,4),F(1)]
    hub = (F(0),)*len(case.ports) if case.inside else (case.rho if r <= case.rho else F(6),)
    samples = [case.pin(i) for i in range(case.n)]
    edges = case.edges if r < case.rho else case.live if r == case.rho else ()
    for i,j in sorted(edges):
        for i0,j0 in ((i,j),(j,i)):
            for v in (-4,0,1,3,6,9,13,16,19):
                xx = [F(1)]*case.n
                xx[i0],xx[j0] = F(16), F(v)
                samples.append((3-r,)+tuple(xx)+hub)
            node = case.pin(i0)[1:1+case.n]
            bend = tuple(16 if k in (i,j) else 0 for k in range(case.n))
            for t in levels:
                leg = blend(node,bend,t)
                assert projection(case,r,leg) == leg
                samples.append((0,)+leg+hub)
    for i in range(case.n):
        x = [F(-3) if k%2 else F(1) for k in range(case.n)]
        x[i] = 10 + r + F(1,256)
        ports = tuple(F(AXES[a][2])-r for a in case.ports)
        samples.append((r-3,)+tuple(x)+ports)
    checks = 0
    for p in samples:
        x = p[1:1+case.n]
        y = projection(case,r,x)
        assert max(y) == 16 and min(y) >= 0
        support = tuple(i for i,z in enumerate(y) if z>0)
        assert len(support)==1 or support in edges
        assert projection(case,r,y) == y
        midpt = (0,)+x+hub
        end = (0,)+y+hub
        for t in levels:
            assert accepted(blend(p,midpt,t)) and accepted(blend(midpt,end,t))
            checks += 2
    return checks
