"""Physical erosion by quantifier elimination over exact product cells.

For each horizontal centre cell the program is evaluated on every attainable
raw horizontal/port type. We verify, rather than assume, that its admissible
raw port relation is a Cartesian product. Thus all centre port tuples can be
checked with one mask per port. A contiguous run of safe port cells is a
convex interval. Incidence always uses one direction of closure for the
entire product, including all simultaneous face and corner contacts.
"""
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import prod
from physical import AXES, Case, XANY, LOW, HIGH, scalar, mid, meets


class Union:
    def __init__(self, n=0):
        self.parent = list(range(n))

    def add(self):
        i = len(self.parent)
        self.parent.append(i)
        return i

    def root(self, i):
        p = self.parent
        while p[i] != i:
            p[i] = p[p[i]]
            i = p[i]
        return i

    def join(self, i, j):
        i, j = self.root(i), self.root(j)
        if i != j:
            self.parent[max(i, j)] = min(i, j)


def canonical(items):
    names = {}
    return tuple(names.setdefault(i, len(names)) for i in items)


def graph_components(case, r, track='closed'):
    if r > 3 or (r == 3 and track == 'strict'):
        return ()
    e = case.edges if r < case.rho else case.live if r == case.rho else ()
    if r == case.rho and track != "closed":
        e = case.edges if track == "limit" else ()
    u = Union(case.n)
    for i, j in e:
        u.join(i, j)
    return canonical(u.root(i) for i in range(case.n))


def bits(xs):
    return sum(1 << x for x in xs)


@cache
def runs(mask):
    result = []
    while mask:
        f = mask & -mask
        v = 0
        while f & mask:
            v |= f
            f <<= 1
        result.append(v)
        mask ^= v
    return tuple(result)


@cache
def closure(x):
    # In the alternating singleton / interval order only odd indices
    # contribute additional points to the closure.
    open_cells = x & int("10" * (1 + x.bit_length() // 2), 2)
    return x | (open_cells << 1) | (open_cells >> 1)


def faces(x):
    # Not just codimension one. A direct corner incidence is allowed.
    return product(*((k, k-1, k+1) if k % 2 else (k,) for k in x))


def contains(atoms, t):
    found = [i for i, a in enumerate(atoms) if meets(a, t, t)]
    assert len(found) == 1
    return found[0]


def incidence(blocks, marked, full=False, faces_of=faces):
    # blocks[x] lists (port masks, id), for one horizontal elementary product.
    u = Union()
    cells = {}
    for x, w in blocks.items():
        if full:
            # Independent comparison without port-run merging for the floor.
            assert len(w) == 1
            for i in range(w[0].bit_length()):
                if w[0] >> i & 1:
                    cells[x+(i,)] = [((), u.add())]
        else:
            cells[x] = [(v, u.add()) for v in product(*(runs(m) for m in w))]
    contacts = corners = 0
    for x, source in cells.items():
        for y in faces_of(x):
            if x == y or y not in cells:
                continue
            for v, i in source:
                for w, j in cells[y]:
                    if all(closure(a) & b for a, b in zip(v, w)):
                        contacts += 1
                        corners += sum(a != b for a, b in zip(x, y)) > 1
                        u.join(i, j)
    pins = []
    for x, ports in marked:
        if full:
            x, ports = x+ports, ()
        match = [i for v, i in cells[x] if all(a >> b & 1 for a, b in zip(v, ports))]
        assert len(match) == 1, (x, ports)
        pins.append(u.root(match[0]))
    assert set(pins) == {u.root(i) for i in range(len(u.parent))}, "component misses all stations"
    return canonical(pins), (len(u.parent), contacts, corners)


def word_masks(words, column, types):
    return tuple(bits(i for i, word in enumerate(words) if word[column] in ty) for ty in types)


def horizontal_states(tag, r, track):
    z = mid(tag)
    if track == "strict" and (z-r == -8 or z+r == 24):
        return None
    if track == "limit" and r > 0:
        return (z+r <= 6, z-r >= 10)
    return (z+r < 6, z-r > 10)


def raw_checker(case, words, xdata, vertical):
    """Build a truth-function evaluator from *exported* physical guards."""
    xm = tuple(word_masks(words, i, xdata[1]) for i in range(case.n))
    ym = tuple(word_masks(words, case.n + j, data[1]) for j, data in enumerate(vertical))
    start = (1 << len(words)) - 1
    classes = list(product(*(range(len(m)) for m in ym)))
    vertical_words = []
    for v in classes:
        valid = start
        for k, j in enumerate(v):
            valid &= ym[k][j]
        vertical_words.append(valid)

    @cache
    def accepted(images):
        horizontal = {start}
        for m, ty in zip(xm, images):
            if -1 in ty:
                return None
            horizontal = {v & m[j] for v in horizontal for j in ty}
            if 0 in horizontal:
                return None
        # all horizontal perturbations, each allowed a different word
        options = [v for v, w in zip(classes, vertical_words) if all(h & w for h in horizontal)]
        if not options:
            return None
        projections = [set(q) for q in zip(*options)]
        # options are distinct and already a subset of the product
        assert len(options) == prod(map(len, projections)), "a non-product fibre requires splitting"
        masks = tuple(bits(i for i, types in enumerate(data[2]) if allowed.issuperset(types))
                      for data, allowed in zip(vertical, projections))
        return masks if all(masks) else None

    return accepted


def predicted(case, r, vertical, track):
    """A separately computed B5 expression. Never used to form actual cells."""
    def inside_box(k, y):
        _, lower, upper = AXES[case.ports[k]]
        return track != "strict" or lower < y-r and y+r < upper
    all_ports = tuple(bits(i for i, a in enumerate(v[0]) if inside_box(k, mid(a)))
                      for k, v in enumerate(vertical))
    window = {}
    for e, pair in enumerate(case.edges):
        k = e if case.inside else 0
        def fits(y):
            if not inside_box(k, y):
                return False
            if track == "limit" and r > 0:
                return (-2 <= y-r and y+r <= 2) if case.inside else (0 <= y-r and y+r <= 5)
            if track == "strict":
                return (-2 < y-r and y+r < 2) if case.inside else (0 < y-r and y+r < 5)
            if case.inside:
                if pair in case.live:
                    return -2 <= y-r and y+r <= 2
                return -2 < y-r and y+r < 2
            return y+r <= 5 and (0 < y-r or (y-r == 0 and pair in case.live))
        win = bits(i for i, a in enumerate(vertical[k][0]) if fits(mid(a)))
        window[pair] = all_ports[:k]+(win,)+all_ports[k+1:] if win else None

    @cache
    def answer(labels):
        if None in labels:
            return None
        high = [i for i, (_, h) in enumerate(labels) if h]
        rivals = tuple(i for i, (low, _) in enumerate(labels) if not low)
        if not high or len(rivals) > 2:
            return None
        if len(rivals) == 1:
            if case.flags and not case.flags[high[0]] and (track == "closed" or r == 0 and track == "limit"):
                return (all_ports[0] & bits(i for i,a in enumerate(vertical[0][0]) if mid(a)+r < 9),)
            return all_ports
        return window.get(rivals)

    return answer


def grid(case, r, words, check=True, expand=False, track='closed'):
    r = F(r)
    assert r >= 0
    if case.flags:
        return roof_grid(case,r,words,track)
    alpha = scalar("A", r, track)
    if not alpha[0]:
        assert (r > 3 or (r == 3 and track == 'strict')) and graph_components(case, r, track) == ()
        return {"r": str(r), "empty_anchor": True, "components": 0, "labels": []}
    xdata = scalar("X", r, track)
    vertical = tuple(scalar(a, r, track) for a in case.ports)
    all_atoms = [len(alpha[0])] + [len(xdata[0])]*case.n + [len(v[0]) for v in vertical]
    actual = raw_checker(case, words, xdata, vertical)
    expected = predicted(case, r, vertical, track)
    phases = tuple(horizontal_states(t, r, track) for t in xdata[0])
    # B5 is constant on each elementary factor, including the collapsed walls.
    for a, b in xdata[0]:
        assert not any(a < cut < b for cut in (6-r, 10+r))
    for data in vertical:
        for a, b in data[0]:
            cuts = (-2+r, 2-r) if case.inside else (r, 5-r)
            assert not any(a < c < b for c in cuts)
    blocks = {}
    safe = 0
    for x in product(range(len(xdata[0])), repeat=case.n):
        sign = tuple(xdata[2][i] for i in x)
        val = actual(sign)
        if check:
            wanted = expected(tuple(phases[i] for i in x))
            assert val == wanted, (case, str(r), tuple(mid(xdata[0][i]) for i in x), val, wanted)
        if val is not None:
            blocks[x] = val
            safe += prod(m.bit_count() for m in val)
    marked = []
    for i in range(case.n):
        pin = case.pin(i)
        marked.append((tuple(contains(xdata[0], v) for v in pin[1:1+case.n]),
                       tuple(contains(data[0], t) for data, t in zip(vertical, pin[1+case.n:]))))
    labels, (n, links, corners) = incidence(blocks, marked)
    result = dict(r=str(r), shape=all_atoms, centre_cells=prod(all_atoms),
                  safe_cells=safe*sum(im != (-1,) for im in alpha[2]), horizontal_cells=len(xdata[0])**case.n,
                  truth_patterns=actual.cache_info().currsize, blocks=n, contacts=links,
                  higher_codimension_contacts=corners, labels=list(labels), components=len(set(labels)))
    if expand:
        full, (nf, cf, mf) = incidence(blocks, marked, full=True)
        assert nf == safe and full == labels
        result.update(expanded_blocks=nf, expanded_contacts=cf, expanded_corners=mf)
    if check:
        assert labels == graph_components(case, r, track), (case, r, track, labels, graph_components(case, r, track))
    return result


def roof_grid(case, r, words, track):
    """Additional eight-dimensional fixtures. Each horizontal interval
    is pooled only with adjacent cells having the identical physical image
    and oracle state. Its length is the number of elementary cells it covers.
    """
    assert case.flags and case.n == 6 and not case.inside
    alpha = scalar("A", r, track)
    if not alpha[0]:
        assert graph_components(case, r, track) == ()
        return {"r":str(r), "empty_anchor":True, "components":0, "labels":[], "queries":[None,None]}
    xx = scalar("X", r, track)
    vv = scalar("R", r, track)
    actual = raw_checker(case, words, xx, (vv,))
    expected = predicted(case, r, (vv,), track)
    for a,b in xx[0]:
        assert not any(a < z < b for z in (6-r,10+r))
    for a,b in vv[0]:
        assert not any(a < z < b for z in (r,5-r,9-r))
    state = [(xx[2][i], horizontal_states(a,r,track)) for i,a in enumerate(xx[0])]
    groups, address = [], []
    for i,tag in enumerate(state):
        if not i or tag != state[i-1]:
            groups.append([])
        groups[-1].append(i)
        address.append(len(groups)-1)
    assert sum(map(len,groups)) == len(state)
    allowed = {}
    near = {}
    for j, group in enumerate(groups):
        out, oracle = state[group[0]]
        if -1 in out:
            assert oracle is None and track == "strict"
            continue
        assert oracle is not None
        allowed[j] = (out, oracle)
        # A missing end of this interval is in its closure and is
        # included by exactly one neighbouring interval. The reverse
        # direction is not inserted here.
        near[j] = (j,) + ((j-1,) if group[0]%2 else ()) + ((j+1,) if group[-1]%2 else ())
    def face_products(x):
        axes = [near[i] for i in x[:case.n]]
        if len(x) == case.n + 1:
            k=x[-1]
            axes.append((k,k-1,k+1) if k%2 else (k,))
        return product(*axes)
    blocks = {}
    safe = covered = 0
    for x in product(allowed,repeat=case.n):
        vals = actual(tuple(allowed[i][0] for i in x))
        wanted = expected(tuple(allowed[i][1] for i in x))
        assert vals == wanted, (case,r,track,x,vals,wanted)
        mult = prod(len(groups[i]) for i in x)
        covered += mult
        if vals is not None:
            blocks[x] = vals
            safe += mult*vals[0].bit_count()
    assert covered == sum(-1 not in o for o,s in state)**case.n
    # A pin at y=6 can vanish at r=3. The reference section y=5
    # supplies a safe representative for every room, including open roofs.
    marked = []
    for i in range(case.n):
        pin = case.pin(i)
        x = tuple(address[contains(xx[0],u)] for u in pin[1:case.n+1])
        marked.append((x,(contains(vv[0],F(5)),)))
    labels, (n,links,corners) = incidence(blocks,marked,faces_of=face_products)
    assert labels == graph_components(case,r,track), (case,r,track,labels)
    expanded, (nf,cf,mf) = incidence(blocks,marked,full=True,faces_of=face_products)
    assert labels == expanded and nf == sum(v[0].bit_count() for v in blocks.values())
    original = []
    for i,(x,ports) in enumerate(marked):
        pos = contains(vv[0],F(6))
        member = bool((blocks[x][0] >> pos) & 1)
        assert member == (track != 'closed' or r < 3 or case.flags[i])
        if member:
            # Confirm it sits in the same connected vertical run as the point at 5.
            assert any((m>>pos)&1 and (m>>ports[0])&1 for m in runs(blocks[x][0]))
        original.append(labels[i] if member else None)
    shape = [len(alpha[0])] + [len(xx[0])]*case.n + [len(vv[0])]
    return dict(r=str(r),shape=shape,centre_cells=prod(shape),
                safe_cells=safe*sum(im != (-1,) for im in alpha[2]),
                horizontal_cells=len(xx[0])**case.n, folded_products=len(allowed)**case.n,
                truth_patterns=actual.cache_info().currsize,blocks=n,contacts=links,
                higher_codimension_contacts=corners,labels=list(labels),components=len(set(labels)),
                expanded_blocks=nf,expanded_contacts=cf,expanded_corners=mf,
                queries=[original[0],original[4]],all_query_heights=original)
