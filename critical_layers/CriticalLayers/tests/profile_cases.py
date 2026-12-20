"""Independent exact oracles for profile feasibility and fixed-height codes.

The first oracle scans every symmetric choice of endpoints and tests
transitivity at both singleton radii and open intervals. It never computes
nodes, local factors, or a Bell number. The second starts with the raw
3-dimensional set. It does not use the path or erosion formula from Lean.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
import json
import sys

from codec import lean, read, write
from grid import bits, contains, incidence
from physical import elementary, mid, meets


def read_matrix(s):
    return tuple(F(t) for t in s.split(",") if t)


@cache
def symmetric_bits(n):
    values = [0]
    for i in range(n):
        for j in range(i+1):
            atom = (1 << (i*n+j)) | (1 << (j*n+i))
            values += [t | atom for t in values]
    return values


def feasible(n, H):
    """Test all endpoint choices, including the empty spectrum at 0."""
    ids = range(n)
    if any(h < 0 for h in H) or any(H[i*n+j] != H[j*n+i] for i in ids for j in ids):
        return set(), 0
    tests = []
    for atom in elementary({F(0), *H}):
        r = mid(atom)
        tests.append((bits(i for i,h in enumerate(H) if r < h),
                      bits(i for i,h in enumerate(H) if r == h)))
    triples = [(1 << (i*n+j), 1 << (j*n+k), 1 << (i*n+k)) for i,j,k in product(ids,repeat=3)]
    def transitive(m):
        for a,b,c in triples:
            if m & a and m & b and not m & c:
                return False
        return True
    candidates = symmetric_bits(n)
    valid = {m for m in candidates if all(transitive(t | (m & u)) for t,u in tests)}
    return valid, len(candidates)


# Geometry check for n = 2. At most two indices can be nonnegative.
A = 4
P = 2*A
BOX = 4*A
RADII = tuple(F(j,2) for j in range(6))


def raw(H, mask, x, z, y):
    def below(t, k):
        return y < t or (y == t and (mask >> k) & 1)
    assert all(-BOX <= u <= BOX for u in (x,z,y))
    if x <= A and z <= A:
        return False
    if x >= 0 and not below(P+H[0], 0):
        return False
    if z >= 0 and not below(P+H[3], 3):
        return False
    if x >= 0 and z >= 0:
        return -H[1] <= y and below(H[1], 1)
    return True


@cache
def coordinates(cuts, r):
    src = elementary(cuts)
    lo, hi = -BOX+r, BOX-r
    dst = elementary({lo, hi} | {v for t in cuts for v in (t-r,t+r) if lo <= v <= hi})
    reach = []
    for atom in dst:
        c = mid(atom)
        available = tuple(i for i,t in enumerate(src) if meets(t,c-r,c+r))
        assert available
        reach.append(available)
    return tuple(map(mid,src)), dst, tuple(reach)


@cache
def layout(H,r):
    xs,X,fx = coordinates((-BOX,0,A,BOX),r)
    ys,Y,fy = coordinates((-BOX,-H[1],H[1],P+H[0],P+H[3],BOX),r)
    # Represent the attainable raw y-cells by bits, independently of B.
    groups = {m:bits(m) for m in fy}
    return xs,X,fx,ys,Y,[groups[m] for m in fy]


def geometry(H,mask,r):
    xs,X,fx,ys,Y,ry = layout(H,r)
    allowed = {(i,j):bits(k for k,y in enumerate(ys) if raw(H,mask,x,z,y))
               for i,x in enumerate(xs) for j,z in enumerate(xs)}
    blocks = {}
    for i,j in product(range(len(X)),repeat=2):
        common = (1 << len(ys))-1
        for a,b in product(fx[i],fx[j]):
            common &= allowed[a,b]
        good = bits(k for k,m in enumerate(ry) if (m & common)==m)
        if good:
            blocks[i,j] = (good,)
    # The two permanent markers at y=0 permit components without a live pin.
    anchors = [(contains(X,t),contains(X,-t)) for t in (P,-P)]
    markers = [(q,(contains(Y,0),)) for q in anchors]
    p = contains(Y,P)
    active = []
    for i,q in enumerate(anchors):
        if blocks.get(q,(0,))[0] >> p & 1:
            active.append(i)
            markers.append((q,(p,)))
    folded, _ = incidence(blocks,markers)
    labels, (cells,contacts,corners) = incidence(blocks,markers,full=True)
    assert labels==folded
    names = dict(zip(active,labels[2:]))
    for i,j in product(range(2),repeat=2):
        v = 2*i+j
        actual = i in names and j in names and names[i]==names[j]
        expected = r < H[v] or (r == H[v] and bool(mask >> v & 1))
        assert actual==expected, (H,mask,r,i,j,actual,expected)
    return Counter(geometric_runs=1,centre_cells=len(X)**2*len(Y),safe_cells=cells,
                   face_contacts=contacts,corners=corners,geometric_queries=4)


def roof(out, ranks):
    """Compare eight ranks with actual gates and closure incidences."""
    rows = {}
    for line in (out/"grid.jsonl").read_text(encoding="utf8").splitlines():
        item = json.loads(line)
        if item["name"].startswith("roof-"):
            rows[item["name"],item["track"],item["r"]] = item
    data = []
    for k in range(8):
        name = f"roof-{k}"
        def at(r,m="closed"):
            return rows[name,m,r]
        def counts(r):
            return [at(r,m)["components"] for m in ("strict","closed","limit")]
        assert counts("5/2")==[6,2,1] and counts("3")==[0,6,6]
        q = at("5/2")["queries"]
        assert len(q)==2 and None not in q
        joined = q[0]==q[1]
        n0,n1 = at("3")["queries"]
        fp = (n0 is not None) + 2*(n1 is not None)
        assert k == 4*joined + fp
        m = int(n0 is not None) + 8*int(n1 is not None) + 6*joined
        data.append(dict(name=name,joined=joined,active_0=n0 is not None,active_1=n1 is not None,
                         mask=m,universal=4*int(not joined)+fp,local=ranks.index(m)))
    for key in ("universal","local"):
        assert sorted(row[key] for row in data)==list(range(8))
    return data


def run(out):
    assert __debug__, "Run without -O"
    trace = lean("tests/Fixed.lean")
    write(out/"fixed.tsv",trace+"\n")
    stats = Counter()
    geo = Counter()
    samples = {}
    seen = set()
    for line in trace.splitlines():
        name,n,flat,ok,*extra = line.split("\t")
        n,H = int(n),read_matrix(flat)
        assert name not in seen and n*n==len(H)
        seen.add(name)
        if name.startswith("sym-"):
            _,m,u = name.split("-")
            assert n==int(m)
            digits = list(product(range(3),repeat=n*(n+1)//2))[int(u)][::-1]
            values = {(i,j):v for (i,j),v in zip(((i,j) for i in range(n) for j in range(i+1)),digits)}
            assert H==tuple(values[max(i,j),min(i,j)] for i in range(n) for j in range(n))
        if name in ("demo","roof","nested"):
            file = ("examples/heights.csv" if name=="demo" else f"examples/{name}-heights.csv")
            assert read_matrix(read(file).replace("\n",","))==H
        answers, count = feasible(n,H)
        assert ok == str(bool(answers)).lower(), (name,H,ok)
        stats.update(matrices=1,candidates=count)
        if not answers:
            assert not extra
            stats.update(invalid=1)
            continue
        s,so,t,to = extra
        off,full = [list(map(int,x.split(","))) for x in (so,to)]
        diag = bits(i*n+i for i in range(n))
        projected = {m | diag for m in answers}
        assert set(full)==answers and len(full)==int(t)==len(answers), name
        assert set(off)==projected and len(off)==int(s)==len(projected), name
        stats.update(valid=1,full=len(full),off=len(off))
        if name.startswith("sym-") and n==2:
            geo.update(heights=1,spaces=len(answers))
            for mask in sorted(answers):
                for r in RADII:
                    geo.update(geometry(H,mask,r))
        if not name.startswith("sym-"):
            samples[name] = dict(n=n,off=len(off),full=len(full),
                  off_bits=(len(off)-1).bit_length(),full_bits=(len(full)-1).bit_length())
        if name=="roof":
            table = roof(out,full)
        if name in ("demo","nested"):
            f = "examples/reports.csv" if name=="demo" else "examples/nested.csv"
            endpoint = bits(i for i,entry in enumerate(read(f).replace("\n",",").split(",")) if entry.endswith("+"))
            expected = (13,131) if name=="demo" else (1,2)
            assert (off.index(endpoint|diag),full.index(endpoint))==expected
    assert seen=={f"sym-{n}-{u}" for n in range(4) for u in range(3**(n*(n+1)//2))} | {
        "demo","roof","nested","ties","separate","asymmetric","negative","above-self","inconsistent"}
    report = dict(status="PASS", counts=stats, geometry=geo, radii=list(map(str,RADII)),
                  samples=samples, roof=table)
    write(out/"adaptive.json",json.dumps(report,sort_keys=True,indent=2)+"\n")
    print("PASS fixed profiles",dict(stats),dict(geo))


if __name__=="__main__":
    run(Path(sys.argv[1]).resolve())
