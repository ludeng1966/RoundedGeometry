"""Check reflections on sign boxes and incidence in the 6D examples.

Use the raw cuts of the ordered-field construction, not a binary32
program. For the two geometric examples no merging of cells is used.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys

from codec import lean, write
from grid import bits, contains, incidence
from profile_cases import A, P, BOX, layout, raw, read_matrix, coordinates


def slots(out):
    previous = {}
    for line in (out/"fixed.tsv").read_text(encoding="utf8").splitlines():
        if line.split("\t")[3]=="true":
            name,n,matrix,_,_,_,_,codes = line.split("\t")
            previous[name] = (read_matrix(matrix),list(map(int,codes.split(","))))
    stream = lean("tests/Addresses.lean")
    write(out/"addresses.tsv",stream+"\n")
    tables = defaultdict(list)
    moves = defaultdict(list)
    results = []
    for line in stream.splitlines():
        name,k,limit,t,index,mask,row = line.split("\t")
        k,limit,t,index,mask = map(int,(k,limit,t,index,mask))
        _,codes = previous[name]
        assert limit==len(codes) and k==(limit-1).bit_length()
        assert t==len(tables[name]) and index==(t if t<limit else 0)
        assert mask==codes[index]
        actual = list(map(int,row.split(",")))
        assert actual==[v^t for v in range(2**k)]
        tables[name].append(mask)
        moves[name].append(actual)
    assert set(tables)=={"sym-0-0","sym-1-0","sym-2-0","roof","nested","ties"}
    for name,table in sorted(tables.items()):
        count = len(previous[name][1])
        assert len(table)==2**(count-1).bit_length()
        results.append({"name":name,"tables":count,"addresses":len(table),
                        "repeated":len(table)-count,"reflections":len(table)**2})
    return previous,tables,moves,results


def centre_masks(H,mask,r):
    xs,X,fx,ys,Y,fy = layout(H,r)
    planes = {(i,j):bits(z for z,y in enumerate(ys) if raw(H,mask,x,t,y))
              for i,x in enumerate(xs) for j,t in enumerate(xs)}
    good = {}
    for i,j in product(range(len(X)),repeat=2):
        # A raw counterexample at one x,z rules out that raw y cell.
        forbidden = 0
        for p,q in product(fx[i],fx[j]):
            forbidden |= ~planes[p,q]
        values = bits(k for k,m in enumerate(fy) if not (m & forbidden))
        if values:
            good[i,j] = (values,)
    return good


def check_geometry(name,r,previous,tables,moves):
    H,codes = previous[name]
    slots = tables[name]
    assert len(slots)==8
    _,X,_,_,Y,_ = layout(H,r)
    U,T,reached = coordinates((-BOX,-3*A,-A,0,A,3*A,BOX),r)
    # Determine sign membership by quantifying over the attainable raw cells.
    signs = {}
    for i,targets in enumerate(reached):
        if all(A<=U[t]<=3*A for t in targets):
            signs[i] = 0
        elif all(-3*A<=U[t]<=-A for t in targets):
            signs[i] = 1
    addr = {z:sum(signs[v]<<j for j,v in enumerate(z)) for z in product(signs,repeat=3)}
    assert set(addr.values())==set(range(8))
    planes = {mask:centre_masks(H,mask,r) for mask in codes}
    anchors = [(contains(X,t),contains(X,-t)) for t in (P,-P)]
    base_y, pin_y = contains(Y,0),contains(Y,P)
    summaries = []
    grids = []
    for t in range(len(codes)):
        blocks = {}
        for z,current in addr.items():
            mask = slots[moves[name][t][current]]
            for pair,value in planes[mask].items():
                blocks[z+pair] = value
        grids.append(blocks)
        marks = []
        for v in range(8):
            point = tuple(contains(T,-P if v>>j&1 else P) for j in range(3))
            assert addr[point]==v
            for q in anchors:
                marks.append((point+q,(base_y,)))
        positive = (contains(T,P),)*3
        alive = [i for i,q in enumerate(anchors) if blocks[positive+q][0]>>pin_y&1]
        marks += [(positive+anchors[i],(pin_y,)) for i in alive]
        labels,(safe,contacts,corners) = incidence(blocks,marks,full=True)
        pins = dict(zip(alive,labels[16:]))
        for i,j in product(range(2),repeat=2):
            index = 2*i+j
            realized = i in pins and j in pins and pins[i]==pins[j]
            expected = r < H[index] or (r==H[index] and bool(codes[t]>>index&1))
            assert realized==expected, (name,t,i,j)
        counts = [1 + int(labels[2*v]!=labels[2*v+1]) for v in range(8)]
        total = len(set(labels))
        assert total==sum(counts)==12 and set(counts)=={1,2}
        summaries.append(dict(rank=t,positive_components=counts[0],components=total,
             pins=[pins.get(i) for i in range(2)],safe_cells=safe,contacts=contacts,corners=corners))
    assert {row["positive_components"] for row in summaries}=={1,2}
    # Match every included centre cell, by the SAME reflection in all six axes.
    # Equality of masks at reflected keys gives the reverse containment too.
    assert len(set(len(g) for g in grids))==1
    for t,u in product(range(len(grids)),repeat=2):
        f = moves[name][t][u]
        for key,values in grids[t].items():
            moved = tuple(len(T)-1-v if f>>i&1 else v for i,v in enumerate(key[:3]))+key[3:]
            assert grids[u].get(moved)==values
    return dict(name=name,r=str(r),shape=[len(T)]*3+[len(X)]*2+[len(Y)],
                cells_per_grid=len(T)**3*len(X)**2*len(Y),dimension=6,
                checked_isometries=len(codes)**2,instances=summaries)


def run(out):
    assert __debug__, "Run without -O"
    previous,tables,moves,examples = slots(out)
    checks = [check_geometry(name,r,previous,tables,moves)
              for name,r in [("sym-2-0",F(0)),("roof",F(5,2))]]
    items = [row for check in checks for row in check["instances"]]
    totals = dict(addresses=sum(v["addresses"] for v in examples),
                  tables=sum(v["tables"] for v in examples),
                  address_actions=sum(v["reflections"] for v in examples),
                  grid_actions=sum(v["checked_isometries"] for v in checks),
                  centre_cells=sum(v["cells_per_grid"]*len(v["instances"]) for v in checks),
                  safe_cells=sum(v["safe_cells"] for v in items),
                  contacts=sum(v["contacts"] for v in items),corners=sum(v["corners"] for v in items),
                  grids=len(items))
    write(out/"orthants.json",json.dumps(dict(status="PASS",address_tests=examples,
          geometry=checks,totals=totals),sort_keys=True,indent=2)+"\n")
    print("PASS signed coordinates",totals)


if __name__=="__main__":
    run(Path(sys.argv[1]).resolve())
