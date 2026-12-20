"""Independent, exact rank-image checks for the FMSD local experiment."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import csv
import json
from pathlib import Path
import random
import struct
import subprocess
from time import perf_counter_ns

TOP = 0x7f7fffff
D = 1 << 23
ROOT = Path(__file__).resolve().parent
def fp(token: str) -> F:
    return F(struct.unpack(">d" if len(token) == 16 else ">f", bytes.fromhex(token))[0])


def rank(x: F) -> int:
    """No Python binary64 intermediate in either RNE operation."""
    if x < 0:
        return -rank(-x)
    if not x:
        return 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    e = max(-126, e - int(x < F(2)**e))
    return min(TOP + 1, (e+126)*D + round(x / F(2)**(e-23)))


@lru_cache(None)
def val(r: int) -> F:
    assert abs(r) <= TOP
    if r < 0:
        return -val(-r)
    e, m = divmod(r, D)
    return F(m + (D if e else 0)) * F(2)**(max(1, e)-150)


@lru_cache(None)
def add(a: int, b: int) -> int:
    return rank(val(a)+val(b))


def read_scene(file):
    t = file.read_text().split()
    d, m, n = map(int, t[1:4])
    assert t[0] == 'U' '11E' and n == 2 and len(t) == 4+4*d+2*m*(d-1)
    data = list(map(fp, t[4:]))
    clip = list(zip(data[:2*d:2], data[1:2*d:2]))
    a = iter(map(rank, data[2*d:-2*d]))
    words = [[(next(a), next(a)) for _ in range(d-1)] for _ in range(m)]
    return clip, words, data[-2*d:-d], data[-d:]


def independent(file, pin, eps, result):
    """Intersect surviving word masks, per fixed anchor rank; no BnB pruning."""
    clip, words, p, q = read_scene(file)
    assert (result['dim'], result['words']) == (len(p),len(words))
    if pin.startswith('hex:'):
        c = [fp(h) for h in pin[4:].split(',')]
        assert len(c) == len(p)
    else:
        c = {'p':p, 'q':q, 'mid':[(x+y)/2 for x,y in zip(p,q)]}[pin]
    box = []
    for axis, (x,(a,b)) in enumerate(zip(c,clip)):
        if x-eps < a or x+eps > b:
            assert (result['status'], result['outside'], result['sign']) == (
                'OUTSIDE', axis, -1 if x-eps < a else 1)
            assert result['nodes'] == 0 and not result['witness'] and not result['box']
            return
        box.append([rank(x-eps), rank(x+eps)])
    assert result['box'] == box, (file, pin, eps, result['box'], box)
    def mask(j, u, x):
        y = add(u, x)
        return sum(1 << k for k, w in enumerate(words) if w[j][0] <= y <= w[j][1])
    full = (1 << len(words))-1
    bad = False
    for u in range(box[0][0], box[0][1]+1):
        possible = {full}
        for j,(l,h) in enumerate(box[1:]):
            masks = {mask(j,u,x) for x in range(l,h+1)}
            possible = {a & b for a in possible for b in masks}
            if 0 in possible:
                bad = True
                break
        if bad:
            break
    assert result['status'] == ('BAD' if bad else 'SAFE'), (file, pin, eps, result)
    if bad:
        point = result['witness']
        assert len(point) == len(box) and all(l<=v<=h for v,(l,h) in zip(point,box))
        assert [rank(fp(h)) for h in result['witness_hex']] == point
        active = full
        for j,x in enumerate(point[1:]):
            active &= mask(j,point[0],x)
        assert active == 0
    else:
        assert not result['witness']
        assert result['nodes'] == 2*result['splits']+1
        assert result['pruned'] == result['splits']+1


def make_stmt(path, p, q, pad, words):
    def enc(x, code='d'):
        return struct.pack('>'+code,float(x)).hex()
    axis = [enc(v) for l,h in zip(p,q) for v in (min(l,h)-pad,max(l,h)+pad)]
    terms = [enc(v,'f') for w in words for g in w for v in g]
    path.write_text(' '.join(['U' '11E',str(len(p)),str(len(words)),'2',*axis,*terms,
                              *map(enc,p+q)])+'\n',encoding='ascii',newline='\n')


def invoke(path,pin,e,query='-',batch=0,exe=None):
    t=perf_counter_ns()
    p=subprocess.run([exe,path,pin,str(e),query,str(batch)],cwd=ROOT,capture_output=True,timeout=60)
    elapsed=perf_counter_ns()-t
    assert p.returncode==0 and not p.stderr,(path,pin,e,p.stderr)
    v=json.loads(p.stdout)
    independent(path,pin,F(e),v)
    return v,elapsed


def stress(exe,work):
    # Boundary cases: signed zero, subnormal carries, cancellation, overflow of
    # the final add, exact float ties +/- a single binary64 step, large denominators.
    path = work/'check.stmt'
    rng = random.Random(0xF14)
    cases=0
    for a,b in [(F(0),F(0)),(-F(2)**-150,F(2)**-150),(F(2)**-149,F(2)**-149),
                (val(TOP),val(TOP)),(-val(TOP),-val(TOP)),(val(TOP),-val(TOP)),
                (F(1),F(2)**-24),(val(0x3f800001),F(2)**-24),
                (val(TOP),F(2)**103),(F(2)**-126-F(2)**-150,-F(2)**-126)]:
        for edge in (0,1):
            y=rank(val(rank(a))+val(rank(b)))
            target=max(-TOP,min(TOP,y-edge))
            make_stmt(path,[a,b],[a,b],0,[[(val(target),val(target))]])
            invoke(path,'p','0',exe=exe)
            cases+=1
    for sign in (-1,1):
        for d in (0,F(1,2**52),-F(1,2**52)):
            p=[sign*(1+F(1,2**24)+d),-sign*(1+F(1,2**24)-d)]
            make_stmt(path,p,p,F(1,2**20),[[(0,0)]])
            for e in [F(0),F(1,2**24),F(12345,(1<<64)-1)]:
                invoke(path,'mid',e,exe=exe)
                cases+=1
    for _ in range(90):
        n=rng.randrange(2,6)
        a=rng.randrange(1<<23,1<<24)
        p=[-a]+[a+rng.randrange(-10,15)*.25 for _ in range(n-1)]
        q=[x+rng.randrange(-3,4)*.25 for x in p]
        words=[]
        for _ in range(rng.randint(1,9)):
            words.append([tuple(sorted(rng.choices(range(-5,6),k=2))) for _ in range(n-1)])
        make_stmt(path,p,q,2,words)
        invoke(path,rng.choice(['p','q','mid']),rng.choice(['1/4','1/2','3/4','1','3/2','7/3']),exe=exe)
        cases+=1
    return cases


