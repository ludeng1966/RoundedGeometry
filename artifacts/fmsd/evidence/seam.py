"""Check the handoff example in units of 2^-27, including both encodings."""
from fractions import Fraction as Q
from exact import ROOT, read, rank, value, wall
from partitions import build

base=ROOT/'data'
eta=Q(1,2**27)
stmt=base/'seam_handoff_2d.stmt'
B,W,P=read(stmt)
assert (B,W,P)==read(base/'seam_handoff_2d.rstmt')
B2,W2,P2=read(base/'seam_return.rstmt')
assert (B2,W2,P2)==(B,W,P[::-1])
assert B==[(1-4*eta,1+4*eta),(-1,-1+18*eta)]
assert W==[[(0,8*eta)],[(16*eta,16*eta)]]
assert P==[[1,-1+8*eta],[1,-1+15*eta]]
assert rank(B[0][0])==rank(B[0][1])==rank(Q(1))
k=rank(-Q(1))
assert k%2==0
assert [value(k+i) for i in range(3)]==[-1+t*eta for t in (0,8,16)]
assert [wall(k+i) for i in range(2)]==[-1+t*eta for t in (4,12)]
assert [rank(-1+t*eta)-k for t in (0,4,5,11,12,18)]==[0,0,1,1,2,2]
for t in (0,8,16):
    assert value(rank(t*eta))==t*eta

# Use the general exact cell enumerator on both sides of the endpoint 3.
for t in (0,Q(1,2),1,2,Q(5,2),3,Q(7,2)):
    raw=int(t<=3)
    inner=int(t<3)
    joint=build(stmt,t*eta,(1,raw,1,inner))
    # The upper strip [12+t,18-t] collapses to a line at t=3.
    # The original set keeps it at equality. Its interior is then empty.
    split=build(stmt,t*eta,(1+raw,0,1+inner,0) if t else (1,1,1,1),True)
    if t==2:
        assert joint[2:5]==[91,27,7] and split[2:5]==[91,21,4]
assert P[1][1]+3*eta==B[1][1]
print('PASS seam, forward and reversed pins, midpoint owners, 14 enumerations')
