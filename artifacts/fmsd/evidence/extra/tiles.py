"""Five full EPT roots, PDAL control, two scale grids and a non-dyadic stress test."""
from record import here,finish
from hashlib import sha256
from math import floor
from struct import pack,unpack,unpack_from,iter_unpack
import json,sys,gzip
raw=here/'usgs'
def digest(b):return sha256(b).hexdigest()
def fetch_points(f):
    # Use each LAZ header, NOT the general offset from ept.json.
    tile=f.stem
    b=f.read_bytes()
    meta=f.with_suffix('.json').read_bytes()
    assert json.loads(meta)['srs']['horizontal']=='3857'
    h=unpack_from('<6d',b,131)
    D=round(1/h[0])
    assert D in (100,1000) and h[:3]==(1/D,)*3
    offset=tuple(round(v) for v in h[3:])
    assert offset==h[3:]
    decoded=f.with_suffix('.xyz.gz')
    if '--decode' in sys.argv:
        import laspy
        cloud=laspy.read(f)
        assert tuple(cloud.header.offsets)==offset and tuple(cloud.header.scales)==h[:3]
        ticks=b''.join(pack('<iii',*q) for q in zip(cloud.X,cloud.Y,cloud.Z))
        if '--write' in sys.argv:
            decoded.write_bytes(gzip.compress(ticks,compresslevel=9,mtime=0))
        assert gzip.decompress(decoded.read_bytes())==ticks
    ticks=gzip.decompress(decoded.read_bytes())
    points=[tuple(i+D*j for i,j in zip(q,offset)) for q in iter_unpack('<iii',ticks)]
    assert len(points)==(unpack_from('<I',b,107)[0] or unpack_from('<Q',b,247)[0])>0
    prefix='https://s3-us-west-2.amazonaws.com/usgs-lidar-public/'+tile+'/'
    return points,dict(id=tile,laz_sha256=digest(b),meta_sha256=digest(meta),xyz_sha256=digest(ticks),
                       D=D,offset=offset,n=len(points),laz=prefix+'ept-data/0-0-0-0.laz',meta=prefix+'ept.json')
def pdal():
    b=(here.parent/'data/cloud.las').read_bytes()
    h=unpack_from('<6d',b,131)
    assert h==(.01,)*3+(0,)*3
    start=unpack_from('<I',b,96)[0]
    step,n=unpack_from('<HI',b,105)
    points=[unpack_from('<iii',b,start+j*step) for j in range(n)]
    return points,dict(id='PDAL',laz_sha256=digest(b),D=100,offset=(0,0,0),n=n)
def F(x):return unpack('<f',pack('<f',x))[0]
def test(points,d):
    D=d['D']
    measurements=[]
    for k in (16,8,4,2,1,10):
        counts=[0]*3
        axes=[[0]*3 for _ in counts]
        masks=[bytearray() for _ in counts]
        for point in points:
            flags=[0]*3
            for j,a in enumerate(point):
                B=64*(a//(64*D))
                ref=k*a//D
                g=F(a/D)
                modes=(floor(k*g),B*k+floor(k*F(g-B)),B*k+floor(k*F((a-D*B)/D)))
                for i,q in enumerate(modes):
                    if q!=ref:
                        flags[i]|=1<<j
                        axes[i][j]+=1
            for i,flag in enumerate(flags):
                counts[i]+=bool(flag)
                masks[i].append(flag)
        measurements.append(dict(k=k,global_late_early=counts,axes=axes,mask_hashes=list(map(digest,masks))))
    print(d['id'],len(points),[a['global_late_early'] for a in measurements],flush=True)
    d['results']=measurements
    return d
def residue(D,k):
    bad=[j for j in range(64*D) if floor(k*F(j/D))!=j*k//D]
    return dict(D=D,k=k,size=64*D,fail=len(bad),first=bad[:3])
def stl():
    # One right triangle at each grid position, with legs of one centimetre.
    O=(40000000,80000000,0)
    result=[]
    for early in (False,True):
        content=bytearray(80)+pack('<I',10000)
        for i in range(100):
            for j in range(100):
                coords=[(v+(0 if early else o))/100 for p in [(i,j,0),(i+1,j,0),(i,j+1,0)] for v,o in zip(p,O)]
                content.extend(pack('<12fH',0,0,1,*coords,0))
        assert len(content)==500084
        lost=0
        nodes=set()
        for row in iter_unpack('<12fH',content[84:]):
            u,v,w=[tuple(t-(0 if early else o/100) for t,o in zip(row[s:s+3],O)) for s in (3,6,9)]
            nodes.update((u,v,w))
            assert u[2]==v[2]==w[2]==0
            lost+=(v[0]-u[0])*(w[1]-u[1])==(w[0]-u[0])*(v[1]-u[1])
        result.append(dict(early=early,zero_area=lost,distinct=len(nodes),sha256=digest(content)))
    print('STL',result)
    return result
if __name__=='__main__':
    all_data=[test(*pdal())]+[test(*fetch_points(f)) for f in sorted(raw.glob('*.laz'))]
    assert len(all_data)==6
    assert [m['global_late_early'][0] for m in all_data[0]['results'][:5]]==[812,492,260,142,70]
    R=[residue(d,k) for d in (100,1000) for k in (16,8,4,2,1,10)]
    print('Residue failure counts',[s['fail'] for s in R])
    finish('tiles',dict(tiles=all_data,stl=stl(),residues=R))
