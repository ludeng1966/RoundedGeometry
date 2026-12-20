"""Run the original Lean CLI, one complete input per process. No expected exit codes are trained."""
from record import here,finish
from tempfile import TemporaryDirectory
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
from collections import Counter
from itertools import combinations
from hashlib import sha256
import os
base=here.parent
exe=base.parents[2]/'.lake/build/bin'/('rn32_margin_checker'+('.exe' if os.name=='nt' else ''))
assert exe.exists(),'Build the bundled Lean project first'
def source(n):return (base/'data'/n).read_text().strip()
tasks=[]
def schedule(group,name,r,s,operation):
    tasks.append((group,name,r,s,operation))
for key,ext,q,r in [('pair_open','.stmt','.quotient','2'),('pair_max','.stmt','.quotient','2'),
                     ('seam_handoff_2d','.rstmt','.qcert','1/67108864')]:
    stmt=key+ext
    original=source(key+q)
    schedule('control',stmt,r,original,key+q)
    parts=original.split(';')
    def modified(i,sub):
        p=parts.copy()
        p[i]=sub
        return ';'.join(p)
    claim=list(map(int,parts[1].split(',')))
    for j,v in enumerate(claim):
        c=claim.copy()
        c[j]=1-v if j%2 else v+1
        schedule('claim',stmt,r,modified(1,','.join(map(str,c))),f'field{j}')
    for i in (3,4):
        rows=[x.rsplit(':',2) for x in parts[i].splitlines()]
        def encode(rs):return modified(i,'\n'.join(':'.join(z) for z in rs))
        for a,b in combinations(range(1,claim[2*(i-3)]+1),2):
            perm={str(a):str(b),str(b):str(a)}
            schedule('rename',stmt,r,encode([[pre,perm.get(lab,lab),dep] for pre,lab,dep in rows]),f'rail{i}:{a}<->{b}')
        for j,(pre,lab,dep) in enumerate(rows):
            if lab=='0':continue
            rs=rows.copy()
            rs[j]=[pre,lab,'1' if dep=='0' else '0']
            schedule('depth',stmt,r,encode(rs),f'rail{i}:row{j}:{dep}->{rs[j][2]}')
            rs[j]=[pre,'0',dep]
            schedule('drop',stmt,r,encode(rs),f'rail{i}:row{j}:{lab}->0')
for key,other in [('pair_open','pair_max'),('pair_max','pair_open')]:
    r,s=source(key+'.queries').split(' ',1)
    schedule('control',key+'.stmt',r,s,key+'.queries')
    schedule('endpoint',other+'.stmt',r,s,'exchange '+key)
    for rr in ('3/2','5/2'):
        schedule('endpoint',key+'.stmt',rr,s,'move '+key)
v=source('hcut.cert')
stmt='oblique_detour_5d.stmt'
schedule('control',stmt,'29',v,'hcut.cert')
prefix,tree=v.rsplit('@',1)
tree=tree.split('|')
for j,op in enumerate(tree):
    nodes=tree.copy()
    if op in ('above','below'):
        nodes[j]='above' if op=='below' else 'below'
        group='side'
    elif op.startswith('bad:'):
        a,b,*_=op[4:].split(',')
        nodes[j]='bad:'+','.join([a]+[b]*4)
        if nodes[j]==op:
            nodes[j]='bad:'+','.join(['-1317011464']+['1317011464']*4)
        assert nodes[j]!=op
        group='rank'
    else:continue
    schedule(group,stmt,'29',prefix+'@'+'|'.join(nodes),f'node{j}:'+op+'->'+nodes[j])
def check(item):
    j,(g,n,r,s,operation)=item
    f=Path(work)/f'{j}.cert'
    f.write_text(s,encoding='ascii',newline='\n')
    m=run([str(exe),str(base/'data'/n),r,'@'+str(f)],capture_output=True,text=True)
    msg=m.stdout.strip()
    assert (m.returncode in (0,1) and msg.startswith(('ACCEPT','REJECT')) and
            (m.returncode==0)==msg.startswith('ACCEPT')), (m.returncode,msg,m.stderr)
    return dict(group=g,statement=n,radius=r,edit=operation,sha256=sha256(f.read_bytes()).hexdigest(),exit=m.returncode,result=msg)
print('cases',len(tasks),Counter(t[0] for t in tasks),flush=True)
with TemporaryDirectory() as work,ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','3'))) as pool:
    result=list(pool.map(check,enumerate(tasks)))
print(Counter((t['group'],t['exit']) for t in result))
print(Counter(t['result'][:38] for t in result))
finish('inject',result)
