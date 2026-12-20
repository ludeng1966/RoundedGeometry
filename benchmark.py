"""Time unchanged regression drivers and individual native invocations.

No timing assertion is made. Input and output digests are checked separately.
The wrapper forwards arguments and streams to the original subprocess.run.
"""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import runpy
import statistics
import subprocess
import sys
import time

TESTS = {
    'reference': 'reference.py',
    'specialized': 'reference.py',
    'certificates': 'replay.py',
    'words': 'compare_words.py',
    'rounding': 'rounding.py',
}
def digest(data):
    if data is None:
        return None
    if isinstance(data, str):
        data = data.replace('\r\n','\n').encode('utf-8')
    return hashlib.sha256(data).hexdigest()

def arg(a):
    a = str(a)
    p = Path(a[1:] if a.startswith('@') else a)
    try:
        if p.is_file():
            return [('@' if a.startswith('@') else '')+p.name, digest(p.read_bytes())]
    except (ValueError, OSError):
        pass
    return [a if len(a)<60 else 'inline',digest(a)]

def trial(root, tag):
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    os.environ['ENDPOINT_EXE'] = 'rn32_reference' if tag == 'specialized' else 'rounded_reference'
    calls = []
    original = subprocess.run
    def timed(argv, *args, **kwargs):
        inputs = [arg(a) for a in argv[1:]]
        t = time.perf_counter_ns()
        res = original(argv,*args,**kwargs)
        elapsed = (time.perf_counter_ns()-t)/1e9
        calls.append(dict(exe=Path(argv[0]).stem,inputs=inputs,
                          seconds=elapsed,exit=res.returncode,
                          stdout=digest(res.stdout),stderr=digest(res.stderr)))
        if os.environ.get('RG_DETAIL'):
            print(tag,','.join(x[0] for x in inputs),round(elapsed,4),file=sys.stderr,flush=True)
        return res
    buf = io.StringIO()
    before = sys.path[:]
    sys.path.insert(0,str(root/'tests'))
    subprocess.run = timed
    try:
        t = time.perf_counter_ns()
        with contextlib.redirect_stdout(buf):
            runpy.run_path(str(root/'tests'/TESTS[tag]),run_name='__main__')
        wall = (time.perf_counter_ns()-t)/1e9
    finally:
        sys.path[:] = before
        subprocess.run = original
    if not calls or 'PASS' not in buf.getvalue():
        raise RuntimeError('Incomplete test '+tag)
    return dict(suite=tag,seconds=sum(c['seconds'] for c in calls),driver_seconds=wall,
                transcript=buf.getvalue().strip(),calls=calls)

def fingerprint(row):
    return (row["suite"], row["transcript"],
            [{k:v for k,v in c.items() if k!='seconds'} for c in row['calls']])

def revision(ms):
    # Includes the roots, the dependency closure and the six IO adapters.
    h=hashlib.sha256()
    for name,p in sorted(ms.items()):
        if name not in {"Audit","lakefile"}:
            h.update((name+"\0"+hashlib.sha256(p.read_bytes()).hexdigest()+"\n").encode("utf8"))
    return h.hexdigest()

def describe(root):
    cases = {p.relative_to(root).as_posix(): digest(p.read_bytes())
             for p in sorted((root/'tests').rglob('*')) if p.is_file() and '__pycache__' not in p.parts}
    binary = {}
    for name in ['guard_words','rounded_reference','rn32_reference','rn32_margin_checker']:
        p = root/'.lake/build/bin'/(name+('.exe' if sys.platform=='win32' else ''))
        binary[name] = digest(p.read_bytes()) if p.exists() else None
    def mod_name(p):
        parts = p.relative_to(root).with_suffix('').parts
        if len(parts) > 1 and parts[0] in {'RoundedGuards', 'cli'}:
            parts = parts[1:]
        return '.'.join(parts)
    version = revision({mod_name(p):p for p in root.rglob('*.lean')
                        if not {'.git','.lake','rerun','__pycache__'}.intersection(p.relative_to(root).parts) and p.name!='Probe.lean'})
    return dict(test_sha256=cases,binary_sha256=binary,revision=version)

def bench(pairs, suites, count, dest):
    rows = []
    refs = {}
    meta = dict(python=platform.python_version(),platform=platform.platform(),
                repetitions=count,rows=rows)
    meta['sources']={v:describe(d) for v,d in pairs}
    if len(pairs)==2 and meta['sources']['before']['test_sha256']!=meta['sources']['after']['test_sha256']:
        raise ValueError('Test files differ')
    dest.parent.mkdir(parents=True,exist_ok=True)
    for rep in range(count):
        for tag in suites:
            for name,root in (pairs if rep%2==0 else pairs[::-1]):
                r = trial(root,tag)
                if refs.setdefault(tag, fingerprint(r)) != fingerprint(r):
                    raise RuntimeError('Inputs, captured results or verdicts differ: '+tag)
                rows.append(dict(variant=name,run=rep+1,**r))
                dest.write_text(json.dumps(meta,indent=2)+'\n',encoding='utf8')
                print(tag,name,rep+1,'native',round(r['seconds'],4),'driver',round(r['driver_seconds'],4),flush=True)
    for v,d in pairs:
        if meta['sources'][v]!=describe(d):
            raise ValueError('Test inputs or executables changed during benchmark')
    meta['passed']=True
    meta['summary']={}
    for tag in suites:
        rec={}
        for v,_ in pairs:
            run=[r for r in rows if r['variant']==v and r['suite']==tag]
            rec[v]={name:statistics.median(r[name] for r in run) for name in ['seconds','driver_seconds']}
        if len(pairs)==2:
            rec['speedup']=rec['before']['seconds']/rec['after']['seconds']
        meta['summary'][tag]=rec
    dest.write_text(json.dumps(meta,indent=2)+'\n',encoding='utf8')
    print('PASS test files, native inputs, captured outputs and verdicts')
    for tag in suites:
        print(tag, 'median native seconds', *[
              f"{name}={statistics.median(r['seconds'] for r in rows if r['variant']==name and r['suite']==tag):.5f}"
              for name,_ in pairs])

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--before',type=Path)
    p.add_argument('--after',type=Path,default=Path(__file__).resolve().parent)
    p.add_argument('--repeats',type=int,default=3)
    p.add_argument('--suites',nargs='+',choices=tuple(TESTS),default=list(TESTS))
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    if args.repeats<1:
        p.error('repeats must be positive')
    pairs=([('before',args.before.resolve())] if args.before else []) + [('after',args.after.resolve())]
    bench(pairs,args.suites,args.repeats,args.output)

if __name__=='__main__':
    main()
