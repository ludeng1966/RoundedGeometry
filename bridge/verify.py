"""Verify and replay the 13 CrossPaper declarations integrated in Unified/CrossPaper.lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

here = Path(__file__).resolve().parent
base = here.parent
allow = {'propext', 'Classical.choice', 'Quot.sound'}

def digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main() -> None:
    if not __debug__:
        sys.exit('Use Python without -O.')
    env = dict(os.environ)
    for k in ('LEAN_PATH', 'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONOPTIMIZE'):
        env.pop(k, None)
    if env.get('LEAN_BIN'):
        env['PATH'] = env['LEAN_BIN'] + os.pathsep + env['PATH']
    lake = shutil.which('lake')
    if not lake:
        sys.exit('Put Lean 4.37.0 and Lake on PATH.')
    subprocess.run([sys.executable, '-B', str(base / 'verify.py'), '--integrity'], env=env, cwd=base, check=True)
    names = re.findall(r'^#print axioms (\S+)', (here / 'BridgeAudit.lean').read_text(encoding='utf-8'), re.M)
    assert names and len(names) == len(set(names))
    logs = here / 'rerun'
    logs.mkdir(exist_ok=True)
    summary = dict(
        base_manifest=digest(base / 'SHA256SUMS'),
        sources={
            'Unified/CrossPaper.lean': digest(base / 'Unified' / 'CrossPaper.lean'),
            'BridgeAudit.lean': digest(here / 'BridgeAudit.lean'),
            'verify.py': digest(here / 'verify.py'),
        },
        steps=[],
    )
    with tempfile.TemporaryDirectory(prefix='crosspaper-') as tmp:
        root = Path(tmp)
        for row in (base / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
            sig, name = row.split('  ', 1)
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / name, dest)
            assert digest(dest) == sig
        shutil.copyfile(here / 'BridgeAudit.lean', root / 'BridgeAudit.lean')
        tasks = [
            ('version', ['env', 'lean', '--version']),
            ('build', ['build', 'Unified.CrossPaper']),
            ('audit', ['env', 'lean', 'BridgeAudit.lean']),
            ('fresh', ['env', 'leanchecker', '-v', '--fresh', 'Unified.CrossPaper']),
            ('paranoid', ['env', 'leanchecker-paranoid', '-v', '--fresh', 'Unified.CrossPaper']),
        ]
        def step(task):
            label, args = task
            print('Running lake', ' '.join(args), flush=True)
            result = subprocess.run([lake, *args], cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            text = result.stdout.decode('utf-8', 'replace').replace(str(root), '[temporary project]')
            (logs / (label + '.log')).write_text(text, encoding='utf-8', newline='\n')
            if result.returncode:
                print(text[-3200:])
                sys.exit(result.returncode)
            if label == 'version':
                assert '4.37.0' in text
            elif label == 'audit':
                found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
                assert sorted(names) == sorted(n for n, _ in found), text
                for name, deps in found:
                    assert set(deps.replace(',', ' ').split()) <= allow, (name, deps)
                summary['audited'] = len(found)
            elif label == 'build':
                assert 'warning:' not in text, text[-1200:]
            else:
                assert 'Unified.CrossPaper' in text, text[-1200:]
            print('PASS', label, flush=True)
            return {'argv': ['lake', *args], 'exit_code': 0, 'log': label + '.log'}
        summary['steps'].extend(map(step, tasks[:3]))
        with ThreadPoolExecutor(max_workers=2) as pool:
            summary['steps'].extend(pool.map(step, tasks[3:]))
    (logs / 'results.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8', newline='\n')
    print('PASS', len(names), 'named declarations and both fresh replays')

if __name__ == '__main__':
    main()
