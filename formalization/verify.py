"""Rebuild local proofs in an empty directory with a cached Mathlib v4.19.0."""
from pathlib import Path
import argparse, concurrent.futures, os, re, sys, tempfile, shutil, subprocess, hashlib

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--mathlib', type=Path, default=ROOT/'.lake/packages/mathlib',
                    help='path to the Mathlib v4.19.0 source directory, with built dependencies')
parser.add_argument('-j', '--jobs',type=int,default=2,help='parallel compiler processes')
args = parser.parse_args()
env = os.environ.copy()
env['LEAN_NUM_THREADS']='2'

def require(cond, message):
    if not cond:
        raise SystemExit(message)

def run(*cmd):
    p = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding='utf-8')
    if p.returncode or re.search(r'(warning|error):',p.stdout):
        raise RuntimeError(' '.join(cmd)+'\n'+p.stdout[:3500])
    return p.stdout

def log_check(s, keys):
    found = {}
    for line in s.strip().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(m is not None, 'Unexpected diagnostic ' + line)
        name, axioms = m.groups()
        require(set(axioms.split(', ')) <= {'Classical.choice','propext','Quot.sound'},
              'Unapproved axiom for ' + name)
        found[name] = axioms
    require(list(found) == keys, 'Requested and checked declarations differ')
    print('Checked', len(found), 'named declarations.',flush=True)

def build(name):
    result=run('lean','-o',name+'.olean',name+'.lean')
    require(not result.strip(),result)

def compare(name, output):
    f=ROOT/name
    require(f.is_file(), 'Missing reference file '+name)
    require(f.read_text(encoding='utf-8').strip()==output.strip(),'Reference output changed in '+name)

with tempfile.TemporaryDirectory(prefix='cantor-') as temp:
    work = Path(temp)
    manifest = ROOT / 'SHA256SUMS'
    if manifest.exists():
        for line in manifest.read_text(encoding='ascii').splitlines():
            digest, name = line.split('  ',1)
            require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest,
                  'Modified source or document ' + name)
        print('Archive file digests match.')
    ml=args.mathlib.resolve()
    lib=ml/'.lake/build/lib/lean'
    require((lib/'Mathlib/NumberTheory/Padics/RingHoms.olean').exists(),
            'Mathlib cache missing. Run lake exe cache get, or specify --mathlib.')
    dirs=[lib]
    for base in (ml/'.lake/packages',ml.parent):
        if (base/'batteries').exists():
            import json
            for pkg in json.loads((ml/'lake-manifest.json').read_text())['packages']:
                loc=base/pkg['name']/'.lake/build/lib/lean'
                if loc.is_dir(): dirs.append(loc.resolve())
            break
    env['LEAN_PATH']=os.pathsep.join(map(str,[work]+dirs))
    for f in [*ROOT.glob('*.lean'), ROOT/'lean-toolchain']:
        shutil.copyfile(f,work/f.name)
    shutil.copytree(ROOT/'standalone',work/'standalone')
    version=run('lean','--version')
    print(version.strip())
    require('version 4.19.0,' in version, 'Use the Lean version in lean-toolchain')
    files = list(work.rglob('*.lean'))
    for f in files:
        text=f.read_text(encoding='utf-8')
        require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac)\b',
                    re.sub(r'/-.*?-/|--[^\n]*|"[^"]*"','',text,flags=re.S)),
                    'Unexpected token in ' + f.name)
    keys = re.findall(r'^#print axioms (\S+)$',(work/'Audit.lean').read_text(encoding='utf-8'),re.M)
    require(len(keys)==len(set(keys)), 'Duplicate declarations')
    planned={}
    for f in work.glob('*.lean'):
        if f.stem in ('Audit','AuditAll','Statements'):continue
        imports=re.findall(r'^import (\S+)',f.read_text(encoding='utf-8'),re.M)
        planned[f.stem]={x for x in imports if x.split('.')[0] not in ('Std','Mathlib','Lean')}
    required=set()
    def visit(m):
        if m not in required:
            required.add(m)
            for x in planned[m]: visit(x)
    visit('TernaryProof')
    require(required==set(planned),'A module is disconnected from the root')
    finished=set()
    running={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while planned or running:
            free=args.jobs-len(running)
            ready=sorted(n for n,v in planned.items() if v <= finished)
            for m in ready[:free]:
                running[pool.submit(build,m)]=m
                planned.pop(m)
            require(bool(running),'Cyclic dependencies')
            for job in concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED).done:
                m=running.pop(job)
                job.result()
                finished.add(m)
                print('Built',m,flush=True)
    print('Rechecking imports with --trust=0.',flush=True)
    check=run('lean','--trust=0','AuditAll.lean')
    print(check.strip(),flush=True)
    compare('All-declarations.txt',check)
    result=run('lean','Audit.lean')
    log_check(result,keys)
    compare('Axioms.txt',result)
    compare('Statements.txt',run('lean','Statements.lean'))
    standalone = work/'standalone/Lagarias110.lean'
    require(re.findall(r'^import (.+)$',standalone.read_text(encoding='utf-8'),re.M)==['Std'],
          'The standalone file must use only Std')
    env.pop('LEAN_PATH',None)
    log_check(run('lean','--trust=0','standalone/Lagarias110.lean'),keys[:13])
    print('All checks passed.')
