"""Rebuild the signed AP obstruction with the global Dirichlet GRH premise explicit."""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
if not __debug__: raise SystemExit('Use standard Python settings, without -O')
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)

def check(b,msg):
    if not b: raise SystemExit(str(msg))

def sha(f):
    with Path(f).open('rb') as h:
        return hashlib.file_digest(h,'sha256').hexdigest()

def read(name):
    return Path(name).read_text('utf8')

def getjson(name):
    return json.loads(read(name))

def module_path(n):
    check(re.fullmatch(r'\w+(?:\.\w+)*',n),'Invalid module '+n)
    return Path(*n.split('.')).with_suffix('.lean')

def reports(n,body,log,own):
    check(not re.search(r"(?i)sorryAx|declaration uses.*sorry|error[:(]",log),n+' has errors')
    raw=re.sub(r'/\-.*?\-/|--[^\n]*',' ',body,flags=re.S)
    check(not re.search(r'(?m)^(?:private |public )?(?:unsafe|axiom|run_tac|#eval)\b|(?<!\w)(?:native_decide|sorry|admit)\b',raw),n+' contains unreviewed code')
    if own:check('warning:' not in log,n+' has a warning')
    expected=re.findall(r'^#print axioms ([\w.]+)',body,re.M)
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    check(len(rows)==len(expected),n+' incomplete report')
    for (full,used),w in zip(rows,expected):
        check(full==w or full.endswith('.'+w),n+' unexpected declaration '+full)
        check({s.strip() for s in used.split(',') if s.strip()} <= {'propext','Classical.choice','Quot.sound'},(n,full,used))
    return len(rows)

def package_libs(project):
    version=subprocess.check_output(['lean','--version'],encoding='utf8').strip()
    check('version 4.36.0,' in version,version)
    print(version,flush=True)
    libs=[]
    for item in getjson('lake-manifest.json')['packages']:
        name=item['name']
        d=project/'.lake/packages'/name
        check((d/'.git').exists(),'Missing '+name+'. Run lake exe cache get first.')
        got=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],encoding='utf8').strip()
        check(got==item['rev'],(name,got,item['rev']))
        lib=d/'.lake/build/lib/lean'
        if name=='mathlib':
            check(got=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842' and (lib/'Mathlib.olean').is_file(), 'Mathlib missing or changed')
            print('Mathlib '+got,flush=True)
        if lib.is_dir():libs.append(lib)
    return libs

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--project',type=Path,default=ROOT)
    opt=p.parse_args()
    for line in read('SHA256SUMS').splitlines():
        h,k=line.split('  ',1)
        check(sha(k)==h,k+' failed the checksum')
    src=ROOT/'lean'
    libs=package_libs(opt.project.resolve())
    spec=getjson('sources.json')
    names=spec['core']
    checks=0
    warnings=0
    seen=set()
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='build-') as td:
        tmp=Path(td)
        out=tmp/'out'
        out.mkdir()

        env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[out,*libs]))}
        for i,n in enumerate(names):
            meta=spec['modules'][n]
            check(set(meta['deps'])<=seen,'Import order error '+n)
            f=module_path(n)
            b=(src/f).read_bytes()
            if meta.get("git"):
                check(hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()==meta["git"],'Source mismatch '+n)
            target=out/f.with_suffix('.olean')
            target.parent.mkdir(parents=True,exist_ok=True)
            print(f'[{i+1}/{len(names)}] {n}',flush=True)
            cmd=['lean',*meta['args'],'-R','.', '-o',str(target),str(f)]
            r=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=r.stdout.decode('utf8')
            if log.strip():print(log.rstrip(),flush=True)
            check(r.returncode==0 and target.is_file(),n+' failed')
            checks+=reports(n,b.decode('utf8'),log,'git' not in meta)
            warnings+=log.count('warning:')
            seen.add(n)
    print('CORE with explicit global GRH premise')
    print('PASS',len(names),'modules',checks,'axiom reports',warnings,'upstream warnings',flush=True)

if __name__=='__main__':main()
