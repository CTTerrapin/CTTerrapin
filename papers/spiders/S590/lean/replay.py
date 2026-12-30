"""Run the finite Lean modules in a bounded pool. Requires Python 3.9+."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import argparse
import os
import subprocess
import time

ROOT = Path(__file__).resolve().parent
def lake(*args, log=None):
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    subprocess.run(['lake', *args], env=env, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs', type=int, default=2, help='maximum simultaneous batch modules')
    p.add_argument('--cache', action='store_true', help='download the relevant mathlib cache first')
    p.add_argument('--group', choices=['all','singleton','short','long','reduction'], default='all')
    args = p.parse_args()
    if args.jobs < 1:
        p.error('at least one job is required')
    if args.cache:
        imports = {ln.split()[1] for f in ROOT.glob('**/*.lean') if '.lake' not in f.parts
                   for ln in f.read_text(encoding='utf8').splitlines() if ln.startswith('import Mathlib.')}
        lake('exe', 'cache', 'get', *sorted(imports))
    lake('build','NewSpider.Reduction','MinProof.Scope','NewSpider.Margins')
    if args.group == 'reduction':
        return
    groups = {'singleton': ('Batches','AllSingleton'), 'short': ('ShortBatches','AllShorts'),
              'long': ('LongBatches','AllLongs')}
    chosen = [v for k,v in groups.items() if args.group in ('all',k)]
    files = [f for folder,_ in chosen for f in (ROOT/'NewSpider'/folder).glob('*.lean')]
    logdir = ROOT/'.lake'/'replay'
    logdir.mkdir(exist_ok=True, parents=True)
    def run(f):
        module = '.'.join(f.relative_to(ROOT).with_suffix('').parts)
        start = time.monotonic()
        with (logdir/(module+'.log')).open('w', encoding='utf8') as log:
            lake('build', module, log=log)
        return module, int(time.monotonic()-start)
    failures = []
    with ThreadPoolExecutor(args.jobs) as pool:
        jobs = {pool.submit(run,f):f for f in sorted(files)}
        for i,job in enumerate(as_completed(jobs),1):
            try:
                name,seconds=job.result()
                print(f'[{i}/{len(files)}] {name} passed ({seconds}s)',flush=True)
            except subprocess.CalledProcessError:
                failures.append(str(jobs[job]))
                print(f'[{i}/{len(files)}] {jobs[job]} FAILED',flush=True)
    if failures:
        raise SystemExit(f'{len(failures)} modules failed. See {logdir}.')
    for _,name in chosen:
        lake('build','NewSpider.'+name)
    if args.group == 'all':
        lake('build','Spider1170')
        lake('env','lean','-s','131072','Spider1170.lean')
    else:
        print('Only the selected group was checked.')

if __name__ == '__main__':
    main()
