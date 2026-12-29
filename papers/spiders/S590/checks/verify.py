"""Rebuild the finite certificate from scratch, with no case data as input.

Usage: python3 verify.py [NUMBER_OF_WORKERS]
Requires GCC with C++17, GMP C++ headers, Python 3.10+, and binary64.
Use the default floating environment. Do not enable fast-math or disable asserts.
"""
import collections
import concurrent.futures
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent


def run(cmd):
    return subprocess.run(cmd, cwd=HERE, check=True, capture_output=True,
                          text=True).stdout


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def jobs(short, long):
    # Each tuple is L, smallest and largest 2-count, then 3-count range.
    # The ranges may overlap earlier checks and include infeasible counts.
    last = collections.defaultdict(int)
    for length, twos in short:
        require(2 <= length <= 292 and 0 <= twos < length, 'bad small pair')
        last[length] = max(last[length], twos)
    for length in range(2, 293):
        yield length, 0, 390, 1, 390
        yield length, 0, 0, 0, 0
        if last[length]:
            yield length, 1, last[length], 0, 0
    for length, twos in long:
        require(293 <= length <= 390 and 0 <= twos < length, 'new large pair')
        yield length, twos, twos, 0, 390


def runbranch(exe, job):
    length, a, b, c, d = job
    out = run([exe, str(length), str(length), '5000000',
               str(a), str(b), str(c), str(d)])
    data = tuple(map(int, out.split()))
    require(len(data) == 10 and data[:5] == job and data[-1] == 0,
            f'unresolved branch at {job}')
    return data


def pairs(output):
    return [tuple(map(int, row.split())) for row in output.splitlines()]


def main(workers, build):
    for name in ('single', 'branch', 'parity_bound', 'length', 'certify'):
        flags = ['-lgmpxx', '-lgmp'] if name == 'certify' else []
        run(['g++', '-O3', '-std=c++17', '-ffp-contract=off',
             name + '.cpp', '-o', build / name, *flags])
    print('Build complete', flush=True)
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        one = pool.submit(run, [build / 'single'])
        pre = pool.submit(run, [build / 'certify'])
        stride = min(8, workers)
        futures = [pool.submit(run, [build / 'length', str(293+i),
                                     '585', str(stride), '1']) for i in range(stride)]
        futures2 = [pool.submit(run, [build / 'parity_bound', str(i),
                                       str(min(292,i+9)), '0', '291'])
                    for i in range(2, 293, 10)]
        long = sorted(p for f in futures for p in pairs(f.result()))
        short = sorted(p for f in futures2 for p in pairs(f.result()))
        print(f'Initial checks left {len(short)} short and {len(long)} long pairs',
              flush=True)
        singles = one.result()
        require(singles == (HERE / 'single.log').read_text(), 'singleton log differs')
        require(pre.result() + run([sys.executable, 'small.py']) ==
                (HERE / 'census.txt').read_text(), 'census differs')
        print('Singleton and census checks passed', flush=True)
        for name, result in [('short', short), ('long', long)]:
            require(result == pairs((HERE / (name + '.txt')).read_text()),
                    name + ' pair list differs')
        # Schedule longer jobs early. This changes no mathematical step.
        pending = sorted(jobs(short,long), key=lambda j:abs(j[0]-170))
        batch = [pool.submit(runbranch, build / 'branch', j) for j in pending]
        results = sorted(f.result() for f in batch)
    print('Branch tests', sum(r[5] for r in results))
    require(results == pairs((HERE / 'branches.txt').read_text()),
            'branch log differs')
    print('All cases certified. Zero unresolved branches.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        main(int(sys.argv[1]) if len(sys.argv) > 1 else 4, pathlib.Path(directory))
