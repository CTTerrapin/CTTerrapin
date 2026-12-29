"""Optional exact audit of parity_bound.cpp on smaller spider orders.

Run with Python 3 from its directory after building the full certificate.
The test changes only the constants defining the target and loop ranges.
It compares each certified (order, length, number of twos) class to path
expansions using unbounded integers. It does not replace the full run.
"""
from collections import Counter
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

bases = list(range(6, 23))
source = Path('parity_bound.cpp').read_text()
source = source[:source.index('int main(')]
source = source.replace('constexpr int N=1170, MAX', 'int B, N; constexpr int MAX')
source = source.replace('g[MAX][N+2]', 'g[MAX][1172]')
for number in (577, 591, 593, 595):
    source = source.replace(str(number), f'(B+{number-576})')
source += '''
int main() {
 init();
 while(cin>>B) {
  N=2*B+18;
  for(int L=2;L<=N/4;L++)for(int x=0;x<L;x++)
   if(Instance(L,x).prove())cout<<B<<' '<<L<<' '<<x<<'\\n';
 }
}
'''
with TemporaryDirectory(dir='.') as folder:
    temp = Path(folder)
    cpp = temp/'audit.cpp'
    exe = temp/'audit'
    cpp.write_text(source)
    check_call(['g++','-O2','-std=c++17','-ffp-contract=off',str(cpp),'-o',str(exe)])
    result = check_output([str(exe)],input=' '.join(map(str,bases)),text=True)
passed = {tuple(map(int, row.split())) for row in result.splitlines()}

# Project onto variables e_2, e_4, e_5, ... before expanding the paths.
paths = [Counter({():1})]
for n in range(1,2*max(bases)+19):
    path = Counter()
    if n not in (1,3):
        path[(n,)] += 1
    for d in range(2,n+1):
        if d==3:
            continue
        for terms, coefficient in paths[n-d].items():
            path[tuple(sorted(terms+(d,)))] += (d-1)*coefficient
    paths.append(path)

negative = tested = certified = 0
for b in bases:
    n = 2*b+18
    spider = paths[n].copy()
    for terms, a in paths[n-2].items():
        spider[(2,)+terms] += 2*a
    for i in (1,2,3):
        for left, a in paths[b+i].items():
            for right, c in paths[n-b-i].items():
                spider[tuple(sorted(left+right))] -= a*c
    for terms, value in spider.items():
        if 2<=len(terms)<=n//4:
            tested += 1
            negative += value<0
            if (b,len(terms),terms.count(2)) in passed:
                certified += 1
                assert value>0, (b,terms,value)
assert certified and negative
print(len(bases),'orders,',tested,'coefficients,',negative,'negative,',certified,'certified, no discrepancies')
