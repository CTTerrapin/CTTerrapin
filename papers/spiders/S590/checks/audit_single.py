from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from itertools import combinations

# Generate path elementary coefficients directly by X(P_n) recurrence.
def paths(n):
    ps=[Counter({():1})]
    for j in range(1,n+1):
        a=Counter({(j,):j})
        for i in range(2,j):
            for x,c in ps[j-i].items(): a[tuple(sorted(x+(i,)))]+=c*(i-1)
        ps.append(a)
    return ps

ps=paths(26)
@lru_cache(None)
def product(i,j):
    out=Counter()
    for x,p in ps[i].items():
        for y,q in ps[j].items(): out[tuple(sorted(x+y))]+=p*q
    return out

@lru_cache(None)
def hit(x,s):
    if s in (0,1): return F(1)
    if s<0 or not x: return F(0)
    return sum(hit(x[:i]+x[i+1:],s-v) for i,v in enumerate(x))/len(x)

checks=0
for n in range(10,27):
    for b in range(3,(n-4)//2+1):
        co=ps[n].copy()
        for i in (1,2,3):
            co.update(product(i,n-i)); co.subtract(product(b+i,n-b-i))
        for x in ps[n-1]:
            if min(x)==1: continue
            m=len(x); H=factorial(m)
            for j,c in Counter(x).items(): H=H*(j-1)**c//factorial(c)
            rhs=1-hit(x,b+2)-sum(F(1,i-1) for i in x if i>=4)/m if max(x)>=4 else 1-hit(x,b+2)
            if x[0]==2: rhs+=F(x.count(2),m*(m-1))*sum(F(1,i-1) for i in x[1:])
            assert F(co[(1,)+x],H)>=rhs,(x,b,n,rhs)
            checks+=1
print(checks)
