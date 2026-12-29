"""Independent cross-check using NumPy for two fast filters and the
unscaled path recurrence with Python integers for the mixed cases.
Run with Python 3.10 or later and NumPy. Set WORKERS for parallelism.
"""
import os
import sys
sys.setrecursionlimit(max(sys.getrecursionlimit(), 3000))
from functools import lru_cache
from multiprocessing import Pool
import numpy as np

@lru_cache(maxsize=200000)
def path(h,k,x,y):
    if x+y==0:
        return 1
    p=int(x+y==1)
    if x: p+=(h-1)*path(h,k,x-1,y)
    if y: p+=(k-1)*path(h,k,x,y-1)
    return p

def mixed(n,b,c,size,lim):
    # Check each pair against exact coefficients by enumerating cuts.
    for k in range(3,2*size+1):
        for h in range(max(2,k-size),min(k,size+1)):
            for j in range(min(lim,(n-h)//k),1,-1):
                i,r=divmod(n-k*j,h)
                if r: continue
                value=path(h,k,i,j)
                for y in range(min(j,(b+c)//k)+1):
                    for x in range(min(i,(c-k*y)//h)+1):
                        if x or y:
                            value+=path(h,k,x,y)*path(h,k,i-x,j-y)
                    for x in range(max(0,1+(b-k*y)//h),min(i,(b+c-k*y)//h)+1):
                        value-=path(h,k,x,y)*path(h,k,i-x,j-y)
                if value<0:
                    return True
    return False

def prefix(t,h,k,x):
    # For weights 1..t, there are I cuts h,2h,... and J cuts k,k+h,...
    # after division by (h-1)^(x-2). Sum the two arithmetic progressions.
    I=t//h
    J=np.maximum(0,1+(t-k)//h)
    return ((I+J)*k*(h-1)*h+h*h*(k-1)*(I*x+(J*(J-1)-I*(I+1))//2))

def solve(n):
    # The middle leg is b. Then 3 <= c <= min(b,n-1-2b).
    values=np.arange(3,(n-4)//2+1,dtype=np.int64)
    sizes=np.minimum(values,n-1-2*values)-2
    b=np.repeat(values,sizes)
    c=np.arange(len(b),dtype=np.int64)+3-np.repeat(sizes.cumsum()-sizes,sizes)
    counts=[len(b)]
    for h in range(2,n//2+1):
        if n%h==0:
            sel=(b+c)//h==b//h+c//h
            b,c=b[sel],c[sel]
    counts.append(len(b))
    # Pre-filter in an order different from the C++ verifier.
    for h in range(2,n//2+1):
        if not len(b): break
        for k in [h+n%h,n%h]:
            x=(n-k)//h
            if not x or k<2 or h==k: continue
            full=(h-1)*(x*h*(k-1)+k*(h-1))
            delta=prefix(b+c,h,k,x)-prefix(c,h,k,x)-prefix(b,h,k,x)
            sel=delta<=full
            b,c=b[sel],c[sel]
    counts.append(len(b))
    pairs=[(int(u),int(v)) for u,v in zip(b,c)]
    for size,lim in [(12,16),(24,n)]:
        pairs=[(u,v) for u,v in pairs if not mixed(n,u,v,size,lim)]
        counts.append(len(pairs))
    return counts,[(n-u-v-1,u,v) for u,v in pairs]

if __name__=='__main__':
    counts=np.zeros(5,dtype=np.int64)
    survivors=[]
    with Pool(processes=int(os.getenv('WORKERS','4'))) as pool:
        for n,(row,left) in enumerate(pool.imap(solve,range(10,1171),chunksize=4),10):
            counts+=row
            survivors+=left
            if n%100==0 or n==1170:
                print(n,counts.tolist(),survivors,flush=True)
    if counts.tolist()!=[43751753,13662555,37371,395,3] or survivors!=[(8,5,3),(14,9,5),(590,576,3)]:
        raise ValueError("Discrepancy")
