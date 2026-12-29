"""Direct check at the near-zero coefficient. No hull or sieve is used."""
from fractions import Fraction
from functools import cache

@cache
def path(fours, fives):
    if min(fours, fives)<0:
        return 0
    if fours+fives==0:
        return 1
    return (fours+fives==1) + 3*path(fours-1,fives) + 4*path(fours,fives-1)

def ratio(b):
    f= (2*b-12)//4
    p=path(f,6)
    loss=sum(path(i,j)*path(f-i,6-j) for i in range(f+1)
             for j in range(7) if b<4*i+5*j<=b+3)
    return Fraction(p-loss,p)

for b in (512,516,576):
    x=ratio(b)
    print(b, x, float(x))
    if (x>0)!=(b>=516):
        raise ValueError('Unexpected sign')
