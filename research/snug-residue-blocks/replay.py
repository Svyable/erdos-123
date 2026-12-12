from math import gcd
from itertools import combinations
def check(x):
    if not x: raise AssertionError("conductor check")
cases=0
for d in range(1,16):
    for e in range(1,16):
        if gcd(d,e)!=1:continue
        F=(d-1)*(e-1)
        for I in range(e-1,e+5):
            for J in range(d-1,d+5):
                S={d*i+e*j for i in range(I+1) for j in range(J+1)}
                check(set(range(F,d*I+e*J-F+1))<=S)
                cases+=1
A={48,50,60,64};B={54,72,75}
sums=lambda A:{sum(t) for k in range(len(A)+1) for t in combinations(A,k)}
check(set(range(236,242))<=sums(A|B))
check({108,110,112,114}<=sums(A) and {126,129}<=sums(B))
print("PASS bounded boxes",cases,"and smooth fixture 236..241")
