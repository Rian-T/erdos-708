"""Finite diagnostics only. No Lean, LP or factorization code is used."""
from itertools import combinations
from math import prod, gcd

def check(a, x, m, b, bound):
    return (len(set(b)) == len(b) and len(b) <= bound and
            all(m <= t < m+x for t in b) and prod(b) % prod(a) == 0)

def direct(a, x, m):
    for k in range(x+1):
        for b in combinations(range(m,m+x), k):
            if prod(b) % prod(a) == 0:
                return b
    raise AssertionError((a,x,m))

def residual(a,x,m):
    left={prod(a): ()}
    for b in range(m,m+x):
        for d,w in list(left.items()):
            q=d//gcd(d,b)
            if q not in left or len(left[q])>len(w)+1:
                left[q]=w+(b,)
    return left[1]

def require(ok, context):
    if not ok:
        raise AssertionError(context)

def run():
    # A has product 12. The block 5..8 has no single multiple of 12.
    a=(3,4)
    require(check(a,4,5,(6,8),2),'good')
    for b,k in [((6,6),2),((6,8),1),((6,12),2),((5,7),2)]:
        require(not check(a,4,5,b,k),('bad',b,k))
    count=0
    for x in range(0,10):
        for k in range(x+1):
            for a in combinations(range(1,x+1),k):
                for m in range(-10,16):
                    witness=direct(a,x,m)
                    other=residual(a,x,m)
                    require(len(other)==len(witness) and check(a,x,m,witness,2*k)
                            and check(a,x,m,other,2*k), (a,m,witness,other))
                    count+=1
    print('PASS 1 positive and 4 negative controls')
    print('PASS',count,'tuples: all X=0..9, all subsets of 1..X, starts -10..15')
    print('Two methods agree on each minimum and each witness passes the direct test.')
if __name__=='__main__':
    run()
