"""Additional checks by different representations. Python standard library only.
No code is imported from the certificate or from the symbolic algebra check.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def require(test):
    if not test:
        raise ValueError("cross-check failed")


def quotient(a, r):
    # Use separated counts in the a-2 old slots, the special pair and each suffix pair.
    caps = (a-2,) + (2,)*r
    cells = [x for x in product(*(range(c+1) for c in caps)) if sum(x) == r
             and all(sum(x[:j+2]) > j for j in range(r))]
    w = [prod(comb(c,k) for c,k in zip(caps,x)) for x in cells]
    n = len(cells)
    h = [a-2 + (next(t for t in range(1,r+1) if sum(x[:t+1])==t)
                if x[0] else 0) for x in cells]
    mean = F(sum(k*z for k,z in zip(w,h)),sum(w))
    M = [[F(0) for j in cells] for i in cells]
    tau = a+r-1
    for i,x in enumerate(cells):
        for j,z in enumerate(cells):
            if sum(abs(u-v) for u,v in zip(x,z)) == 2:
                k = next(b for b in range(r+1) if x[b]>z[b])
                l = next(b for b in range(r+1) if x[b]<z[b])
                M[i][j] = F(-x[k]*(caps[l]-x[l]))
        M[i][i] = -sum(M[i])-tau
        M[i].append(h[i]-mean)
    # Solve the Poisson equation by rational row reduction, with row swaps allowed.
    for i in range(n):
        k = next(k for k in range(i,n) if M[k][i])
        M[i], M[k] = M[k], M[i]
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(n):
            if i != j and M[j][i]:
                M[j] = [x-M[j][i]*y for x,y in zip(M[j],M[i])]
    energy = sum(w[i]*(h[i]-mean)*M[i][-1] for i in range(n))/sum(w)
    return energy*tau/(mean*(mean-a+2))


def sets(a, r):
    # Test all constraints by explicit prefixes of a binary word.
    n = a+2*r-2
    for ones in combinations(range(n),r):
        x = tuple(int(i in ones) for i in range(n))
        if all(sum(x[:a+2*j]) >= j+1 for j in range(r)):
            yield x


def h(a, x):
    if sum(x[:a-2]) == 0:
        return a-2
    return a-1+next(j for j in range(sum(x)) if sum(x[:a+2*j]) == j+1)


def split(a, r):
    X = set(sets(a, r))
    A = {x[1:] for x in X if not x[0]}
    B = {x[1:] for x in X if x[0]}
    require(A == set(sets(a-1,r)) and B == set(sets(a+1,r-1)))
    require(all(h(a,(0,)+u)==1+h(a-1,u) for u in A))
    degrees = {v:0 for v in B}
    # Record the incidence counts and reconstruct every A edge from the cliques.
    pairs = {v:[] for v in B}
    for u in A:
        for i,bit in enumerate(u):
            if bit:
                v = u[:i]+(0,)+u[i+1:]
                degrees[v] += 1
                pairs[v].append(u)
    require(all(h(a,(1,)+v)==h(a+1,v)==degrees[v] <= a+r-2 for v in B))
    require(sum(degrees.values()) == len(A)*r)
    edge_count = sum(1 for u in A for i,k in enumerate(u) if k
                     for j in range(i+1,len(u)) if u[j]==0 and
                     u[:i]+(0,)+u[i+1:j]+(1,)+u[j+1:] in A)
    require(sum(comb(len(v),2) for v in pairs.values()) == edge_count)
    require(sum(h(a,x) for x in X)*a == len(X)*(a-2)*(a+r))


def dyck(n):
    raw = set()
    for p in combinations(range(2*n), n):
        x = tuple(int(j in p) for j in range(2*n))
        if all(2*sum(x[:i])>=i for i in range(1,2*n+1)):
            raw.add(x[1:-1])
    require(raw==set(sets(2,n-1)))


if __name__ == "__main__":
    for a,r,y in [(3,3,F(3)),(4,3,F(8,9)),(4,4,F(561,1000))]:
        best = quotient(a,r)
        require(0<best<y)
        print(f"Quotient resolvent at ({a},{r}) gives {best} < {y}")
    for n in range(2,10):
        dyck(n)
    print("Dyck bijections at n=2,...,9: OK")
    for a in range(3,9):
        for r in range(2,7):
            split(a,r)
    print("Layer, degree, mean and edge checks for 30 parameter pairs: OK")

