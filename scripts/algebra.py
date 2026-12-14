"""Exact algebra checks for the all-rank argument. Requires SymPy 1.14.
Run certificate.py separately for the three full labelled matrices.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / ".deps"))
import sympy as s

a, r = s.symbols("a r")
Q = s.Rational


def equal(x, z):
    delta = s.cancel(x-z)
    if delta != 0:
        raise ArithmeticError(delta)


def positive_coeffs(poly, *symbols):
    coeffs = s.Poly(poly, *symbols).coeffs()
    if not coeffs or min(coeffs) <= 0:
        raise ArithmeticError(poly)


def C(a, r):
    return (a-2)**2*(a+r)*r / (a**2*(a+r-1))


def mu(a, r):
    return (a-2)*(a+r)/a


def Y(a, r):
    return 2*(a+r+1) / (r*(a-1)*(a-2))


def rank_two():
    # Cell order: old/tail, special/tail, old/old, old/special, special/special.
    L = s.Matrix([
        [a+1, -2, 3-a, -2, 0],
        [2-a, 2*a-3, 0, 2-a, -1],
        [-4, 0, 8, -4, 0],
        [-2, -2, 3-a, a+2, -1],
        [0, -4, 0, 4-2*a, 2*a]])
    w = [2*a-4, 4, (a-3)*(a-2)/2, 2*a-4, 1]
    h = s.Matrix([a-1, a-2, a, a, a-2])
    g = s.Matrix([
        -(a**2-4*a-16)/(2*a*(a-2)),
        -(a+8)/(2*a),
        2*(a**2+6*a+4)/(a*(a-2)*(a+1)),
        -2*(a**2-5*a-4)/(a*(a-2)*(a+1)),
        -4*(2*a+1)/(a*(a+1))])
    v = h - mu(a, 2)*s.ones(5, 1)
    for z in (L-(a+1)*s.eye(5))*g - v:
        equal(z, 0)
    equal(sum(w[i]*g[i] for i in range(5)), 0)
    y = sum(w[i]*g[i]*v[i] for i in range(5))/sum(w)/C(a, 2)
    equal(y, (a**3+a**2+32*a+24)/((a-2)**2*(a+2)*(a+3)))
    equal(Y(a, 2)-y, 2*(3*a**3-13*a**2-8*a-6) /
          ((a-2)**2*(a-1)*(a+2)*(a+3)))
    positive_coeffs((3*a**3-13*a**2-8*a-6).subs(a, a+5), a)
    print("Rank two, all a >= 5: OK")


t = a+r-1
H = mu(a+1, r-1)
p = s.factor(H/(H+r))
w = s.factor(1-p)
u = s.factor(p*w*(mu(a-1, r)+1-H))
b = s.factor(H-t*p)
A = a*(a-3)**2*t / ((a-2)**2*(a-1)*(a+2*r-1))
B = 4*t / ((a-2)**2*(a-1)**2*(r-1))
D = (a*(a+1)*(a*r-a-3*r+1)**2 /
     ((a-2)**2*(a-1)**2*(r-1)*(a+2*r-1)))


def algebra():
    equal(p*(mu(a-1, r)+1)+w*H, mu(a, r))
    equal(b, (a-1)**2*(a+r)*(r-1)/(a*(a+1)*(a+2*r-1)))
    equal(1/b-1/H, 1/C(a+1, r-1))
    d, z = s.symbols("d z")
    equal((H*d-z)**2/H-t*p*d**2, b*(d-z/b)**2-z**2/C(a+1, r-1))
    equal(p*(t-1)*C(a-1, r)/t, A*C(a, r))
    equal(u**2/(w*b), B*C(a, r))
    equal((w+u/b)**2*C(a+1, r-1)/w, D*C(a, r))
    print("Mean, completed square, and all three recursion coefficients: OK")


def step(left, child):
    return A*left+B+D*child/(1-child)


def supersolution():
    F = s.factor(Y(a, r)-step(Y(a-1, r), Y(a+1, r-1)))
    P = ((a-5)**3*(r**2+r-2)+(a-5)**2*(14*r**2+10*r-30)
         +(a-5)*(63*r**2+21*r-152)+82*r**2-24*r-256)
    E = r*(a-2)**3*(a-1)*(a+2*r-1)*(a**2*r-a**2-a*r-a-2*r-2)
    equal(F, 4*P/E)
    for poly in (P, E):
        positive_coeffs(poly.subs({a: a+5, r: r+3}), a, r)
    y3 = s.factor(step(0, Y(4, r-1)).subs(a, 3))
    equal(y3, (r-2)*(2*r+5)/((r+1)*(2*r-7)))
    F4 = s.factor(Y(4, r)-step(y3, Y(5, r-1)).subs(a, 4))
    N = 26*r**4-135*r**3-351*r**2+677*r+1155
    E4 = 3*r*(r+1)*(2*r-7)*(2*r+3)*(5*r-11)
    equal(F4, N/E4)
    equal(N.subs(r, r+8), 26*r**4+697*r**3+6393*r**2+22389*r+21483)
    positive_coeffs(N.subs(r, r+8), r)
    print("Two unbounded polynomial regions: OK")
    exceptions = {4: Q(561, 1000), 5: Q(17, 25), 6: Q(16, 25)}
    table = [(5, Q(1817, 878), Q(81167, 119847), Q(723, 2030)),
             (6, Q(55, 28), Q(5039, 7980), Q(113, 342)),
             (7, Q(31, 18), Q(260, 459), Q(7949, 26649))]
    for j, z3, z4, z5 in table:
        y4 = exceptions.get(j, Y(4, s.Integer(j)))
        z = exceptions[j-1]
        equal(z3, step(0, z).subs({a: 3, r: j}))
        equal(z4, step(z3, Y(5, r-1)).subs({a: 4, r: j}))
        equal(z5, step(y4, Y(6, r-1)).subs({a: 5, r: j}))
        if not (0 < z < 1 and z4 <= y4 < 1 and z5 <= Y(5, s.Integer(j))):
            raise ArithmeticError(j)
        print(f"r={j}  y3={z3}  required y4={z4}  required y5={z5}")
    print("All exceptional scalar transitions: OK")


if __name__ == "__main__":
    rank_two()
    algebra()
    supersolution()

