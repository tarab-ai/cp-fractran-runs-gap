"""Conway 1972 read as a construction manual: compile a Minsky program into a rational game exactly by his recipe
(one coordinate per register, two state coordinates, orders listed in decreasing label, preceded by (0|1,-1)),
and apply it to f = the Collatz map itself.  Entry and exit are both labelled 0, so on exit the game starts
again: the powers of 2 met from 2^n are 2^f(n), 2^f(f(n)), ..."""
from fractions import Fraction as F
PR = [2, 3, 5, 7, 11, 13, 17, 19]
def compile_minsky(orders, nreg):
    """orders: {label: ('inc', reg, next)} or {label: ('dec', reg, next_if_positive, next_if_zero)}"""
    s, t = PR[nreg], PR[nreg+1]
    out = [F(s, t)]
    for m in sorted(orders, reverse=True):
        o = orders[m]
        if o[0] == 'inc': out.append(F(PR[o[1]] * t**o[2], s**m))
        else:
            out.append(F(t**o[2], PR[o[1]] * s**m)); out.append(F(t**o[3], s**m))
    return out
def g(P, n):
    for f in P:
        if n % f.denominator == 0: return n // f.denominator * f.numerator
def powers_of_two(P, n, count, limit=10**7):
    out = []
    for _ in range(limit):
        n = g(P, n)
        if n & (n-1) == 0:
            out.append(n.bit_length()-1)
            if len(out) == count: break
    return out
# registers: a = 0, b = 1.  f(n) = n/2 (n even), 3n+1 (n odd)
COLLATZ = {0: ('dec', 0, 1, 5), 1: ('dec', 0, 2, 7), 2: ('inc', 1, 3), 3: ('dec', 0, 1, 5),
           5: ('dec', 1, 6, 0), 6: ('inc', 0, 5),
           7: ('dec', 1, 8, 14), 8: ('inc', 0, 9), 9: ('inc', 0, 10), 10: ('inc', 0, 11), 11: ('inc', 0, 12), 12: ('inc', 0, 13), 13: ('inc', 0, 7),
           14: ('inc', 0, 15), 15: ('inc', 0, 16), 16: ('inc', 0, 17), 17: ('inc', 0, 0)}
P = compile_minsky(COLLATZ, 2)
print("fractions:", len(P), "| every fraction is a ratio of products of 2, 3, 5, 7; no '+1' anywhere")
def orbit(n, count):
    out = []
    for _ in range(count):
        n = n//2 if n % 2 == 0 else 3*n+1
        out.append(n)
    return out
for n in (6, 7, 27):
    k = 12 if n != 27 else 115
    got = powers_of_two(P, 2**n, k)
    print("start 2^%d: exponents of the powers of 2 met = Collatz orbit of %d: %s  (first few %s)" % (n, n, got == orbit(n, k), got[:8]))
inc = compile_minsky({0: ('inc', 0, 0)}, 1)
print("program 'add 1 and exit' compiles to", [str(f) for f in inc], "-> powers of 2 from 2^3:", powers_of_two(inc, 8, 5))
