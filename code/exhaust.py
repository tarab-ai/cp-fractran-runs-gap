"""An efficient variant of the rational game ("FRACTRAN with exhaustion and catalysts").
A rule is a pair (num, den), NOT reduced: it applies when den divides n, so a prime in both num and den is tested
but not consumed (a catalyst).  One step takes the first applicable rule and applies it as many times in a row as
it stays applicable.  n is kept as its vector of prime exponents, each exponent an ordinary binary integer, so one
step costs a division with remainder on the exponents instead of a unary loop.
Demonstration: the Collatz map, with n in the exponent of A."""
def step(rules, v):
    for num, den in rules:
        if all(v.get(p, 0) >= e for p, e in den.items()):
            net = {p: num.get(p, 0) - den.get(p, 0) for p in set(num) | set(den)}
            ks = [(v.get(p, 0) - den[p]) // (-d) + 1 for p, d in net.items() if d < 0 and p in den]
            k = min(ks) if ks else 1          # a rule that consumes nothing is applied once
            for p, d in net.items():
                v[p] = v.get(p, 0) + k * d
            return True
    return False
R = lambda num, den: (dict(num), dict(den))
COLLATZ = [
    R({'S0': 1, 'B': 1}, {'S0': 1, 'A': 2}),      # state 0: halve, B = n div 2, A = n mod 2   (S0 is a catalyst)
    R({'S1': 1},         {'S0': 1, 'A': 1}),      # remainder 1 -> state 1 (odd)
    R({'S2': 1},         {'S0': 1}),              # remainder 0 -> state 2 (even)
    R({'S1': 1, 'A': 6}, {'S1': 1, 'B': 1}),      # odd: A = 6 * B
    R({'S0': 1, 'A': 4}, {'S1': 1}),              #      + 4, back to state 0      (3n+1 = 6*((n-1)/2) + 4)
    R({'S2': 1, 'A': 1}, {'S2': 1, 'B': 1}),      # even: A = B
    R({'S0': 1},         {'S2': 1}),              #       back to state 0
]
def orbit_steps(n):
    v = {'A': n, 'S0': 1}; steps = 0; visited = 0
    home = lambda: v.get('S0', 0) == 1 and v.get('B', 0) == 0
    while not (v['A'] == 1 and home()):
        step(COLLATZ, v); steps += 1
        if home(): visited += 1
    return steps, visited
def plain(n):
    c = 0
    while n != 1: n = n // 2 if n % 2 == 0 else 3 * n + 1; c += 1
    return c
for n in (27, 97, 2**64 + 1, 10**60 + 7):
    s, vis = orbit_steps(n)
    print("n = %s: %d steps of the variant for %d Collatz steps (%.1f per step); matches direct computation: %s" % (n if n < 10**6 else "%.3e" % n, s, vis, s / vis, vis == plain(n)))
