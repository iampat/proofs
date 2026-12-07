"""Order one-point, Round 9 Move 1: three small numerical checks (floating, not certified)."""
import mpmath as mp

mp.mp.dps = 60

def tet(b, k):
    x = mp.mpf(1)
    for _ in range(k):
        x = b ** x
    return x

def super_root(N, lo, hi):
    lo, hi = mp.mpf(lo), mp.mpf(hi)
    g = lambda t: tet(t, 3) * mp.log(t) - mp.log(N)
    for _ in range(230):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2

# Check A: E_alpha(i t_N) = -1 with alpha = pi / t_N (t_10).
t10 = super_root(10, mp.mpf('1.7'), mp.mpf('1.8'))
alpha = mp.pi / t10
EA = mp.exp(alpha * 1j * t10)
print("A t_10 =", mp.nstr(t10, 15), " |E_alpha(i t_10) + 1| =", mp.nstr(abs(EA + 1), 5))
print("A check tet4(t_10) =", mp.nstr(tet(t10, 4), 20))

# Check B: q identities. pi^(-pi) = exp(2 pi i tau) at tau = i log(pi)/2;
# at t_10 the analogue of q = pi^(-u) is t_10^(-tet3(t_10)) = 1/10 exactly.
ell = mp.log(mp.pi)
tau = 1j * ell / 2
qB = mp.exp(2j * mp.pi * tau)
print("B |exp(2 pi i tau) - pi^-pi| =", mp.nstr(abs(qB - mp.pi ** (-mp.pi)), 5))
q10 = t10 ** (-tet(t10, 3))
print("B |t_10^(-tet3 t_10) - 1/10| =", mp.nstr(abs(q10 - mp.mpf(1) / 10), 5))
# coupled point in the q-chart: q = -1 at tau = 1/2 (|q| = 1, a cusp)
print("B exp(2 pi i * 1/2) =", mp.nstr(mp.exp(2j * mp.pi * mp.mpf(1) / 2), 10))

# Check C: chart y = e^{ix}, y = -1 + h. Taylor coefficients in h of x, log x, x^x
# around h = 0 (x = pi). Root test should approach 1 (singularity y = 0, h = 1).
M = 120
def mul(a, b):
    return [mp.fsum(a[j] * b[n - j] for j in range(n + 1)) for n in range(M)]
def deriv(a):
    return [(n + 1) * a[n + 1] for n in range(M - 1)] + [mp.mpc(0)]
def integ(a, c0):
    return [c0] + [a[n - 1] / n for n in range(1, M)]
def inv(a):
    b = [mp.mpc(0)] * M
    b[0] = 1 / a[0]
    for n in range(1, M):
        b[n] = -mp.fsum(a[j] * b[n - j] for j in range(1, n + 1)) / a[0]
    return b
def slog(a):
    return integ(mul(deriv(a), inv(a))[:M - 1] + [mp.mpc(0)], mp.log(a[0]))
def sexp(a):
    e = [mp.mpc(0)] * M
    e[0] = mp.exp(a[0])
    da = deriv(a)
    for n in range(1, M):
        e[n] = mp.fsum(da[j] * e[n - 1 - j] for j in range(n)) / n
    return e

x = [mp.mpc(mp.pi)] + [1j / mp.mpf(n) for n in range(1, M)]
lx = slog(x)
f2 = sexp(mul(x, lx))
print("C x(0) =", mp.nstr(x[0], 12), " f2(0) =", mp.nstr(f2[0], 15), " (pi^pi =", mp.nstr(mp.pi ** mp.pi, 15), ")")
for n in (10, 20, 40, 60, 80, 100, 119):
    print(f"C n={n:3d}  |c_n(x^x)|^(1/n) = {mp.nstr(abs(f2[n]) ** (mp.mpf(1) / n), 8)}   |c_n(log x)|^(1/n) = {mp.nstr(abs(lx[n]) ** (mp.mpf(1) / n), 8)}")
