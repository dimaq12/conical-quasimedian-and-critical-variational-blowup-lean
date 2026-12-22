"""Numerical checks for the paper; nothing in the proofs depends on them.

Usage: python3 scripts/verify_conical_quasimedian_and_critical_equation.py
Writes conical_quasimedian_and_critical_equation_verification.json next to this file and exits with
status 1 if a check fails.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
checks = {}


def record(name, ok, **data):
    checks[name] = {"pass": bool(ok), **data}


# --- cones -----------------------------------------------------------------------------------------
def best_vertex(pts, mass, alpha):
    """The largest value of the smallest mass of the three closed cones, over all relevant vertices."""
    u = np.exp(1j * (alpha + 2 * np.pi * np.arange(3) / 3))
    cand = list(pts)
    for i, p in enumerate(pts):
        for j, q in enumerate(pts):
            for a in range(3):
                for b in range(3):
                    if a != b:
                        # p + s u_a = q + t u_b
                        M = np.array([[u[a].real, -u[b].real], [u[a].imag, -u[b].imag]])
                        s = np.linalg.solve(M, [(q - p).real, (q - p).imag])[0]
                        cand.append(p + s * u[a])
    m = np.array(cand)[:, None]
    d = pts[None, :] - m
    masses = [((np.conj(uj) * d).real >= abs(d) / 2 - 1e-9) @ mass for uj in u]
    return float(np.max(np.min(masses, axis=0)))


best = []
for trial in range(40):
    n = int(rng.integers(1, 12))
    pts = rng.normal(size=n) + 1j * rng.normal(size=n)
    if trial % 4 == 1:
        pts = 1j * pts.imag
    mass = rng.dirichlet(np.ones(n))
    best.append(best_vertex(pts, mass, rng.uniform(0, 2 * np.pi)))
record("cones_one_third", min(best) >= 1 / 3 - 1e-12, smallest=min(best), measures=len(best))
n = 25
pts = rng.normal(size=n) + 1j * rng.normal(size=n)
b = best_vertex(pts, np.ones(n) / n, 0.3)
record("cones_not_more_than_about_one_third", 1 / 3 <= b <= 1 / 3 + 3 / n, value=b, atoms=n)

# --- the test function -------------------------------------------------------------------------------
worst_id, worst_taylor = 0.0, math.inf
for _ in range(20000):
    mu, x = rng.uniform(0, 4), math.exp(rng.uniform(-2, 2))
    E = math.exp(-mu * x)
    U = E / x**2
    U1 = -(2 / x**3 + mu / x**2) * E
    U2 = (6 / x**4 + 4 * mu / x**3 + mu**2 / x**2) * E
    U3 = -(24 / x**5 + 18 * mu / x**4 + 6 * mu**2 / x**3 + mu**3 / x**2) * E
    worst_id = max(worst_id, abs(U2 + 3 / x * U1 - mu**2 * U - mu / x**3 * E) / U2)
    y = x * math.exp(rng.uniform(-5, 2))
    D = y - x
    low = U + U1 * D + U2 * D**2 / 2 + (U3 * D**3 / 6 if D > 0 else 0)
    worst_taylor = min(worst_taylor, (math.exp(-mu * y) / y**2 - low) / U)
record("generator_identity", worst_id < 1e-12, relative_error=worst_id)
record("taylor_lower_bound", worst_taylor > -1e-9, smallest_margin=worst_taylor)

# --- the reciprocal square of a normal vector in dimension four ----------------------------------------
N = 4_000_000
worst = 0.0
for a, S in ((1.0, 0.5), (1.0, math.e - 1), (2.0, 1.0)):
    v = math.sqrt(S) * rng.normal(size=(N, 4))
    v[:, 0] += a
    h = 1 / (v**2).sum(axis=1)
    exact = (1 - math.exp(-a * a / (2 * S))) / a**2
    worst = max(worst, abs(h.mean() - exact) / exact)
record("gaussian_reciprocal_square", worst < 0.01, relative_error=worst)

# --- the equation dx = (3/x - x) dt - sqrt(2) dW, T = 1/2, x_0 = 1 ---------------------------------------
# implicit Euler scheme, which keeps x > 0
paths, steps, T = 200_000, 2000, 0.5
dt = T / steps
x = np.ones(paths)
low = x.copy()
for _ in range(steps):
    c = x + math.sqrt(2 * dt) * rng.normal(size=paths)
    x = (c + np.sqrt(c * c + 12 * dt * (1 + dt))) / (2 * (1 + dt))
    np.minimum(low, x, out=low)
second = float((x**-2.0).mean())
exact = math.exp(2 * T) * (1 - math.exp(-1 / (2 * (math.exp(2 * T) - 1))))
record("second_moment_at_time_T", abs(second - exact) / exact < 0.03, scheme=second, formula=exact)
sup = low**-2.0
tail = {str(lam): float(lam * (sup >= lam).mean()) for lam in (4, 8, 16, 32)}
bound = math.exp(-1 / (2 * (math.exp(2 * T) - 1)))
record("tail_of_the_supremum", min(tail.values()) >= 0.9 * bound, lambda_times_tail=tail, lower_bound=bound)

ok = all(c["pass"] for c in checks.values())
out = Path(__file__).with_name("conical_quasimedian_and_critical_equation_verification.json")
out.write_text(json.dumps({"all_pass": ok, "checks": checks}, indent=2) + "\n")
for k, c in checks.items():
    print("pass" if c["pass"] else "FAIL", k)
sys.exit(0 if ok else 1)
