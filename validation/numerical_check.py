"""Numerical consistency checks for selected Lorenz63 conclusions.

The Lean proofs are exact; this script is a separate sanity test. It integrates the Lorenz
system for randomly drawn parameters and initial states and measures, along each computed
trajectory, residuals for the dissipation, parabolic and energy inequalities.
A residual above the separate comparison threshold indicates a failed consistency
check. Solver tolerances alone do not bound global integration error. It also writes the two figures used in the paper.

Run:  python3 validation/numerical_check.py
Outputs: validation/results.json, paper/figures/fig_bound.pdf, paper/figures/fig_localization.pdf
"""
import json
import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp

# ---------------------------------------------------------------- adjustable parameters
SEED = 1963            # random seed
N_TRAJ = 400           # number of random (parameters, initial state) samples
T_END = 20.0           # integration horizon
N_GRID = 4001          # output grid per trajectory
RTOL, ATOL = 1e-10, 1e-12
REL_TOL = 1e-6         # threshold for scaled V and parabolic residuals
ENERGY_LOG_TOL = 1e-6  # threshold for the unscaled log-energy residual
ENERGY_NOISE_FLOOR = 1e-14
ROOT = pathlib.Path(__file__).resolve().parent.parent
# --------------------------------------------------------------------------------------

BLUE, ORANGE, AQUA, INK, MUTED = "#257de0", "#f47230", "#00b894", "#1f1f1f", "#6f6f6f"


def field(t, u, s, r, b):
    x, y, z = u
    return [s * (y - x), x * (r - z) - y, x * y - b * z]


def integrate(u0, s, r, b, t_end=T_END, n=N_GRID):
    t = np.linspace(0.0, t_end, n)
    sol = solve_ivp(field, (0.0, t_end), u0, args=(s, r, b), method="DOP853",
                    t_eval=t, rtol=RTOL, atol=ATOL)
    assert sol.success
    return t, sol.y


def absorbing_level(s, r, b, l):
    return b**2 * (r + s) ** 2 / (4 * l * (b - l))


def rel_violation(lhs, rhs):
    """Largest value of (lhs - rhs) / scale; a theorem lhs <= rhs predicts <= 0."""
    scale = 1.0 + np.abs(lhs) + np.abs(rhs)
    return float(np.max((lhs - rhs) / scale))


rng = np.random.default_rng(SEED)
worst = {"V_bound": -np.inf, "parabola": -np.inf, "energy": -np.inf}
counts = {"V_bound": 0, "parabola": 0, "energy": 0, "energy_decay_regime": 0}

for k in range(N_TRAJ):
    s = float(rng.uniform(0.2, 20.0))
    b = float(rng.uniform(0.2, 6.0))
    r = float(rng.uniform(-1.0, 60.0)) if k % 4 else float(rng.uniform(-1.0, 1.0))
    u0 = rng.uniform(-60.0, 60.0, size=3)
    t, (x, y, z) = integrate(u0, s, r, b)

    # Theorem V_le_of_solvesOn, for several admissible rates l
    V = x**2 + y**2 + (z - r - s) ** 2
    l_max = min(1.0, s)
    for frac in (0.25, 0.5, 0.75, 1.0):
        l = frac * l_max
        if l >= b:
            l = 0.5 * min(l_max, b)
        C = absorbing_level(s, r, b, l)
        bound = C + (V[0] - C) * np.exp(-2 * l * t)
        worst["V_bound"] = max(worst["V_bound"], rel_violation(V, bound))
        counts["V_bound"] += 1

    # Theorem parabola_le_of_solvesOn (needs beta <= 2 sigma)
    if b <= 2 * s:
        Q = z - x**2 / (2 * s)
        worst["parabola"] = max(worst["parabola"], rel_violation(Q[0] * np.exp(-b * t), Q))
        counts["parabola"] += 1

    # Theorem energy_le_of_solvesOn (needs rho >= -1; decay when rho < 1).
    # Tested in the log domain, log E(t) <= log E(0) - mu t, so that large |mu| cannot
    # overflow; points where E has fallen to the integrator's noise floor are skipped.
    if -1.0 <= r:
        E = x**2 / s + y**2 + z**2
        mu = min(s * (1 - r), 1 - r, 2 * b)
        mask = E > ENERGY_NOISE_FLOOR
        viol = float(np.max(np.log(E[mask]) - (np.log(E[0]) - mu * t[mask])))
        worst["energy"] = max(worst["energy"], viol)
        counts["energy"] += 1
        counts["energy_decay_regime"] += int(r < 1.0)

# ------------------------------------------------------------ linear stability thresholds
def jac(u, s, r, b):
    x, y, z = u
    return np.array([[-s, s, 0.0], [r - z, -1.0, -x], [y, x, -b]])


def max_re_at_C(s, r, b):
    q = np.sqrt(b * (r - 1))
    return float(np.max(np.linalg.eigvals(jac((q, q, r - 1), s, r, b)).real))


hopf = []
for _ in range(200):
    b = float(rng.uniform(0.2, 6.0))
    s = float(rng.uniform(b + 1.2, b + 30.0))
    rH = s * (s + b + 3) / (s - b - 1)
    hopf.append((max_re_at_C(s, 0.99 * rH, b) < 0, abs(max_re_at_C(s, rH, b)) < 1e-9,
                 max_re_at_C(s, 1.01 * rH, b) > 0))
hopf = np.array(hopf)

s, r, b = 10.0, 28.0, 8.0 / 3.0
rH_classical = s * (s + b + 3) / (s - b - 1)
origin_ok = all(
    (np.max(np.linalg.eigvals(jac((0, 0, 0), ss, rr, bb)).real) < 0) == (rr < 1)
    for ss, rr, bb in zip(rng.uniform(0.2, 20, 200), rng.uniform(-1, 3, 200), rng.uniform(0.2, 6, 200))
)

results = {
    "seed": SEED, "n_trajectories": N_TRAJ, "t_end": T_END, "n_grid": N_GRID,
    "rtol": RTOL, "atol": ATOL, "comparison_tolerance": REL_TOL,
    "energy_log_tolerance": ENERGY_LOG_TOL, "energy_noise_floor": ENERGY_NOISE_FLOOR,
    "inequalities_tested": counts,
    "largest_relative_violation": {k: worst[k] for k in ("V_bound", "parabola")},
    "largest_log_energy_violation": worst["energy"],
    "all_inequalities_hold_within_tolerance": bool(
        worst["V_bound"] <= REL_TOL and worst["parabola"] <= REL_TOL
        and worst["energy"] <= ENERGY_LOG_TOL),
    "hopf_samples": int(len(hopf)),
    "hopf_stable_below": int(hopf[:, 0].sum()),
    "hopf_imaginary_at_threshold": int(hopf[:, 1].sum()),
    "hopf_unstable_above": int(hopf[:, 2].sum()),
    "origin_stable_iff_rho_lt_1": bool(origin_ok),
    "classical_hopf_threshold": rH_classical,
    "classical_hopf_threshold_minus_470_over_19": rH_classical - 470.0 / 19.0,
    "classical_max_re_eigenvalue_at_C_plus": max_re_at_C(s, r, b),
    "classical_absorbing_level": absorbing_level(s, r, b, 1.0),
    "classical_absorbing_radius": float(np.sqrt(absorbing_level(s, r, b, 1.0))),
}
results["all_checks_passed"] = bool(
    results["all_inequalities_hold_within_tolerance"] and hopf.all() and origin_ok)
(ROOT / "validation" / "results.json").write_text(json.dumps(results, indent=2))
print(json.dumps(results, indent=2))
if not results["all_checks_passed"]:
    raise SystemExit("Numerical consistency check failed; see validation/results.json")

# ------------------------------------------------------------------------------- figures
plt.rcParams.update({
    "font.size": 9, "axes.edgecolor": MUTED, "axes.labelcolor": INK, "text.color": INK,
    "xtick.color": MUTED, "ytick.color": MUTED, "axes.spines.top": False,
    "axes.spines.right": False, "axes.grid": True, "grid.color": "#e6e6e6",
    "grid.linewidth": 0.6, "pdf.fonttype": 42,
})
figdir = ROOT / "paper" / "figures"
figdir.mkdir(parents=True, exist_ok=True)
C1 = absorbing_level(s, r, b, 1.0)

# Figure 1: V along a trajectory against the proved bound (classical parameters)
t, (x, y, z) = integrate(np.array([60.0, -80.0, 150.0]), s, r, b, t_end=8.0, n=4001)
V = x**2 + y**2 + (z - r - s) ** 2
bound = C1 + (V[0] - C1) * np.exp(-2 * t)
fig, ax = plt.subplots(figsize=(5.6, 3.6))
ax.plot(t, bound, color=ORANGE, lw=2, ls=(0, (5, 2)), label=r"Proved bound $C_1+(V_0-C_1)e^{-2t}$")
ax.plot(t, V, color=BLUE, lw=2, label=r"Computed $V(\gamma(t))$")
ax.axhline(C1, color=MUTED, lw=1, ls=":")
ax.text(7.95, C1 * 1.12, r"$C_1 = 23104/15$", ha="right", va="bottom", color=INK, fontsize=8)
ax.set_yscale("log")
ax.set_xlabel("time $t$")
ax.set_ylabel(r"$V = x^2 + y^2 + (z-38)^2$")
ax.set_xlim(0, 8)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2, frameon=False)
fig.savefig(figdir / "fig_bound.pdf", bbox_inches="tight")
fig.savefig(figdir / "fig_bound.png", dpi=200, bbox_inches="tight")
plt.close(fig)

# Figure 2: localization of the attractor in the (x, z) plane (classical parameters)
t, (x, y, z) = integrate(np.array([1.0, 1.0, 1.0]), s, r, b, t_end=80.0, n=40001)
keep = t > 5.0
th = np.linspace(0, 2 * np.pi, 600)
R = np.sqrt(C1)
xs = np.linspace(-R, R, 400)
fig, ax = plt.subplots(figsize=(5.0, 4.6))
ax.plot(R * np.cos(th), 38 + R * np.sin(th), color=ORANGE, lw=2, ls=(0, (5, 2)),
        label=r"Projected limiting bound $V \leq C_1$")
ax.plot(xs, xs**2 / (2 * s), color=AQUA, lw=2, ls=(0, (1, 1.5)),
        label=r"Parabolic cylinder $z = x^2/(2\sigma)$")
ax.plot(x[keep], z[keep], color=BLUE, lw=0.5, label="Computed trajectory")
ax.set_aspect("equal")
ax.set_xlim(-45, 45)
ax.set_ylim(-5, 80)
ax.set_xlabel("$x$")
ax.set_ylabel("$z$")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.14), ncol=1, frameon=False)
fig.savefig(figdir / "fig_localization.pdf", bbox_inches="tight")
fig.savefig(figdir / "fig_localization.png", dpi=200, bbox_inches="tight")
plt.close(fig)
print("figures written to", figdir)
