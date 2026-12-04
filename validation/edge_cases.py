"""Finite-grid consistency checks at parameter cases absent from the seeded run.

These checks supplement the Lean proofs. They do not prove an inequality between
grid points or turn the ODE solver's tolerances into a global error bound.
"""
import json
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

CASES = [
    ("negative_rho", 0.25, -20.0, 0.1, [1.0, -2.0, 3.0]),
    ("zero_shift", 10.0, -10.0, 8 / 3, [1.0, 2.0, -3.0]),
    ("small_positive_parameters", 0.05, -3.0, 0.01, [2.0, -1.0, 1.0]),
    ("rho_one", 10.0, 1.0, 8 / 3, [2.0, -1.0, -4.0]),
    ("parabolic_boundary_beta", 2.0, 8.0, 4.0, [1.0, 2.0, -1.0]),
    ("beta_two", 1.0, 2.0, 2.0, [0.0, -2.0, 1.0]),
    ("sigma_equals_beta_plus_one", 3.0, 28.0, 2.0, [2.0, 1.0, 0.0]),
    ("sigma_below_beta_plus_one", 1.0, 28.0, 2.0, [1.0, 2.0, 3.0]),
    ("negative_axis", 10.0, 28.0, 8 / 3, [0.0, 0.0, -1.0]),
    ("zero_initial_state", 10.0, 28.0, 8 / 3, [0.0, 0.0, 0.0]),
    ("beta_below_one", 2.0, 5.0, 0.2, [-3.0, 2.0, -1.0]),
    ("sigma_below_one", 0.1, 28.0, 3.0, [1.0, -1.0, -2.0]),
]
TOL = 1e-6
rows = []
for name, sigma, rho, beta, initial in CASES:
    def field(_time, u):
        x, y, z = u
        return [sigma * (y - x), x * (rho - z) - y, x * y - beta * z]

    time = np.linspace(0, 6, 3001)
    sol = solve_ivp(field, (0, 6), initial, t_eval=time, method="DOP853",
                    rtol=1e-10, atol=1e-12)
    assert sol.success, (name, sol.message)
    x, y, z = sol.y
    rate = min(1.0, sigma, beta / 2)
    level = beta**2 * (rho + sigma)**2 / (4 * rate * (beta - rate))
    value = x**2 + y**2 + (z - rho - sigma)**2
    upper = level + (value[0] - level) * np.exp(-2 * rate * time)
    v_residual = float(np.max((value - upper) / (1 + abs(value) + abs(upper))))
    row = {"name": name, "sigma": sigma, "rho": rho, "beta": beta,
           "initial": initial, "rate": rate, "V_relative_residual": v_residual}
    assert np.isfinite(v_residual) and v_residual <= TOL, row
    if beta <= 2 * sigma:
        q = z - x**2 / (2 * sigma)
        lower = q[0] * np.exp(-beta * time)
        residual = float(np.max((lower - q) / (1 + abs(lower) + abs(q))))
        row["parabola_relative_residual"] = residual
        assert np.isfinite(residual) and residual <= TOL, row
    if rho >= -1:
        energy = x**2 / sigma + y**2 + z**2
        if energy[0] > 0:
            mask = energy > 1e-14
            mu = min(sigma * (1 - rho), 1 - rho, 2 * beta)
            residual = float(np.max(np.log(energy[mask]) - np.log(energy[0]) + mu * time[mask]))
            row["energy_log_residual"] = residual
            assert np.isfinite(residual) and residual <= TOL, row
        else:
            assert np.max(energy) == 0, row
            row["zero_equilibrium_preserved"] = True
    if name == "negative_axis":
        assert np.all(z < 0) and np.all(x == 0) and np.all(y == 0), row
        row["negative_axis_remains_negative_on_grid"] = True
    if sigma <= beta + 1 and rho > 1:
        q = np.sqrt(beta * (rho - 1))
        matrix = [[-sigma, sigma, 0], [1, -1, -q], [q, q, -beta]]
        leading = float(np.max(np.linalg.eigvals(matrix).real))
        row["leading_eigenvalue_real_part"] = leading
        assert leading < 0, row
    rows.append(row)

result = {"n_cases": len(rows), "t_end": 6, "n_grid": 3001,
          "comparison_tolerance": TOL, "all_checks_passed": True, "cases": rows}
destination = Path(__file__).with_name("edge-results.json")
destination.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
