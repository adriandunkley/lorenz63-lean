"""Independent symbolic check of every algebraic identity used in the Lean development.

This script does not use Lean. It re-derives the identities with SymPy so that the
formal statements can be compared against an independent computer algebra system.

Run:  python3 validation/symbolic_check.py
"""
import sympy as sp

x, y, z, s, r, b, l, lam = sp.symbols("x y z sigma rho beta l lambda", real=True)

# Lorenz vector field
F = sp.Matrix([s * (y - x), x * (r - z) - y, x * y - b * z])
checks = []


def check(name, expr):
    ok = sp.simplify(expr) == 0
    checks.append((name, ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}")


# 1. Lie derivative of V = x^2 + y^2 + (z - rho - sigma)^2  (Lean: lieV_eq)
V = x**2 + y**2 + (z - r - s) ** 2
lieV = sum(sp.diff(V, v) * f for v, f in zip((x, y, z), F))
check("lieV_eq", lieV - (-2 * s * x**2 - 2 * y**2 - 2 * b * z**2 + 2 * b * (r + s) * z))

# 2. Exact dissipation identity (Lean: lieV_identity)
C = b**2 * (r + s) ** 2 / (4 * l * (b - l))
zl = (b - 2 * l) * (r + s) / (2 * (b - l))
rhs = -2 * (s - l) * x**2 - 2 * (1 - l) * y**2 - 2 * (b - l) * (z - zl) ** 2
check("lieV_identity", lieV + 2 * l * (V - C) - rhs)

# 3. Optimality witness for l = 1 (Lean: exists_lieV_eq_zero_of_V_eq)
m = r + s
zs = (b - 2) * m / (2 * (b - 1))
y2 = b * zs * (m - zs)  # y^2 at the witness, x = 0, z = zs
V_w = y2 + (zs - m) ** 2
lie_w = -2 * y2 - 2 * b * zs**2 + 2 * b * m * zs
check("witness: V = C_1", V_w - C.subs(l, 1))
check("witness: lieV = 0", lie_w)

# 4. Energy E = x^2/sigma + y^2 + z^2 (Lean: hasDerivWithinAt_energy)
E = x**2 / s + y**2 + z**2
lieE = sum(sp.diff(E, v) * f for v, f in zip((x, y, z), F))
check("energy derivative", lieE - (-2 * x**2 + 2 * (1 + r) * x * y - 2 * y**2 - 2 * b * z**2))

# 5. Parabolic quantity Q = z - x^2/(2 sigma) (Lean: parabola_le_of_solvesOn)
Q = z - x**2 / (2 * s)
lieQ = sum(sp.diff(Q, v) * f for v, f in zip((x, y, z), F))
check("parabola derivative", lieQ - (-b * Q + (1 - b / (2 * s)) * x**2))

# 6. Jacobian, trace and characteristic determinants (Lean: Linearization)
J = F.jacobian([x, y, z])
check("trace_jacobian", J.trace() + (s + 1 + b))
charpoly = (lam * sp.eye(3) - J).det()
check(
    "charDet_eq",
    charpoly - ((lam + s) * ((lam + 1) * (lam + b) + x**2) + s * (-(r - z) * (lam + b) + x * y)),
)
check(
    "charDet_zero",
    charpoly.subs({x: 0, y: 0, z: 0}) - (lam + b) * (lam**2 + (s + 1) * lam + s * (1 - r)),
)
q = sp.symbols("q", positive=True)  # q = sqrt(beta (rho - 1))
cubic = lam**3 + (s + b + 1) * lam**2 + b * (s + r) * lam + 2 * s * b * (r - 1)
at_C = charpoly.subs({x: q, y: q, z: r - 1})
check("charDet_eqPlus", sp.expand(at_C - cubic).subs(q**2, b * (r - 1)))
at_Cm = charpoly.subs({x: -q, y: -q, z: r - 1})
check("charDet_eqMinus", sp.expand(at_Cm - cubic).subs(q**2, b * (r - 1)))

# 7. Hopf threshold (Lean: cubic_hopf, hopfThreshold_classical)
rH = s * (s + b + 3) / (s - b - 1)
check("cubic_hopf", cubic.subs(r, rH) - (lam + (s + b + 1)) * (lam**2 + b * (s + rH)))
check("hopfThreshold_classical", rH.subs({s: 10, b: sp.Rational(8, 3)}) - sp.Rational(470, 19))
check(
    "absorbingLevel_classical",
    C.subs({s: 10, r: 28, b: sp.Rational(8, 3), l: 1}) - sp.Rational(23104, 15),
)

# 8. Routh-Hurwitz reduction used in re_neg_of_cubic_root / exists_re_pos_cubic_root
a, w, a2, a1, a0 = sp.symbols("a w a2 a1 a0", real=True)
P = sp.expand((a + sp.I * w) ** 3 + a2 * (a + sp.I * w) ** 2 + a1 * (a + sp.I * w) + a0)
re_P, im_P = sp.re(P), sp.im(P)
check("cubic: imaginary part", im_P - w * (3 * a**2 - w**2 + 2 * a2 * a + a1))
g = 8 * a**3 + 8 * a2 * a**2 + 2 * (a2**2 + a1) * a + (a2 * a1 - a0)
check("cubic: real part on w^2 = 3a^2 + 2 a2 a + a1", re_P.subs(w**2, 3 * a**2 + 2 * a2 * a + a1) + g)

# 9. Exact Taylor expansion of the field (Lean: field_add)
h1, h2, h3 = sp.symbols("h1 h2 h3", real=True)
h = sp.Matrix([h1, h2, h3])
F_shift = F.subs({x: x + h1, y: y + h2, z: z + h3}, simultaneous=True)
check("field_add", sp.expand(F_shift - F - J * h - sp.Matrix([0, -h1 * h3, h1 * h2])).norm())

n_fail = sum(1 for _, ok in checks if not ok)
print(f"\n{len(checks) - n_fail}/{len(checks)} symbolic checks passed")
raise SystemExit(1 if n_fail else 0)
