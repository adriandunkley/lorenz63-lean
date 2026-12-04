# lorenz63-lean

Machine-checked proofs, in Lean 4 with Mathlib, of the analytic core of Lorenz's 1963 paper
"Deterministic Nonperiodic Flow".

For the Lorenz system

    x' = σ (y - x),   y' = x (ρ - z) - y,   z' = x y - β z

with `σ, β > 0` and any real `ρ`, the development proves that every initial state has a
unique solution for all forward time and an explicit exponential bound on every trajectory.
Every strictly larger sublevel set absorbs bounded initial sets in finite time. For `ρ > 1`
and `σ > β + 1`, the convective equilibria lose linear stability at
`ρ_H = σ (σ + β + 3) / (σ - β - 1)`, which is `470/19` for Lorenz's parameter values.

There are 108 theorems in 1,756 lines. Nothing is left unproved (`sorry` does not occur),
no axiom is added, and every result depends only on Lean's three standard axioms.

Paper: [`paper/main.pdf`](paper/main.pdf) (source in `paper/main.tex`).

## Main theorem

```lean
theorem lorenz_wellposed_dissipative (hσ : 0 < p.σ) (hβ : 0 < p.β) (u₀ : State) :
    ∃ γ : ℝ → State, γ 0 = u₀ ∧ (∀ t, 0 ≤ t → HasDerivAt γ (field p (γ t)) t) ∧
      (∀ γ' : ℝ → State, IsForwardSolution p γ' → γ' 0 = u₀ → EqOn γ' γ (Ici 0)) ∧
      ∀ l : ℝ, 0 < l → l ≤ 1 → l ≤ p.σ → l < p.β → ∀ t, 0 ≤ t →
        V p (γ t) ≤
          absorbingLevel p l + (V p u₀ - absorbingLevel p l) * Real.exp (-(2 * l) * t)
```

Here `V (x, y, z) = x² + y² + (z - ρ - σ)²` and
`absorbingLevel p l = β² (ρ + σ)² / (4 l (β - l))`.

At `σ = 10`, `ρ = 28`, `β = 8/3` (`lorenz_classical`):

    x² + y² + (z - 38)² ≤ 23104/15 + (x₀² + y₀² + (z₀ - 38)² - 23104/15) e^(-2t)

## What is proved

| Result | Lean name | File |
|---|---|---|
| Global existence in forward time | `exists_forward_solution` | `Existence` |
| Uniqueness on `[0, T]` and on `[0, ∞)` | `SolvesOn.eqOn`, `IsForwardSolution.eqOn` | `Existence` |
| Semiflow: `Φ₀ = id`, `Φ_{s+t} = Φ_s ∘ Φ_t` | `flow_zero`, `flow_add` | `Existence` |
| Continuous dependence on the initial state | `exists_dist_flow_le` | `Existence` |
| Main theorem | `lorenz_wellposed_dissipative`, `lorenz_classical` | `Existence` |
| Uniform local existence implies global existence, on any Banach space | `exists_global_of_uniform` | `Existence` |
| Exact dissipation identity | `lieV_identity` | `Basic` |
| `∇V · F ≤ -2l (V - C_l)` | `lieV_le` | `Basic` |
| The constant `C_1` cannot be lowered (`β ≥ 2`) | `exists_lieV_eq_zero_of_V_eq`, `not_forall_lieV_le_of_lt` | `Basic` |
| Exponential estimate along solutions | `V_le_of_solvesOn` | `Dissipative` |
| Forward invariance of `V ≤ c`, `c ≥ C_l` | `V_le_of_le` | `Dissipative` |
| Absorbing ball with a uniform entry time | `exists_absorbing_time` | `Dissipative` |
| Parabolic bound `z ≥ x² / (2σ)` for `β ≤ 2σ` | `parabola_le_of_solvesOn`, `parabola_invariant`, `eventually_neg_le_z` | `Dissipative` |
| Decay of `x²/σ + y² + z²` for `ρ ≥ -1`; convergence to the origin for `ρ < 1` | `energy_le_of_solvesOn`, `IsForwardSolution.tendsto_zero` | `Stability` |
| Classification of equilibria | `field_eq_zero_iff` | `Equilibria` |
| Symmetry `(x, y, z) ↦ (-x, -y, z)` and solutions on the `z`-axis | `field_reflect`, `IsForwardSolution.reflect`, `isForwardSolution_axis` | `Equilibria` |
| Jacobian is the Fréchet derivative; exact Taylor expansion | `hasFDerivAt_field`, `field_add` | `Linearization` |
| Divergence `-(σ + 1 + β)` | `trace_jacobian` | `Linearization` |
| Origin: stable for `ρ < 1`, positive eigenvalue for `ρ > 1` | `re_neg_of_charDet_zero_eq_zero`, `exists_pos_eigenvalue_zero` | `Linearization` |
| Characteristic cubic at `C±` | `charDet_eqPlus`, `charDet_eqMinus` | `Linearization` |
| `C±` linearly stable below `ρ_H` | `re_neg_of_charDet_eqPlus_eq_zero`, `routhHurwitz_iff_lt_hopfThreshold` | `Linearization` |
| Purely imaginary pair at `ρ_H` | `exists_imaginary_eigenvalue_hopf` | `Linearization` |
| Unstable eigenvalue above `ρ_H` | `exists_re_pos_eigenvalue_eqPlus`, `hopfThreshold_lt_iff` | `Linearization` |
| `ρ_H = 470/19` at Lorenz's values; instability at `ρ = 28` | `hopfThreshold_classical`, `exists_re_pos_eigenvalue_classical` | `Linearization` |
| Routh–Hurwitz for a real cubic, both directions | `re_neg_of_cubic_root`, `exists_re_pos_cubic_root` | `Linearization` |

All names live in the namespace `Lorenz63`.

## What is not proved

Nothing here concerns chaos or the existence of the strange attractor (Tucker, 2002). Global existence and dissipation include `ρ = 1`; nonlinear long-time stability at that
value is outside the formalized stability result. The stability statements for `C±` are linear. See Section 6 of
the paper.

## Build and check

Requires [elan](https://github.com/leanprover/elan). The Lean version and the Mathlib
revision are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the proofs and runs the axiom audit
```

`lake build` also compiles `Audit.lean`. That file asks Lean which axioms 60 theorems depend
on, and the build fails unless each answer is exactly
`[propext, Classical.choice, Quot.sound]`.

To re-verify the compiled proofs with the kernel alone, one module at a time:

```bash
for m in Basic Comparison Dissipative Stability Equilibria Linearization Existence; do
  lake env leanchecker Lorenz63.$m
done
```

## Independent tests

These do not use Lean. They exist to catch a theorem whose statement is not the intended one.

```bash
pip install -r validation/requirements-lock.txt
python validation/symbolic_check.py    # 17 identities re-derived with SymPy
python validation/numerical_check.py   # 400 random trajectories; fails if a check fails
python validation/edge_cases.py        # negative rho and limiting parameter cases
```

`validation/results.json` holds the seeded-run output. The numerical comparison threshold
is `1e-6`, separate from the solver tolerances. Energy residuals are measured in logarithms.
See [`review/README.md`](review/README.md) for the executed checks, scientific corrections
and the before-and-after editorial audit. The original v5 package remains in Git history.

## Layout

```
Lorenz63/Basic.lean          definitions and the dissipation identity
Lorenz63/Comparison.lean     scalar comparison lemma
Lorenz63/Dissipative.lean    estimates along solutions, absorbing ball, parabolic bound
Lorenz63/Stability.lean      the rest state below the onset of convection
Lorenz63/Equilibria.lean     equilibria, symmetry, invariant axis
Lorenz63/Linearization.lean  Jacobian, eigenvalues, the threshold 470/19
Lorenz63/Existence.lean      global existence, uniqueness, semiflow, main theorem
Audit.lean                   axiom audit
validation/                  SymPy and SciPy tests
paper/                       LaTeX source, figures and PDF
```

## Use of AI

Claude (Anthropic, model Claude Fable 5.2) was used in this work as a coding assistant,
including for the Lean proofs and the validation scripts, and as a collaborator on the
development of the proofs. Correctness of the theorems does not depend on the AI system: every
proof is checked by the Lean kernel, and the checks above can be rerun by anyone.
ChatGPT (OpenAI) assisted with the subsequent review, reproducibility checks and exposition.
Adrian Dunkley is the sole named author and the repository's maintainer.

## Citation

See `CITATION.cff`.

## Licence

Apache 2.0. See `LICENSE`.
