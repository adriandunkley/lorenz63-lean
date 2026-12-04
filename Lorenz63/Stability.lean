/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Lorenz63.Dissipative

/-!
# Global exponential stability of the rest state for `ρ < 1`

Below the onset of convection (`ρ < 1`) every solution of the Lorenz system converges to the
origin. The proof uses the quadratic form `E = x² / σ + y² + z²`, which satisfies
`E' ≤ -μ E` with the explicit rate `μ = min (σ (1 - ρ)) (1 - ρ) (2 β)`.

## Main results

* `Lorenz63.energy_le_of_solvesOn`: `E (γ t) ≤ E (γ 0) e^{-μ t}` for `σ > 0`, `ρ ≥ -1`.
* `Lorenz63.IsForwardSolution.tendsto_zero`: for `σ, β > 0` and `-1 ≤ ρ < 1`, every forward
  solution tends to the origin.
-/

@[expose] public section

namespace Lorenz63

open Set Filter Topology

variable {p : Params}

/-- The quadratic form `E(x, y, z) = x² / σ + y² + z²`. -/
noncomputable def energy (p : Params) (u : State) : ℝ :=
  u.1 ^ 2 / p.σ + u.2.1 ^ 2 + u.2.2 ^ 2

/-- The decay rate `μ = min (σ (1 - ρ)) (1 - ρ) (2 β)` of `E` below the onset of convection. -/
noncomputable def originRate (p : Params) : ℝ :=
  min (min (p.σ * (1 - p.ρ)) (1 - p.ρ)) (2 * p.β)

theorem originRate_pos (hσ : 0 < p.σ) (hρ : p.ρ < 1) (hβ : 0 < p.β) : 0 < originRate p :=
  lt_min (lt_min (mul_pos hσ (by linarith)) (by linarith)) (by linarith)

theorem energy_nonneg (hσ : 0 < p.σ) (u : State) : 0 ≤ energy p u := by
  unfold energy; positivity

theorem continuous_energy : Continuous (energy p) := by
  unfold energy; fun_prop

/-- Along a solution, `E' = -2x² + 2(1 + ρ)xy - 2y² - 2βz²`. -/
theorem hasDerivWithinAt_energy {γ : ℝ → State} {s : Set ℝ} {t : ℝ} (hσ : p.σ ≠ 0)
    (h : HasDerivWithinAt γ (field p (γ t)) s t) :
    HasDerivWithinAt (fun τ => energy p (γ τ))
      (-2 * (γ t).1 ^ 2 + 2 * (1 + p.ρ) * (γ t).1 * (γ t).2.1 - 2 * (γ t).2.1 ^ 2
        - 2 * p.β * (γ t).2.2 ^ 2) s t := by
  obtain ⟨hx, hy, hz⟩ := hasDerivWithinAt_coords h
  have key := (((hx.pow 2).div_const p.σ).add (hy.pow 2)).add (hz.pow 2)
  refine HasDerivWithinAt.congr_deriv (f := fun τ => energy p (γ τ)) key ?_
  push_cast
  field_simp
  ring

/-- The differential inequality `E' ≤ -μ E`, valid for `σ > 0` and `ρ ≥ -1`. -/
theorem energy_deriv_le (hσ : 0 < p.σ) (hρ : -1 ≤ p.ρ) (u : State) :
    -2 * u.1 ^ 2 + 2 * (1 + p.ρ) * u.1 * u.2.1 - 2 * u.2.1 ^ 2 - 2 * p.β * u.2.2 ^ 2
      ≤ -(originRate p) * (energy p u - 0) := by
  have hμ1 : originRate p ≤ p.σ * (1 - p.ρ) := (min_le_left _ _).trans (min_le_left _ _)
  have hμ2 : originRate p ≤ 1 - p.ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ3 : originRate p ≤ 2 * p.β := min_le_right _ _
  have hX : 0 ≤ u.1 ^ 2 / p.σ := by positivity
  have hx : u.1 ^ 2 = p.σ * (u.1 ^ 2 / p.σ) := by field_simp
  have h1 : originRate p * (u.1 ^ 2 / p.σ) ≤ p.σ * (1 - p.ρ) * (u.1 ^ 2 / p.σ) :=
    mul_le_mul_of_nonneg_right hμ1 hX
  have h2 : originRate p * u.2.1 ^ 2 ≤ (1 - p.ρ) * u.2.1 ^ 2 :=
    mul_le_mul_of_nonneg_right hμ2 (sq_nonneg _)
  have h3 : originRate p * u.2.2 ^ 2 ≤ 2 * p.β * u.2.2 ^ 2 :=
    mul_le_mul_of_nonneg_right hμ3 (sq_nonneg _)
  have h4 : 0 ≤ (1 + p.ρ) * (u.1 - u.2.1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h5 : (1 - p.ρ) * u.1 ^ 2 = p.σ * (1 - p.ρ) * (u.1 ^ 2 / p.σ) := by
    field_simp
  unfold energy
  nlinarith

/-- **Exponential decay below the onset of convection.** For `σ > 0` and `ρ ≥ -1`, every
solution satisfies `E (γ t) ≤ E (γ 0) e^{-μ t}` with `μ = min (σ (1 - ρ)) (1 - ρ) (2 β)`.
The rate `μ` is positive exactly when `ρ < 1` and `β > 0`. -/
theorem energy_le_of_solvesOn {γ : ℝ → State} {T : ℝ} (hγ : SolvesOn p γ T)
    (hσ : 0 < p.σ) (hρ : -1 ≤ p.ρ) :
    ∀ t ∈ Icc 0 T, energy p (γ t) ≤ energy p (γ 0) * Real.exp (-(originRate p) * t) := by
  intro t ht
  have h := le_of_deriv_right_le (W := fun t => energy p (γ t))
    (W' := fun t => -2 * (γ t).1 ^ 2 + 2 * (1 + p.ρ) * (γ t).1 * (γ t).2.1
      - 2 * (γ t).2.1 ^ 2 - 2 * p.β * (γ t).2.2 ^ 2)
    (l := originRate p) (c := 0)
    (continuous_energy.comp_continuousOn hγ.continuousOn)
    (fun t ht => hasDerivWithinAt_energy hσ.ne' (hγ.hasDerivWithinAt t ht))
    (fun t _ => energy_deriv_le hσ hρ (γ t)) t ht
  simpa using h

/-- The norm on `ℝ × ℝ × ℝ` is controlled by `E`: `‖u‖ ≤ √((σ + 1) E(u))`. -/
theorem norm_le_sqrt_energy (hσ : 0 < p.σ) (u : State) :
    ‖u‖ ≤ Real.sqrt ((p.σ + 1) * energy p u) := by
  have hX : 0 ≤ u.1 ^ 2 / p.σ := by positivity
  have hx : u.1 ^ 2 = p.σ * (u.1 ^ 2 / p.σ) := by field_simp
  have hx' : u.1 ^ 2 ≤ (p.σ + 1) * energy p u := by
    unfold energy; nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2,
      mul_nonneg hσ.le (sq_nonneg u.2.1), mul_nonneg hσ.le (sq_nonneg u.2.2)]
  have hy' : u.2.1 ^ 2 ≤ (p.σ + 1) * energy p u := by
    unfold energy; nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2,
      mul_nonneg hσ.le (sq_nonneg u.2.1), mul_nonneg hσ.le (sq_nonneg u.2.2),
      mul_nonneg hσ.le hX]
  have hz' : u.2.2 ^ 2 ≤ (p.σ + 1) * energy p u := by
    unfold energy; nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2,
      mul_nonneg hσ.le (sq_nonneg u.2.1), mul_nonneg hσ.le (sq_nonneg u.2.2),
      mul_nonneg hσ.le hX]
  rw [norm_prod_le_iff, norm_prod_le_iff]
  simp only [Real.norm_eq_abs]
  exact ⟨Real.abs_le_sqrt hx', Real.abs_le_sqrt hy', Real.abs_le_sqrt hz'⟩

/-- **Global stability of the rest state.** For `σ, β > 0` and `-1 ≤ ρ < 1`, every forward
solution of the Lorenz system converges to the origin. -/
theorem IsForwardSolution.tendsto_zero {γ : ℝ → State} (hγ : IsForwardSolution p γ)
    (hσ : 0 < p.σ) (hβ : 0 < p.β) (hρ : -1 ≤ p.ρ) (hρ1 : p.ρ < 1) :
    Tendsto γ atTop (𝓝 0) := by
  have hμ := originRate_pos hσ hρ1 hβ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ =>
      Real.sqrt ((p.σ + 1) * (energy p (γ 0) * Real.exp (-(originRate p) * t))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(originRate p) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    have h2 := Real.tendsto_exp_atBot.comp h1
    have h3 := (h2.const_mul (energy p (γ 0))).const_mul (p.σ + 1)
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    simpa [Function.comp_def] using h4
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine (norm_le_sqrt_energy hσ (γ t)).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left
    (energy_le_of_solvesOn (hγ.solvesOn t) hσ hρ t ⟨ht, le_rfl⟩) (by linarith)

end Lorenz63
