/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Lorenz63.Equilibria

/-!
# Linearization: Jacobian, volume contraction and the instability threshold

## Main definitions

* `Lorenz63.jacobian`: the Jacobian matrix of the Lorenz vector field.
* `Lorenz63.charDet`: the characteristic determinant `det (λ I - J(u))` for complex `λ`.
* `Lorenz63.hopfThreshold`: Lorenz's threshold value `ρ_H = σ (σ + β + 3) / (σ - β - 1)`.

## Main results

* `Lorenz63.field_add`: the exact second-order Taylor expansion of the vector field.
* `Lorenz63.hasFDerivAt_field`: the Jacobian matrix is the Fréchet derivative.
* `Lorenz63.trace_jacobian`: the divergence is the constant `-(σ + 1 + β)`.
* `Lorenz63.re_neg_of_charDet_zero_eq_zero`, `Lorenz63.exists_pos_eigenvalue_zero`:
  the origin is linearly stable for `ρ < 1` and has a positive eigenvalue for `ρ > 1`.
* `Lorenz63.charDet_eqPlus`: the characteristic cubic at `C±`.
* `Lorenz63.re_neg_of_charDet_eqPlus_eq_zero`: `C±` are linearly stable below `ρ_H`.
* `Lorenz63.exists_imaginary_eigenvalue_hopf`: a purely imaginary pair at `ρ = ρ_H`.
* `Lorenz63.exists_re_pos_eigenvalue_eqPlus`: an eigenvalue with positive real part
  above `ρ_H`.
* `Lorenz63.hopfThreshold_classical`: `ρ_H = 470 / 19` for `σ = 10`, `β = 8/3`.
-/

@[expose] public section

namespace Lorenz63

open Matrix

variable {p : Params}

/-! ### The Jacobian -/

/-- The Jacobian matrix of the Lorenz vector field at the state `u = (x, y, z)`. -/
def jacobian (p : Params) (u : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p.σ, p.σ, 0; p.ρ - u.2.2, -1, -u.1; u.2.1, u.1, -p.β]

/-- Coordinates of a state as a vector indexed by `Fin 3`. -/
def toVec (u : State) : Fin 3 → ℝ := ![u.1, u.2.1, u.2.2]

/-- The state with given coordinates. -/
def ofVec (v : Fin 3 → ℝ) : State := (v 0, v 1, v 2)

/-- **Exact Taylor expansion.** The Lorenz vector field is quadratic, so
`F(u + h) = F(u) + J(u) h + (0, -h₁ h₃, h₁ h₂)` with no further remainder. -/
theorem field_add (u h : State) :
    field p (u + h) = field p u + ofVec ((jacobian p u).mulVec (toVec h))
      + (0, -(h.1 * h.2.2), h.1 * h.2.1) := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨a, b, c⟩ := h
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [field, jacobian, ofVec, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- **Volume contraction.** The divergence of the Lorenz vector field is the constant
`-(σ + 1 + β)`. -/
theorem trace_jacobian (u : State) : (jacobian p u).trace = -(p.σ + 1 + p.β) := by
  simp [jacobian, Matrix.trace_fin_three]
  ring

/-- The Jacobian as a continuous linear map on the phase space. -/
noncomputable def jacobianCLM (p : Params) (u : State) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => ofVec ((jacobian p u).mulVec (toVec h))
      map_add' := by
        intro a b
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [jacobian, ofVec, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          ring
      map_smul' := by
        intro c a
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [jacobian, ofVec, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          ring }

theorem jacobianCLM_apply (u h : State) :
    jacobianCLM p u h = ofVec ((jacobian p u).mulVec (toVec h)) := rfl

/-- The Jacobian matrix is the Fréchet derivative of the Lorenz vector field. -/
theorem hasFDerivAt_field (u : State) : HasFDerivAt (field p) (jacobianCLM p u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : State => field p (u + h) - field p u - jacobianCLM p u h)
      = fun h : State => ((0 : ℝ), -(h.1 * h.2.2), h.1 * h.2.1) := by
    funext h
    rw [field_add, jacobianCLM_apply]
    abel
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : State) hc] with h hh
  have hn : ‖h‖ ≤ c := by simpa using hh
  have h1 : |h.1| ≤ ‖h‖ := norm_fst_le h
  have h2 : |h.2.1| ≤ ‖h‖ := (norm_fst_le h.2).trans (norm_snd_le h)
  have h3 : |h.2.2| ≤ ‖h‖ := (norm_snd_le h.2).trans (norm_snd_le h)
  have hnn := norm_nonneg h
  have hsq : ‖h‖ * ‖h‖ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hn hnn
  rw [norm_prod_le_iff, norm_prod_le_iff]
  simp only [Real.norm_eq_abs, abs_zero, abs_neg, abs_mul]
  refine ⟨by positivity, ?_, ?_⟩
  · exact (mul_le_mul h1 h3 (abs_nonneg _) hnn).trans hsq
  · exact (mul_le_mul h1 h2 (abs_nonneg _) hnn).trans hsq

/-! ### The characteristic determinant -/

/-- The characteristic determinant `det (λ I - J(u))` of the Jacobian at `u`, for complex `λ`.
A complex number `λ` is an eigenvalue of the linearization at `u` exactly when this vanishes. -/
noncomputable def charDet (p : Params) (u : State) (lam : ℂ) : ℂ :=
  (Matrix.scalar (Fin 3) lam - (jacobian p u).map Complex.ofReal).det

theorem charDet_eq (u : State) (lam : ℂ) :
    charDet p u lam = (lam + p.σ) * ((lam + 1) * (lam + p.β) + (u.1 : ℂ) ^ 2)
      + p.σ * (-(p.ρ - u.2.2) * (lam + p.β) + u.1 * u.2.1) := by
  simp [charDet, jacobian, Matrix.det_fin_three, Matrix.scalar_apply]
  ring

/-! ### Root location for real quadratics and cubics -/

/-- A real quadratic `λ² + b λ + c` with `b, c > 0` has all complex roots in the open left
half-plane. -/
theorem re_neg_of_quadratic_root {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {lam : ℂ}
    (h : lam ^ 2 + b * lam + c = 0) : lam.re < 0 := by
  have hre : lam.re ^ 2 - lam.im ^ 2 + b * lam.re + c = 0 := by
    have := congrArg Complex.re h
    simp [pow_two] at this
    linear_combination this
  have him : lam.im * (2 * lam.re + b) = 0 := by
    have := congrArg Complex.im h
    simp [pow_two] at this
    linear_combination this
  by_contra hcon
  have ha : 0 ≤ lam.re := not_lt.mp hcon
  rcases mul_eq_zero.mp him with hw | hw
  · rw [hw] at hre
    nlinarith [mul_nonneg hb.le ha, sq_nonneg lam.re]
  · linarith

/-- **Routh–Hurwitz criterion for a real cubic.** If `a₂, a₁, a₀ > 0` and `a₀ < a₂ a₁`, then
every complex root of `λ³ + a₂ λ² + a₁ λ + a₀` has negative real part. -/
theorem re_neg_of_cubic_root {a₂ a₁ a₀ : ℝ} (h₂ : 0 < a₂) (h₁ : 0 < a₁) (h₀ : 0 < a₀)
    (hRH : a₀ < a₂ * a₁) {lam : ℂ}
    (h : lam ^ 3 + a₂ * lam ^ 2 + a₁ * lam + a₀ = 0) : lam.re < 0 := by
  have hre : lam.re ^ 3 - 3 * lam.re * lam.im ^ 2 + a₂ * (lam.re ^ 2 - lam.im ^ 2)
      + a₁ * lam.re + a₀ = 0 := by
    have := congrArg Complex.re h
    simp [pow_succ] at this
    linear_combination this
  have him : lam.im * (3 * lam.re ^ 2 - lam.im ^ 2 + 2 * a₂ * lam.re + a₁) = 0 := by
    have := congrArg Complex.im h
    simp [pow_succ] at this
    linear_combination this
  by_contra hcon
  have ha : 0 ≤ lam.re := not_lt.mp hcon
  rcases mul_eq_zero.mp him with hw | hw
  · rw [hw] at hre
    nlinarith [mul_nonneg h₂.le (sq_nonneg lam.re), mul_nonneg h₁.le ha, pow_nonneg ha 3]
  · have hb : lam.im ^ 2 = 3 * lam.re ^ 2 + 2 * a₂ * lam.re + a₁ := by linarith
    have key : -8 * lam.re ^ 3 - 8 * a₂ * lam.re ^ 2 - 2 * (a₂ ^ 2 + a₁) * lam.re
        - (a₂ * a₁ - a₀) = 0 := by
      rw [hb] at hre
      linear_combination hre
    nlinarith [mul_nonneg h₂.le (sq_nonneg lam.re), mul_nonneg h₁.le ha, pow_nonneg ha 3,
      mul_nonneg (sq_nonneg a₂) ha]

/-- **Converse of the Routh–Hurwitz criterion.** If `a₂, a₁ > 0` and `a₂ a₁ < a₀`, then
`λ³ + a₂ λ² + a₁ λ + a₀` has a complex root with positive real part. -/
theorem exists_re_pos_cubic_root {a₂ a₁ a₀ : ℝ} (h₂ : 0 < a₂) (h₁ : 0 < a₁)
    (hRH : a₂ * a₁ < a₀) :
    ∃ lam : ℂ, 0 < lam.re ∧ lam ^ 3 + a₂ * lam ^ 2 + a₁ * lam + a₀ = 0 := by
  set g : ℝ → ℝ := fun a => 8 * a ^ 3 + 8 * a₂ * a ^ 2 + 2 * (a₂ ^ 2 + a₁) * a + (a₂ * a₁ - a₀)
    with hg
  set M : ℝ := (a₀ - a₂ * a₁) / (2 * (a₂ ^ 2 + a₁)) with hM
  have hden : 0 < 2 * (a₂ ^ 2 + a₁) := by positivity
  have hM0 : 0 < M := div_pos (by linarith) hden
  have hgM : 0 ≤ g M := by
    have h1 : 2 * (a₂ ^ 2 + a₁) * M = a₀ - a₂ * a₁ := by
      rw [hM]; field_simp
    have h2 : 0 ≤ 8 * M ^ 3 := by positivity
    have h3 : 0 ≤ 8 * a₂ * M ^ 2 := by positivity
    simp only [hg]
    linarith
  have hg0 : g 0 < 0 := by simp only [hg]; linarith
  have hcont : ContinuousOn g (Set.Icc 0 M) := by
    apply Continuous.continuousOn
    simp only [hg]
    fun_prop
  obtain ⟨a, ⟨ha0, -⟩, hga⟩ := intermediate_value_Icc hM0.le hcont
    (show (0 : ℝ) ∈ Set.Icc (g 0) (g M) from ⟨hg0.le, hgM⟩)
  have hapos : 0 < a := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h] at hga; linarith
    · exact h
  have hbnn : 0 ≤ 3 * a ^ 2 + 2 * a₂ * a + a₁ := by positivity
  set b : ℝ := Real.sqrt (3 * a ^ 2 + 2 * a₂ * a + a₁) with hb
  have hb2 : b ^ 2 = 3 * a ^ 2 + 2 * a₂ * a + a₁ := Real.sq_sqrt hbnn
  have hga' : 8 * a ^ 3 + 8 * a₂ * a ^ 2 + 2 * (a₂ ^ 2 + a₁) * a + (a₂ * a₁ - a₀) = 0 := hga
  refine ⟨(a : ℂ) + b * Complex.I, by simpa using hapos, ?_⟩
  have eC : (b : ℂ) ^ 2 = 3 * (a : ℂ) ^ 2 + 2 * a₂ * a + a₁ := by exact_mod_cast hb2
  have gC : 8 * (a : ℂ) ^ 3 + 8 * a₂ * a ^ 2 + 2 * (a₂ ^ 2 + a₁) * a + (a₂ * a₁ - a₀) = 0 := by
    exact_mod_cast hga'
  linear_combination (-1 : ℂ) * gC + (-(3 * (a : ℂ) + a₂) - Complex.I * b) * eC
    + (3 * (a : ℂ) * b ^ 2 + (b : ℂ) ^ 3 * Complex.I + a₂ * (b : ℂ) ^ 2) * Complex.I_sq

/-! ### The origin -/

/-- At the origin the characteristic determinant factors as
`(λ + β) (λ² + (σ + 1) λ + σ (1 - ρ))`. -/
theorem charDet_zero (lam : ℂ) :
    charDet p 0 lam = (lam + p.β) * (lam ^ 2 + (p.σ + 1) * lam + p.σ * (1 - p.ρ)) := by
  rw [charDet_eq]
  simp
  ring

/-- **Linear stability of the rest state.** For `σ, β > 0` and `ρ < 1`, every eigenvalue of
the linearization at the origin has negative real part. -/
theorem re_neg_of_charDet_zero_eq_zero (hσ : 0 < p.σ) (hβ : 0 < p.β) (hρ : p.ρ < 1)
    {lam : ℂ} (h : charDet p 0 lam = 0) : lam.re < 0 := by
  rw [charDet_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · have : lam = -(p.β : ℂ) := by linear_combination h
    rw [this]
    simpa using hβ
  · refine re_neg_of_quadratic_root (b := p.σ + 1) (c := p.σ * (1 - p.ρ)) (by linarith)
      (mul_pos hσ (by linarith)) ?_
    push_cast
    linear_combination h

/-- **Onset of convection.** For `σ > 0` and `ρ > 1`, the linearization at the origin has a
positive real eigenvalue, so the rest state is unstable. -/
theorem exists_pos_eigenvalue_zero (hσ : 0 < p.σ) (hρ : 1 < p.ρ) :
    ∃ r : ℝ, 0 < r ∧ charDet p 0 (r : ℂ) = 0 := by
  set D : ℝ := (p.σ + 1) ^ 2 + 4 * p.σ * (p.ρ - 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDgt : (p.σ + 1) ^ 2 < D := by
    have : 0 < 4 * p.σ * (p.ρ - 1) := by
      have : 0 < p.ρ - 1 := by linarith
      positivity
    linarith
  have hs2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have hsgt : p.σ + 1 < Real.sqrt D := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ p.σ + 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hDgt
  refine ⟨(Real.sqrt D - (p.σ + 1)) / 2, by linarith, ?_⟩
  rw [charDet_zero]
  have hr : ((Real.sqrt D - (p.σ + 1)) / 2) ^ 2 + (p.σ + 1) * ((Real.sqrt D - (p.σ + 1)) / 2)
      + p.σ * (1 - p.ρ) = 0 := by
    rw [hD] at hs2
    linear_combination (1 / 4 : ℝ) * hs2
  have hc : (((Real.sqrt D - (p.σ + 1)) / 2 : ℝ) : ℂ) ^ 2
      + ((p.σ : ℂ) + 1) * (((Real.sqrt D - (p.σ + 1)) / 2 : ℝ) : ℂ)
      + (p.σ : ℂ) * (1 - (p.ρ : ℂ)) = 0 := by
    exact_mod_cast hr
  rw [hc, mul_zero]

/-! ### The convective equilibria `C±` -/

/-- The threshold Rayleigh number `ρ_H = σ (σ + β + 3) / (σ - β - 1)`, at which the
steady convective states lose stability. -/
noncomputable def hopfThreshold (p : Params) : ℝ :=
  p.σ * (p.σ + p.β + 3) / (p.σ - p.β - 1)

/-- The characteristic cubic at an equilibrium `C±`. -/
noncomputable def cubic (p : Params) (lam : ℂ) : ℂ :=
  lam ^ 3 + (p.σ + p.β + 1) * lam ^ 2 + p.β * (p.σ + p.ρ) * lam + 2 * p.σ * p.β * (p.ρ - 1)

theorem sqrt_sq_cast (hβ : 0 ≤ p.β) (hρ : 1 ≤ p.ρ) :
    ((Real.sqrt (p.β * (p.ρ - 1)) : ℝ) : ℂ) ^ 2 = (p.β : ℂ) * ((p.ρ : ℂ) - 1) := by
  have h := Real.sq_sqrt (mul_nonneg hβ (by linarith : (0 : ℝ) ≤ p.ρ - 1))
  exact_mod_cast h

/-- The characteristic determinant at `C₊` is
`λ³ + (σ + β + 1) λ² + β (σ + ρ) λ + 2 σ β (ρ - 1)`. -/
theorem charDet_eqPlus (hβ : 0 ≤ p.β) (hρ : 1 ≤ p.ρ) (lam : ℂ) :
    charDet p (eqPlus p) lam = cubic p lam := by
  have hs := sqrt_sq_cast hβ hρ
  rw [charDet_eq]
  simp only [eqPlus, cubic]
  push_cast
  linear_combination (lam + 2 * p.σ) * hs

/-- The characteristic determinant at `C₋` is the same cubic. -/
theorem charDet_eqMinus (hβ : 0 ≤ p.β) (hρ : 1 ≤ p.ρ) (lam : ℂ) :
    charDet p (eqMinus p) lam = cubic p lam := by
  have hs := sqrt_sq_cast hβ hρ
  rw [charDet_eq]
  simp only [eqMinus, cubic]
  push_cast
  linear_combination (lam + 2 * p.σ) * hs

/-- The Routh–Hurwitz condition at `C±` is equivalent to `ρ < ρ_H` when `σ > β + 1`. -/
theorem routhHurwitz_iff_lt_hopfThreshold (hσβ : p.β + 1 < p.σ) :
    2 * p.σ * (p.ρ - 1) < (p.σ + p.β + 1) * (p.σ + p.ρ) ↔ p.ρ < hopfThreshold p := by
  have hpos : 0 < p.σ - p.β - 1 := by linarith
  rw [hopfThreshold, lt_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- The reversed Routh–Hurwitz inequality at `C±` is equivalent to `ρ > ρ_H` when
`σ > β + 1`. -/
theorem hopfThreshold_lt_iff (hσβ : p.β + 1 < p.σ) :
    (p.σ + p.β + 1) * (p.σ + p.ρ) < 2 * p.σ * (p.ρ - 1) ↔ hopfThreshold p < p.ρ := by
  have hpos : 0 < p.σ - p.β - 1 := by linarith
  rw [hopfThreshold, div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- When `σ ≤ β + 1` the Routh–Hurwitz condition at `C±` holds for every `ρ ≥ 0`. -/
theorem routhHurwitz_of_le (hσ : 0 < p.σ) (hβ : 0 < p.β) (hσβ : p.σ ≤ p.β + 1)
    (hρ : 0 ≤ p.ρ) : 2 * p.σ * (p.ρ - 1) < (p.σ + p.β + 1) * (p.σ + p.ρ) := by
  have h1 : 0 ≤ p.ρ * (p.β + 1 - p.σ) := mul_nonneg hρ (by linarith)
  nlinarith [mul_pos hσ hβ, mul_pos hσ hσ]

/-- **Linear stability of steady convection.** Let `σ, β > 0`, `ρ > 1` and suppose the
Routh–Hurwitz condition `2σ(ρ - 1) < (σ + β + 1)(σ + ρ)` holds (equivalently `ρ < ρ_H` when
`σ > β + 1`). Then every eigenvalue of the linearization at `C₊` has negative real part. -/
theorem re_neg_of_charDet_eqPlus_eq_zero (hσ : 0 < p.σ) (hβ : 0 < p.β) (hρ : 1 < p.ρ)
    (hRH : 2 * p.σ * (p.ρ - 1) < (p.σ + p.β + 1) * (p.σ + p.ρ)) {lam : ℂ}
    (h : charDet p (eqPlus p) lam = 0) : lam.re < 0 := by
  rw [charDet_eqPlus hβ.le hρ.le] at h
  refine re_neg_of_cubic_root (a₂ := p.σ + p.β + 1) (a₁ := p.β * (p.σ + p.ρ))
    (a₀ := 2 * p.σ * p.β * (p.ρ - 1)) (by linarith) (mul_pos hβ (by linarith))
    (by have : 0 < p.ρ - 1 := by linarith
        positivity) ?_ ?_
  · nlinarith
  · simp only [cubic] at h
    push_cast
    linear_combination h

/-- The same statement at `C₋`. -/
theorem re_neg_of_charDet_eqMinus_eq_zero (hσ : 0 < p.σ) (hβ : 0 < p.β) (hρ : 1 < p.ρ)
    (hRH : 2 * p.σ * (p.ρ - 1) < (p.σ + p.β + 1) * (p.σ + p.ρ)) {lam : ℂ}
    (h : charDet p (eqMinus p) lam = 0) : lam.re < 0 := by
  rw [charDet_eqMinus hβ.le hρ.le, ← charDet_eqPlus hβ.le hρ.le] at h
  exact re_neg_of_charDet_eqPlus_eq_zero hσ hβ hρ hRH h

/-- At `ρ = ρ_H` the characteristic cubic factors as
`(λ + (σ + β + 1)) (λ² + β (σ + ρ))`. -/
theorem cubic_hopf (hσβ : p.β + 1 < p.σ) (hρ : p.ρ = hopfThreshold p) (lam : ℂ) :
    cubic p lam = (lam + (p.σ + p.β + 1)) * (lam ^ 2 + p.β * (p.σ + p.ρ)) := by
  have hne : p.σ - p.β - 1 ≠ 0 := by
    have : 0 < p.σ - p.β - 1 := by linarith
    exact this.ne'
  have hkey : p.ρ * (p.σ - p.β - 1) = p.σ * (p.σ + p.β + 3) := by
    rw [hρ, hopfThreshold]; field_simp
  have hkeyC : (p.ρ : ℂ) * ((p.σ : ℂ) - p.β - 1) = p.σ * ((p.σ : ℂ) + p.β + 3) := by
    exact_mod_cast hkey
  simp only [cubic]
  linear_combination (p.β : ℂ) * hkeyC

/-- For `σ > β + 1` and `β > 0` the threshold value satisfies `ρ_H > 1`. -/
theorem one_lt_hopfThreshold (hβ : 0 < p.β) (hσβ : p.β + 1 < p.σ) : 1 < hopfThreshold p := by
  have hpos : 0 < p.σ - p.β - 1 := by linarith
  rw [hopfThreshold, lt_div_iff₀ hpos]
  nlinarith

/-- **The Hopf point.** For `σ > β + 1`, `β > 0` and `ρ = ρ_H`, the linearization at `C₊` has
the purely imaginary eigenvalues `± i ω` with `ω = √(β (σ + ρ)) > 0`. -/
theorem exists_imaginary_eigenvalue_hopf (hβ : 0 < p.β) (hσβ : p.β + 1 < p.σ)
    (hρ : p.ρ = hopfThreshold p) :
    ∃ ω : ℝ, 0 < ω ∧ charDet p (eqPlus p) (ω * Complex.I) = 0
      ∧ charDet p (eqPlus p) (-(ω * Complex.I)) = 0 := by
  have hρ1 : 1 ≤ p.ρ := by rw [hρ]; exact (one_lt_hopfThreshold hβ hσβ).le
  have hpos : 0 < p.β * (p.σ + p.ρ) := mul_pos hβ (by linarith)
  refine ⟨Real.sqrt (p.β * (p.σ + p.ρ)), Real.sqrt_pos.mpr hpos, ?_, ?_⟩
  all_goals
    rw [charDet_eqPlus hβ.le hρ1, cubic_hopf hσβ hρ]
    have hω : ((Real.sqrt (p.β * (p.σ + p.ρ)) : ℝ) : ℂ) ^ 2 = p.β * ((p.σ : ℂ) + p.ρ) := by
      have h := Real.sq_sqrt hpos.le
      exact_mod_cast h
    have hz : ((Real.sqrt (p.β * (p.σ + p.ρ)) : ℝ) : ℂ) ^ 2 * Complex.I ^ 2
        + p.β * ((p.σ : ℂ) + p.ρ) = 0 := by
      rw [Complex.I_sq, hω]; ring
    apply mul_eq_zero_of_right
    linear_combination hz

/-- The same statement at `C₋`. -/
theorem exists_imaginary_eigenvalue_hopf_eqMinus (hβ : 0 < p.β) (hσβ : p.β + 1 < p.σ)
    (hρ : p.ρ = hopfThreshold p) :
    ∃ ω : ℝ, 0 < ω ∧ charDet p (eqMinus p) (ω * Complex.I) = 0
      ∧ charDet p (eqMinus p) (-(ω * Complex.I)) = 0 := by
  have hρ1 : 1 ≤ p.ρ := by rw [hρ]; exact (one_lt_hopfThreshold hβ hσβ).le
  obtain ⟨ω, hω, h1, h2⟩ := exists_imaginary_eigenvalue_hopf hβ hσβ hρ
  refine ⟨ω, hω, ?_, ?_⟩
  · rw [charDet_eqMinus hβ.le hρ1, ← charDet_eqPlus hβ.le hρ1]; exact h1
  · rw [charDet_eqMinus hβ.le hρ1, ← charDet_eqPlus hβ.le hρ1]; exact h2

/-- **Loss of stability above the threshold.** For `σ, β > 0`, `ρ > 1` and
`(σ + β + 1)(σ + ρ) < 2σ(ρ - 1)` (equivalently `ρ > ρ_H` when `σ > β + 1`), the linearization
at `C₊` has an eigenvalue with positive real part. -/
theorem exists_re_pos_eigenvalue_eqPlus (hσ : 0 < p.σ) (hβ : 0 < p.β) (hρ : 1 < p.ρ)
    (hRH : (p.σ + p.β + 1) * (p.σ + p.ρ) < 2 * p.σ * (p.ρ - 1)) :
    ∃ lam : ℂ, 0 < lam.re ∧ charDet p (eqPlus p) lam = 0 := by
  obtain ⟨lam, hre, hroot⟩ := exists_re_pos_cubic_root (a₂ := p.σ + p.β + 1)
    (a₁ := p.β * (p.σ + p.ρ)) (a₀ := 2 * p.σ * p.β * (p.ρ - 1)) (by linarith)
    (mul_pos hβ (by linarith)) (by nlinarith)
  refine ⟨lam, hre, ?_⟩
  rw [charDet_eqPlus hβ.le hρ.le]
  simp only [cubic]
  push_cast at hroot
  linear_combination hroot

/-- The same statement at `C₋`. -/
theorem exists_re_pos_eigenvalue_eqMinus (hσ : 0 < p.σ) (hβ : 0 < p.β) (hρ : 1 < p.ρ)
    (hRH : (p.σ + p.β + 1) * (p.σ + p.ρ) < 2 * p.σ * (p.ρ - 1)) :
    ∃ lam : ℂ, 0 < lam.re ∧ charDet p (eqMinus p) lam = 0 := by
  obtain ⟨lam, hre, hroot⟩ := exists_re_pos_eigenvalue_eqPlus hσ hβ hρ hRH
  exact ⟨lam, hre, by rw [charDet_eqMinus hβ.le hρ.le, ← charDet_eqPlus hβ.le hρ.le]; exact hroot⟩

/-- For Lorenz's values `σ = 10`, `β = 8/3` the threshold Rayleigh number is `470 / 19`. -/
theorem hopfThreshold_classical : hopfThreshold classical = 470 / 19 := by
  simp only [hopfThreshold, classical]; norm_num

/-- At Lorenz's parameter values (`ρ = 28 > 470/19`) the convective equilibria are unstable:
the linearization at `C₊` has an eigenvalue with positive real part. -/
theorem exists_re_pos_eigenvalue_classical :
    ∃ lam : ℂ, 0 < lam.re ∧ charDet classical (eqPlus classical) lam = 0 :=
  exists_re_pos_eigenvalue_eqPlus (by norm_num [classical]) (by norm_num [classical])
    (by norm_num [classical]) (by norm_num [classical])

/-- The same statement at `C₋`. -/
theorem exists_re_pos_eigenvalue_classical_eqMinus :
    ∃ lam : ℂ, 0 < lam.re ∧ charDet classical (eqMinus classical) lam = 0 :=
  exists_re_pos_eigenvalue_eqMinus (by norm_num [classical]) (by norm_num [classical])
    (by norm_num [classical]) (by norm_num [classical])

end Lorenz63
