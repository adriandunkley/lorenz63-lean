/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Lorenz63.Dissipative

/-!
# Equilibria, symmetry and the invariant axis

## Main results

* `Lorenz63.field_eq_zero_iff`: for `σ ≠ 0` and `β > 0` the equilibria are the origin and,
  when `ρ > 1`, the two points `C± = (±√(β(ρ - 1)), ±√(β(ρ - 1)), ρ - 1)`.
* `Lorenz63.field_eq_zero_iff_of_le_one`: for `ρ ≤ 1` the origin is the only equilibrium.
* `Lorenz63.eqPlus_ne_eqMinus`, `Lorenz63.eqPlus_ne_zero`, `Lorenz63.eqMinus_ne_zero`:
  for `ρ > 1` the three equilibria are distinct (the pitchfork at `ρ = 1`).
* `Lorenz63.field_reflect`, `Lorenz63.IsForwardSolution.reflect`: invariance under
  `(x, y, z) ↦ (-x, -y, z)`.
* `Lorenz63.isForwardSolution_axis`: the explicit solutions `(0, 0, z₀ e^{-β t})` on the
  `z`-axis.
-/

@[expose] public section

namespace Lorenz63

open Set

variable {p : Params}

/-- The equilibrium `C₊ = (√(β(ρ - 1)), √(β(ρ - 1)), ρ - 1)`. -/
noncomputable def eqPlus (p : Params) : State :=
  (Real.sqrt (p.β * (p.ρ - 1)), Real.sqrt (p.β * (p.ρ - 1)), p.ρ - 1)

/-- The equilibrium `C₋ = (-√(β(ρ - 1)), -√(β(ρ - 1)), ρ - 1)`. -/
noncomputable def eqMinus (p : Params) : State :=
  (-Real.sqrt (p.β * (p.ρ - 1)), -Real.sqrt (p.β * (p.ρ - 1)), p.ρ - 1)

@[simp] theorem field_zero : field p 0 = 0 := by
  simp [field]

theorem field_eqPlus (hβ : 0 ≤ p.β) (hρ : 1 ≤ p.ρ) : field p (eqPlus p) = 0 := by
  have hs : Real.sqrt (p.β * (p.ρ - 1)) * Real.sqrt (p.β * (p.ρ - 1)) = p.β * (p.ρ - 1) :=
    Real.mul_self_sqrt (mul_nonneg hβ (by linarith))
  simp only [eqPlus, field_mk, Prod.mk_eq_zero]
  refine ⟨by ring, by ring, by linarith⟩

theorem field_eqMinus (hβ : 0 ≤ p.β) (hρ : 1 ≤ p.ρ) : field p (eqMinus p) = 0 := by
  have hs : Real.sqrt (p.β * (p.ρ - 1)) * Real.sqrt (p.β * (p.ρ - 1)) = p.β * (p.ρ - 1) :=
    Real.mul_self_sqrt (mul_nonneg hβ (by linarith))
  simp only [eqMinus, field_mk, Prod.mk_eq_zero]
  refine ⟨by ring, by ring, by linarith⟩

/-- **Classification of equilibria.** For `σ ≠ 0` and `β > 0`, a state is an equilibrium of
the Lorenz system if and only if it is the origin or, when `ρ > 1`, one of `C₊`, `C₋`. -/
theorem field_eq_zero_iff (hσ : p.σ ≠ 0) (hβ : 0 < p.β) (u : State) :
    field p u = 0 ↔ u = 0 ∨ (1 < p.ρ ∧ (u = eqPlus p ∨ u = eqMinus p)) := by
  constructor
  · obtain ⟨x, y, z⟩ := u
    intro h
    simp only [field_mk, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hyx : y = x := by
      have := (mul_eq_zero.mp h1).resolve_left hσ
      linarith
    subst hyx
    by_cases hx : y = 0
    · subst hx
      left
      have hz : z = 0 := by
        have : p.β * z = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hβ.ne'
      simp [hz]
    · right
      have hz : z = p.ρ - 1 := by
        have : y * (p.ρ - z - 1) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hx
        linarith
      subst hz
      have hsq : y ^ 2 = p.β * (p.ρ - 1) := by linarith
      have hpos : 0 < p.β * (p.ρ - 1) := by
        rw [← hsq]; positivity
      have hρ : 1 < p.ρ := by
        by_contra hcon
        have : p.β * (p.ρ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
        linarith
      refine ⟨hρ, ?_⟩
      have hs : Real.sqrt (p.β * (p.ρ - 1)) ^ 2 = p.β * (p.ρ - 1) := Real.sq_sqrt hpos.le
      rcases eq_or_eq_neg_of_sq_eq_sq y (Real.sqrt (p.β * (p.ρ - 1))) (by rw [hsq, hs])
        with h | h
      · left; simp only [eqPlus, ← h]
      · right; simp only [eqMinus, ← h]
  · rintro (rfl | ⟨hρ, rfl | rfl⟩)
    · exact field_zero
    · exact field_eqPlus hβ.le hρ.le
    · exact field_eqMinus hβ.le hρ.le

/-- For `ρ ≤ 1` the origin is the only equilibrium. -/
theorem field_eq_zero_iff_of_le_one (hσ : p.σ ≠ 0) (hβ : 0 < p.β) (hρ : p.ρ ≤ 1) (u : State) :
    field p u = 0 ↔ u = 0 := by
  rw [field_eq_zero_iff hσ hβ]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd h (not_lt.mpr hρ)
  · exact fun h => Or.inl h

theorem sqrt_pos_of_one_lt (hβ : 0 < p.β) (hρ : 1 < p.ρ) :
    0 < Real.sqrt (p.β * (p.ρ - 1)) :=
  Real.sqrt_pos.mpr (mul_pos hβ (by linarith))

/-- For `ρ > 1` the two nontrivial equilibria are distinct. -/
theorem eqPlus_ne_eqMinus (hβ : 0 < p.β) (hρ : 1 < p.ρ) : eqPlus p ≠ eqMinus p := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [eqPlus, eqMinus] at h1
  have := sqrt_pos_of_one_lt hβ hρ
  linarith

theorem eqPlus_ne_zero (hβ : 0 < p.β) (hρ : 1 < p.ρ) : eqPlus p ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [eqPlus, Prod.fst_zero] at h1
  have := sqrt_pos_of_one_lt hβ hρ
  linarith

theorem eqMinus_ne_zero (hβ : 0 < p.β) (hρ : 1 < p.ρ) : eqMinus p ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [eqMinus, Prod.fst_zero] at h1
  have := sqrt_pos_of_one_lt hβ hρ
  linarith

/-! ### Symmetry -/

/-- The reflection `(x, y, z) ↦ (-x, -y, z)`. -/
def reflect (u : State) : State := (-u.1, -u.2.1, u.2.2)

/-- The Lorenz vector field commutes with the reflection `(x, y, z) ↦ (-x, -y, z)`. -/
theorem field_reflect (u : State) : field p (reflect u) = reflect (field p u) := by
  simp only [field, reflect, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The reflection of a forward solution is a forward solution. -/
theorem IsForwardSolution.reflect {γ : ℝ → State} (hγ : IsForwardSolution p γ) :
    IsForwardSolution p (fun t => reflect (γ t)) := by
  intro t ht
  obtain ⟨hx, hy, hz⟩ := hasDerivWithinAt_coords (hγ t ht)
  have key := hx.neg.prodMk (hy.neg.prodMk hz)
  refine HasDerivWithinAt.congr_deriv (f := fun t => Lorenz63.reflect (γ t)) key ?_
  simp only [field, Lorenz63.reflect, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-! ### The invariant axis -/

/-- **Explicit solutions on the `z`-axis.** For every `z₀`, the curve
`t ↦ (0, 0, z₀ e^{-β t})` is a forward solution. -/
theorem isForwardSolution_axis (z₀ : ℝ) :
    IsForwardSolution p (fun t => ((0 : ℝ), (0 : ℝ), z₀ * Real.exp (-p.β * t))) := by
  intro t _
  have hz : HasDerivAt (fun t : ℝ => z₀ * Real.exp (-p.β * t))
      (z₀ * (Real.exp (-p.β * t) * (-p.β))) t := by
    have h := (((hasDerivAt_id t).const_mul (-p.β)).exp).const_mul z₀
    simpa using h
  have key := ((hasDerivAt_const t (0 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk hz)).hasDerivWithinAt (s := Ici 0)
  refine HasDerivWithinAt.congr_deriv key ?_
  simp only [field_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end Lorenz63
