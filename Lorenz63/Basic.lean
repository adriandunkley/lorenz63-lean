/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Mathlib

/-!
# The Lorenz (1963) system: definitions and algebraic identities

This file sets up the Lorenz system

  `x' = σ (y - x)`,  `y' = x (ρ - z) - y`,  `z' = x y - β z`

on the phase space `ℝ × ℝ × ℝ`, together with the quadratic functions used in the
classical qualitative theory and the polynomial identities that drive every estimate in
this project.

## Main definitions

* `Lorenz63.Params`: the three parameters `σ`, `ρ`, `β`.
* `Lorenz63.field`: the vector field.
* `Lorenz63.V`: Lorenz's function `x² + y² + (z - ρ - σ)²`.
* `Lorenz63.lieV`: the derivative of `V` along the vector field.
* `Lorenz63.absorbingLevel`: the level `β² (ρ + σ)² / (4 l (β - l))`.

## Main results

* `Lorenz63.lieV_identity`: an exact sum-of-squares identity for `lieV + 2 l (V - C_l)`.
* `Lorenz63.lieV_le`: the differential inequality `lieV ≤ -2 l (V - C_l)`.
* `Lorenz63.exists_lieV_eq_zero_of_V_eq`: the constant `C_1` cannot be lowered.
-/

@[expose] public section

namespace Lorenz63

/-- Parameters of the Lorenz system: the Prandtl number `σ`, the reduced Rayleigh number `ρ`
and the geometric factor `β`. No sign conditions are built in; each theorem states the
conditions it needs. -/
structure Params where
  /-- Prandtl number. -/
  σ : ℝ
  /-- Reduced Rayleigh number. -/
  ρ : ℝ
  /-- Geometric factor. -/
  β : ℝ

/-- The phase space of the Lorenz system. A state is a triple `(x, y, z)`. -/
abbrev State : Type := ℝ × ℝ × ℝ

/-- The parameter values used by Lorenz in 1963: `σ = 10`, `ρ = 28`, `β = 8/3`. -/
noncomputable def classical : Params := ⟨10, 28, 8 / 3⟩

variable (p : Params)

/-- The Lorenz vector field `F(x, y, z) = (σ (y - x), x (ρ - z) - y, x y - β z)`. -/
def field (u : State) : State :=
  (p.σ * (u.2.1 - u.1), u.1 * (p.ρ - u.2.2) - u.2.1, u.1 * u.2.1 - p.β * u.2.2)

@[simp] theorem field_mk (x y z : ℝ) :
    field p (x, y, z) = (p.σ * (y - x), x * (p.ρ - z) - y, x * y - p.β * z) := rfl

/-- Lorenz's quadratic function `V(x, y, z) = x² + y² + (z - ρ - σ)²`, the squared Euclidean
distance to the point `(0, 0, ρ + σ)`. -/
def V (u : State) : ℝ := u.1 ^ 2 + u.2.1 ^ 2 + (u.2.2 - p.ρ - p.σ) ^ 2

@[simp] theorem V_mk (x y z : ℝ) : V p (x, y, z) = x ^ 2 + y ^ 2 + (z - p.ρ - p.σ) ^ 2 := rfl

theorem V_nonneg (u : State) : 0 ≤ V p u := by
  unfold V; positivity

/-- The derivative of `V` along the Lorenz vector field, `∇V · F`. -/
def lieV (u : State) : ℝ :=
  2 * u.1 * (field p u).1 + 2 * u.2.1 * (field p u).2.1
    + 2 * (u.2.2 - p.ρ - p.σ) * (field p u).2.2

/-- The cubic terms cancel: `∇V · F = -2σx² - 2y² - 2βz² + 2β(ρ + σ)z`. -/
theorem lieV_eq (u : State) :
    lieV p u = -2 * p.σ * u.1 ^ 2 - 2 * u.2.1 ^ 2 - 2 * p.β * u.2.2 ^ 2
      + 2 * p.β * (p.ρ + p.σ) * u.2.2 := by
  simp only [lieV, field]; ring

/-- The level `C_l = β² (ρ + σ)² / (4 l (β - l))`. The ball `V ≤ C_l` absorbs every
trajectory at exponential rate `2 l` (see `Lorenz63.V_le_of_solvesOn`). -/
noncomputable def absorbingLevel (l : ℝ) : ℝ :=
  p.β ^ 2 * (p.ρ + p.σ) ^ 2 / (4 * l * (p.β - l))

/-- **Exact dissipation identity.** For `l ≠ 0` and `β ≠ l`,

`∇V · F + 2 l (V - C_l) = -2 (σ - l) x² - 2 (1 - l) y² - 2 (β - l) (z - z_l)²`

with `z_l = (β - 2 l) (ρ + σ) / (2 (β - l))`. -/
theorem lieV_identity (l : ℝ) (hl : l ≠ 0) (hβ : p.β ≠ l) (u : State) :
    lieV p u + 2 * l * (V p u - absorbingLevel p l) =
      -2 * (p.σ - l) * u.1 ^ 2 - 2 * (1 - l) * u.2.1 ^ 2
        - 2 * (p.β - l) * (u.2.2 - (p.β - 2 * l) * (p.ρ + p.σ) / (2 * (p.β - l))) ^ 2 := by
  have h : p.β - l ≠ 0 := sub_ne_zero.mpr hβ
  rw [lieV_eq]
  simp only [V, absorbingLevel]
  field_simp
  ring

/-- **Dissipation inequality.** If `0 < l ≤ min 1 σ` and `l < β`, then
`∇V · F ≤ -2 l (V - C_l)` at every point of phase space. -/
theorem lieV_le (l : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ) (hlβ : l < p.β)
    (u : State) : lieV p u ≤ -(2 * l) * (V p u - absorbingLevel p l) := by
  have key := lieV_identity p l hl0.ne' hlβ.ne' u
  have h1 : 0 ≤ (p.σ - l) * u.1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 - l) * u.2.1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ (p.β - l) *
      (u.2.2 - (p.β - 2 * l) * (p.ρ + p.σ) / (2 * (p.β - l))) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **The constant `C_1` is optimal.** For `β ≥ 2` there is a point on the sphere `V = C_1`
at which `∇V · F = 0`. Hence no inequality `∇V · F ≤ -2 (V - c)` with `c < C_1` can hold. -/
theorem exists_lieV_eq_zero_of_V_eq (hβ : 2 ≤ p.β) :
    ∃ u : State, V p u = absorbingLevel p 1 ∧ lieV p u = 0 := by
  have hβ1 : p.β - 1 ≠ 0 := by linarith
  set m : ℝ := p.ρ + p.σ with hm
  set zs : ℝ := (p.β - 2) * m / (2 * (p.β - 1)) with hzs
  have hnn : 0 ≤ p.β * zs * (m - zs) := by
    have : p.β * zs * (m - zs) = p.β * ((p.β - 2) * p.β) * m ^ 2 / (2 * (p.β - 1)) ^ 2 := by
      rw [hzs]; field_simp; ring
    rw [this]
    apply div_nonneg _ (sq_nonneg _)
    have : 0 ≤ (p.β - 2) * p.β := mul_nonneg (by linarith) (by linarith)
    positivity
  refine ⟨(0, Real.sqrt (p.β * zs * (m - zs)), zs), ?_, ?_⟩
  · simp only [V_mk, absorbingLevel, Real.sq_sqrt hnn]
    rw [hzs, hm]; field_simp; ring
  · rw [lieV_eq]
    simp only [Real.sq_sqrt hnn]
    rw [hzs, hm]; field_simp; ring

theorem not_forall_lieV_le_of_lt (hβ : 2 ≤ p.β) {c : ℝ} (hc : c < absorbingLevel p 1) :
    ¬ ∀ u : State, lieV p u ≤ -2 * (V p u - c) := by
  intro h
  obtain ⟨u, hV, hL⟩ := exists_lieV_eq_zero_of_V_eq p hβ
  have := h u
  rw [hV, hL] at this
  linarith

/-- For the classical parameters, `C_1 = 23104 / 15`, so the absorbing ball has radius
`√(23104 / 15) ≈ 39.25` about `(0, 0, 38)`. -/
theorem absorbingLevel_classical : absorbingLevel classical 1 = 23104 / 15 := by
  simp only [absorbingLevel, classical]; norm_num

end Lorenz63
