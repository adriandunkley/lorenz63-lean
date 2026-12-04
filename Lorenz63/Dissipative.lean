/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Lorenz63.Basic
public import Lorenz63.Comparison

/-!
# Dissipativity of the Lorenz system

Every solution of the Lorenz system is bounded, and the ball

  `x² + y² + (z - ρ - σ)² ≤ C_l`,  `C_l = β² (ρ + σ)² / (4 l (β - l))`,

absorbs all trajectories at the exponential rate `2 l`, for every `l` with
`0 < l ≤ min 1 σ` and `l < β`.

## Main definitions

* `Lorenz63.SolvesOn p γ T`: `γ` is continuous on `[0, T]` and has right derivative
  `F (γ t)` at every `t ∈ [0, T)`.
* `Lorenz63.IsForwardSolution p γ`: `γ` is an integral curve on `[0, ∞)`.

## Main results

* `Lorenz63.V_le_of_solvesOn`: the exponential estimate
  `V (γ t) ≤ C_l + (V (γ 0) - C_l) e^{-2 l t}`.
* `Lorenz63.V_le_of_le`: sublevel sets `V ≤ c` with `c ≥ C_l` are forward invariant.
* `Lorenz63.exists_absorbing_time`: a uniform entry time into `V ≤ C_l + ε` for all
  solutions starting in a bounded set.
* `Lorenz63.parabola_le_of_solvesOn`: the lower bound for `z - x² / (2 σ)` when `β ≤ 2 σ`.
* `Lorenz63.eventually_neg_le_z`: trajectories end up above every plane `z = -ε`.
* `Lorenz63.V_le_classical`: the estimate for Lorenz's parameter values.
-/

@[expose] public section

namespace Lorenz63

open Set

variable (p : Params)

/-- `γ` solves the Lorenz system on the time interval `[0, T]`: it is continuous there and
has right derivative `F (γ t)` at every `t ∈ [0, T)`. This is the weakest notion of solution
used in Mathlib's uniqueness theorems; integral curves satisfy it (`IsIntegralCurveOn.solvesOn`).
-/
structure SolvesOn (γ : ℝ → State) (T : ℝ) : Prop where
  /-- The curve is continuous on `[0, T]`. -/
  continuousOn : ContinuousOn γ (Icc 0 T)
  /-- The curve has right derivative `F (γ t)` on `[0, T)`. -/
  hasDerivWithinAt : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (field p (γ t)) (Ici t) t

/-- `γ` is a solution of the Lorenz system for all forward time: an integral curve of the
vector field on `[0, ∞)`. -/
def IsForwardSolution (γ : ℝ → State) : Prop :=
  IsIntegralCurveOn γ (fun _ ↦ field p) (Ici 0)

variable {p}

theorem _root_.IsIntegralCurveOn.solvesOn {γ : ℝ → State} {T : ℝ}
    (h : IsIntegralCurveOn γ (fun _ ↦ field p) (Icc 0 T)) : SolvesOn p γ T where
  continuousOn := h.continuousOn
  hasDerivWithinAt t ht :=
    ((h t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).mono
      (fun _ hx => hx)

theorem IsForwardSolution.solvesOn {γ : ℝ → State} (h : IsForwardSolution p γ) (T : ℝ) :
    SolvesOn p γ T :=
  IsIntegralCurveOn.solvesOn (h.mono Icc_subset_Ici_self)

theorem SolvesOn.mono {γ : ℝ → State} {T T' : ℝ} (h : SolvesOn p γ T) (hT : T' ≤ T) :
    SolvesOn p γ T' where
  continuousOn := h.continuousOn.mono (Icc_subset_Icc_right hT)
  hasDerivWithinAt t ht := h.hasDerivWithinAt t ⟨ht.1, ht.2.trans_le hT⟩

/-! ### Coordinates -/

/-- The three scalar equations `x' = σ (y - x)`, `y' = x (ρ - z) - y`, `z' = x y - β z`. -/
theorem hasDerivWithinAt_coords {γ : ℝ → State} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (field p (γ t)) s t) :
    HasDerivWithinAt (fun τ => (γ τ).1) (p.σ * ((γ t).2.1 - (γ t).1)) s t ∧
    HasDerivWithinAt (fun τ => (γ τ).2.1) ((γ t).1 * (p.ρ - (γ t).2.2) - (γ t).2.1) s t ∧
    HasDerivWithinAt (fun τ => (γ τ).2.2) ((γ t).1 * (γ t).2.1 - p.β * (γ t).2.2) s t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  have h21 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (γ t).2)).comp_hasDerivWithinAt t h2
  have h22 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (γ t).2)).comp_hasDerivWithinAt t h2
  exact ⟨h1, h21, h22⟩

/-- Along a solution, `V ∘ γ` has derivative `∇V · F`. -/
theorem hasDerivWithinAt_V {γ : ℝ → State} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (field p (γ t)) s t) :
    HasDerivWithinAt (fun τ => V p (γ τ)) (lieV p (γ t)) s t := by
  obtain ⟨hx, hy, hz⟩ := hasDerivWithinAt_coords h
  have key := ((hx.pow 2).add (hy.pow 2)).add (((hz.sub_const p.ρ).sub_const p.σ).pow 2)
  refine HasDerivWithinAt.congr_deriv (f := fun τ => V p (γ τ)) key ?_
  simp only [lieV, field]
  push_cast
  ring

theorem continuous_V : Continuous (V p) := by
  unfold V; fun_prop

/-! ### The exponential estimate -/

/-- **Dissipation estimate for the Lorenz system.** Let `0 < l ≤ min 1 σ` and `l < β`.
Every solution on `[0, T]` satisfies

`V (γ t) ≤ C_l + (V (γ 0) - C_l) e^{-2 l t}`,  `C_l = β² (ρ + σ)² / (4 l (β - l))`. -/
theorem V_le_of_solvesOn {γ : ℝ → State} {T l : ℝ} (hγ : SolvesOn p γ T)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ) (hlβ : l < p.β) :
    ∀ t ∈ Icc 0 T, V p (γ t) ≤
      absorbingLevel p l + (V p (γ 0) - absorbingLevel p l) * Real.exp (-(2 * l) * t) :=
  le_of_deriv_right_le (W := fun t => V p (γ t)) (W' := fun t => lieV p (γ t))
    (continuous_V.comp_continuousOn hγ.continuousOn)
    (fun t ht => hasDerivWithinAt_V (hγ.hasDerivWithinAt t ht))
    (fun t _ => lieV_le p l hl0 hl1 hlσ hlβ (γ t))

/-- Solutions never leave `V ≤ max (V (γ 0)) C_l`. -/
theorem V_le_max_of_solvesOn {γ : ℝ → State} {T l : ℝ} (hγ : SolvesOn p γ T)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ) (hlβ : l < p.β) :
    ∀ t ∈ Icc 0 T, V p (γ t) ≤ max (V p (γ 0)) (absorbingLevel p l) := by
  intro t ht
  have h := V_le_of_solvesOn hγ hl0 hl1 hlσ hlβ t ht
  have hexp0 : 0 < Real.exp (-(2 * l) * t) := Real.exp_pos _
  have hexp1 : Real.exp (-(2 * l) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * l * t := mul_nonneg (by linarith) ht.1
    linarith
  rcases le_total (V p (γ 0)) (absorbingLevel p l) with h0 | h0
  · have : (V p (γ 0) - absorbingLevel p l) * Real.exp (-(2 * l) * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp0.le
    exact le_max_of_le_right (by linarith)
  · have : (V p (γ 0) - absorbingLevel p l) * Real.exp (-(2 * l) * t)
        ≤ (V p (γ 0) - absorbingLevel p l) * 1 :=
      mul_le_mul_of_nonneg_left hexp1 (by linarith)
    exact le_max_of_le_left (by linarith)

/-- **Forward invariance.** Every sublevel set `V ≤ c` with `c ≥ C_l` is forward invariant. -/
theorem V_le_of_le {γ : ℝ → State} {T l c : ℝ} (hγ : SolvesOn p γ T)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ) (hlβ : l < p.β)
    (hc : absorbingLevel p l ≤ c) (h0 : V p (γ 0) ≤ c) :
    ∀ t ∈ Icc 0 T, V p (γ t) ≤ c := fun t ht =>
  (V_le_max_of_solvesOn hγ hl0 hl1 hlσ hlβ t ht).trans (max_le h0 hc)

/-- **Absorbing ball, with a uniform entry time.** For every bound `R` on the initial value
of `V` and every `ε > 0` there is a time `T₀`, depending only on `R`, `ε`, `l` and the
parameters, after which every forward solution with `V (γ 0) ≤ R` satisfies
`V (γ t) ≤ C_l + ε`. -/
theorem exists_absorbing_time {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ)
    (hlβ : l < p.β) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ γ : ℝ → State, IsForwardSolution p γ → V p (γ 0) ≤ R →
      ∀ t, T₀ ≤ t → V p (γ t) ≤ absorbingLevel p l + ε := by
  set A : ℝ := max (R - absorbingLevel p l) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  refine ⟨A / (2 * l * ε), by positivity, fun γ hγ hR t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h := V_le_of_solvesOn (hγ.solvesOn t) hl0 hl1 hlσ hlβ t ⟨ht0, le_rfl⟩
  have hexp0 : 0 < Real.exp (-(2 * l) * t) := Real.exp_pos _
  have h1 : (V p (γ 0) - absorbingLevel p l) * Real.exp (-(2 * l) * t)
      ≤ A * Real.exp (-(2 * l) * t) :=
    mul_le_mul_of_nonneg_right ((sub_le_sub_right hR _).trans (le_max_left _ _)) hexp0.le
  have h2 : A * Real.exp (-(2 * l) * t) ≤ ε := by
    have hA' : A ≤ 2 * l * ε * t := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * l * ε)).mp ht
      linarith
    have hexp : 2 * l * t ≤ Real.exp (2 * l * t) := by
      have := Real.add_one_le_exp (2 * l * t)
      linarith
    have hinv : Real.exp (2 * l * t) * Real.exp (-(2 * l) * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc A * Real.exp (-(2 * l) * t)
        ≤ (ε * Real.exp (2 * l * t)) * Real.exp (-(2 * l) * t) := by
          apply mul_le_mul_of_nonneg_right _ hexp0.le
          nlinarith
      _ = ε := by rw [mul_assoc, hinv, mul_one]
  linarith

/-- Forward solutions satisfy `limsup V ≤ C_l`: eventually `V (γ t) ≤ C_l + ε`. -/
theorem eventually_V_le {γ : ℝ → State} {l : ℝ} (hγ : IsForwardSolution p γ)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ) (hlβ : l < p.β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, V p (γ t) ≤ absorbingLevel p l + ε := by
  obtain ⟨T₀, -, hT₀⟩ := exists_absorbing_time hl0 hl1 hlσ hlβ (V p (γ 0)) hε
  exact Filter.eventually_atTop.mpr ⟨T₀, fun t ht => hT₀ γ hγ le_rfl t ht⟩

/-! ### Boundedness in the norm of `ℝ × ℝ × ℝ` -/

/-- A bound on `V` bounds the state: `‖u‖ ≤ √c + |ρ + σ|` whenever `V u ≤ c`. -/
theorem norm_le_of_V_le {u : State} {c : ℝ} (h : V p u ≤ c) :
    ‖u‖ ≤ Real.sqrt c + |p.ρ + p.σ| := by
  have hx : u.1 ^ 2 ≤ c := by
    unfold V at h; nlinarith [sq_nonneg u.2.1, sq_nonneg (u.2.2 - p.ρ - p.σ)]
  have hy : u.2.1 ^ 2 ≤ c := by
    unfold V at h; nlinarith [sq_nonneg u.1, sq_nonneg (u.2.2 - p.ρ - p.σ)]
  have hz : (u.2.2 - p.ρ - p.σ) ^ 2 ≤ c := by
    unfold V at h; nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
  have hx' := Real.abs_le_sqrt hx
  have hy' := Real.abs_le_sqrt hy
  have hz' := Real.abs_le_sqrt hz
  have habs := abs_nonneg (p.ρ + p.σ)
  have hsqrt := Real.sqrt_nonneg c
  have hz'' : |u.2.2| ≤ Real.sqrt c + |p.ρ + p.σ| := by
    have : u.2.2 = (u.2.2 - p.ρ - p.σ) + (p.ρ + p.σ) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  rw [norm_prod_le_iff, norm_prod_le_iff]
  simp only [Real.norm_eq_abs]
  exact ⟨by linarith, by linarith, hz''⟩

/-- A dissipation rate that is admissible for all `σ, β > 0`: `l₀ = min 1 σ (β / 2)`. -/
noncomputable def defaultRate (p : Params) : ℝ := min (min 1 p.σ) (p.β / 2)

theorem defaultRate_pos (hσ : 0 < p.σ) (hβ : 0 < p.β) : 0 < defaultRate p :=
  lt_min (lt_min one_pos hσ) (by linarith)

theorem defaultRate_le_one : defaultRate p ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem defaultRate_le_σ : defaultRate p ≤ p.σ :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem defaultRate_lt_β (hβ : 0 < p.β) : defaultRate p < p.β :=
  (min_le_right _ _).trans_lt (by linarith)

/-- **Boundedness.** Every forward solution of the Lorenz system with `σ, β > 0` is bounded. -/
theorem IsForwardSolution.bounded {γ : ℝ → State} (hγ : IsForwardSolution p γ)
    (hσ : 0 < p.σ) (hβ : 0 < p.β) : ∃ R : ℝ, ∀ t, 0 ≤ t → ‖γ t‖ ≤ R :=
  ⟨Real.sqrt (max (V p (γ 0)) (absorbingLevel p (defaultRate p))) + |p.ρ + p.σ|, fun t ht =>
    norm_le_of_V_le (V_le_max_of_solvesOn (hγ.solvesOn t) (defaultRate_pos hσ hβ)
      defaultRate_le_one defaultRate_le_σ (defaultRate_lt_β hβ) t ⟨ht, le_rfl⟩)⟩

/-! ### The parabolic lower bound -/

/-- **Parabolic bound.** If `σ > 0` and `β ≤ 2 σ`, then along every solution

`z(t) - x(t)² / (2 σ) ≥ (z(0) - x(0)² / (2 σ)) e^{-β t}`.

In particular the region `z ≥ x² / (2 σ)` above the parabolic cylinder is forward invariant. -/
theorem parabola_le_of_solvesOn {γ : ℝ → State} {T : ℝ} (hγ : SolvesOn p γ T)
    (hσ : 0 < p.σ) (hβ : p.β ≤ 2 * p.σ) :
    ∀ t ∈ Icc 0 T, ((γ 0).2.2 - (γ 0).1 ^ 2 / (2 * p.σ)) * Real.exp (-p.β * t)
      ≤ (γ t).2.2 - (γ t).1 ^ 2 / (2 * p.σ) := by
  intro t ht
  have h := ge_of_deriv_right_ge (W := fun t => (γ t).2.2 - (γ t).1 ^ 2 / (2 * p.σ))
    (W' := fun t => (γ t).1 * (γ t).2.1 - p.β * (γ t).2.2
      - (2 * (γ t).1 * (p.σ * ((γ t).2.1 - (γ t).1))) / (2 * p.σ))
    (l := p.β) (c := 0) (T := T) ?_ ?_ ?_ t ht
  · simpa using h
  · have hc := hγ.continuousOn
    fun_prop
  · intro s hs
    obtain ⟨hx, -, hz⟩ := hasDerivWithinAt_coords (hγ.hasDerivWithinAt s hs)
    have hx2 := (hx.pow 2).div_const (2 * p.σ)
    refine HasDerivWithinAt.congr_deriv (hz.sub hx2) ?_
    push_cast
    ring
  · intro s _
    have hne : p.σ ≠ 0 := hσ.ne'
    have hrw : (γ s).1 * (γ s).2.1 - p.β * (γ s).2.2
        - (2 * (γ s).1 * (p.σ * ((γ s).2.1 - (γ s).1))) / (2 * p.σ)
        = -p.β * ((γ s).2.2 - (γ s).1 ^ 2 / (2 * p.σ) - 0)
          + (1 - p.β / (2 * p.σ)) * (γ s).1 ^ 2 := by
      field_simp
      ring
    change _ ≤ (γ s).1 * (γ s).2.1 - p.β * (γ s).2.2
        - (2 * (γ s).1 * (p.σ * ((γ s).2.1 - (γ s).1))) / (2 * p.σ)
    rw [hrw]
    have h1 : 0 ≤ 1 - p.β / (2 * p.σ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hβ
    have := mul_nonneg h1 (sq_nonneg (γ s).1)
    linarith

/-- The region `z ≥ x² / (2 σ)` above the parabolic cylinder is forward invariant when
`σ > 0` and `β ≤ 2 σ`. -/
theorem parabola_invariant {γ : ℝ → State} {T : ℝ} (hγ : SolvesOn p γ T)
    (hσ : 0 < p.σ) (hβ : p.β ≤ 2 * p.σ) (h0 : (γ 0).1 ^ 2 / (2 * p.σ) ≤ (γ 0).2.2) :
    ∀ t ∈ Icc 0 T, (γ t).1 ^ 2 / (2 * p.σ) ≤ (γ t).2.2 := by
  intro t ht
  have h := parabola_le_of_solvesOn hγ hσ hβ t ht
  have h1 : 0 ≤ ((γ 0).2.2 - (γ 0).1 ^ 2 / (2 * p.σ)) * Real.exp (-p.β * t) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- **Trajectories end up above every plane `z = -ε`.** For `0 < β ≤ 2 σ`, every forward
solution eventually satisfies `z(t) ≥ -ε`. -/
theorem eventually_neg_le_z {γ : ℝ → State} (hγ : IsForwardSolution p γ) (hσ : 0 < p.σ)
    (hβ0 : 0 < p.β) (hβ : p.β ≤ 2 * p.σ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, -ε ≤ (γ t).2.2 := by
  have hlim : Filter.Tendsto
      (fun t : ℝ => ((γ 0).2.2 - (γ 0).1 ^ 2 / (2 * p.σ)) * Real.exp (-p.β * t))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => -p.β * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul
      ((γ 0).2.2 - (γ 0).1 ^ 2 / (2 * p.σ))
  have hev := hlim.eventually (lt_mem_nhds (show -ε < 0 by linarith))
  filter_upwards [hev, Filter.eventually_ge_atTop (0 : ℝ)] with t h1 h2
  have h := parabola_le_of_solvesOn (hγ.solvesOn t) hσ hβ t ⟨h2, le_rfl⟩
  have h3 : 0 ≤ (γ t).1 ^ 2 / (2 * p.σ) := by positivity
  linarith

/-! ### Lorenz's parameter values -/

/-- **Lorenz's parameter values.** For `σ = 10`, `ρ = 28`, `β = 8/3`, every solution satisfies

`x² + y² + (z - 38)² ≤ 23104/15 + (V (γ 0) - 23104/15) e^{-2 t}`. -/
theorem V_le_classical {γ : ℝ → State} {T : ℝ} (hγ : SolvesOn classical γ T) :
    ∀ t ∈ Icc 0 T, (γ t).1 ^ 2 + (γ t).2.1 ^ 2 + ((γ t).2.2 - 38) ^ 2 ≤
      23104 / 15 + ((γ 0).1 ^ 2 + (γ 0).2.1 ^ 2 + ((γ 0).2.2 - 38) ^ 2 - 23104 / 15)
        * Real.exp (-2 * t) := by
  intro t ht
  have h := V_le_of_solvesOn (l := 1) hγ one_pos le_rfl (by norm_num [classical])
    (by norm_num [classical]) t ht
  rw [absorbingLevel_classical] at h
  have hV : ∀ u : State, V classical u = u.1 ^ 2 + u.2.1 ^ 2 + (u.2.2 - 38) ^ 2 := by
    intro u; simp only [V, classical]; ring
  rw [hV, hV] at h
  have he : Real.exp (-(2 * 1) * t) = Real.exp (-2 * t) := by norm_num
  rw [he] at h
  exact h

end Lorenz63
