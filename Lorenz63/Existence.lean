/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Lorenz63.Dissipative

/-!
# Global existence and uniqueness: the Lorenz semiflow

For `σ, β > 0` and every initial state, the Lorenz system has a solution defined for all
forward time, and that solution is unique. Together with the estimates of
`Lorenz63.Dissipative` this shows that the Lorenz equations generate a dissipative semiflow
on `ℝ × ℝ × ℝ`.

## Strategy

The vector field is quadratic, so it is neither bounded nor globally Lipschitz, and the
Picard–Lindelöf theorem only gives local solutions. We proceed as follows.

1. Multiply the field by a smooth cut-off `χ (c + 1 - V)`. The cut-off field is `C¹` with
   compact support, hence bounded and globally Lipschitz.
2. Picard–Lindelöf then gives local solutions on a time interval whose length does not
   depend on the initial point, and Mathlib's uniform-time lemma
   `exists_isMIntegralCurve_of_isMIntegralCurveOn` yields global integral curves of the
   cut-off field.
3. A barrier argument (`image_le_of_deriv_right_lt_deriv_boundary'`) shows that such a curve
   starting in `V ≤ c` never leaves `V ≤ c` in forward time, provided `c > C_l`. On that set
   the cut-off field equals the Lorenz field, so the curve solves the Lorenz system.
4. Uniqueness follows from Mathlib's `ODE_solution_unique_of_mem_Icc_right`, because any two
   solutions stay in a common sublevel set of `V`, on which the field is Lipschitz.

## Main results

* `Lorenz63.exists_forward_solution`: global existence in forward time.
* `Lorenz63.SolvesOn.eqOn`, `Lorenz63.IsForwardSolution.eqOn`: uniqueness.
* `Lorenz63.flow`: the solution semiflow, with `Lorenz63.flow_zero`, `Lorenz63.flow_add`,
  `Lorenz63.hasDerivAt_flow` and `Lorenz63.IsForwardSolution.eq_flow`.
* `Lorenz63.V_flow_le`: the absorbing-ball estimate along the semiflow.
* `Lorenz63.exists_dist_flow_le`: continuous dependence on the initial state.
* `Lorenz63.lorenz_wellposed_dissipative`: the main theorem.
* `Lorenz63.lorenz_classical`: the main theorem at Lorenz's parameter values.
-/

@[expose] public section

namespace Lorenz63

open Set Metric Filter Topology

open scoped Manifold ContDiff NNReal

variable (p : Params)

/-! ### Smoothness of the field and a smooth cut-off -/

theorem contDiff_field {n : WithTop ℕ∞} : ContDiff ℝ n (field p) := by
  unfold field; fun_prop

theorem contDiff_V {n : WithTop ℕ∞} : ContDiff ℝ n (V p) := by
  unfold V; fun_prop

/-- The Lorenz field multiplied by a smooth cut-off: it equals the Lorenz field on `V ≤ c`
and vanishes on `V ≥ c + 1`. -/
noncomputable def cutoffField (c : ℝ) (u : State) : State :=
  Real.smoothTransition (c + 1 - V p u) • field p u

variable {p}

theorem cutoffField_of_le {c : ℝ} {u : State} (h : V p u ≤ c) :
    cutoffField p c u = field p u := by
  have h1 : Real.smoothTransition (c + 1 - V p u) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [cutoffField, h1, one_smul]

theorem cutoffField_of_ge {c : ℝ} {u : State} (h : c + 1 ≤ V p u) :
    cutoffField p c u = 0 := by
  have h1 : Real.smoothTransition (c + 1 - V p u) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [cutoffField, h1, zero_smul]

variable (p)

theorem contDiff_cutoffField (c : ℝ) : ContDiff ℝ 1 (cutoffField p c) := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact (hs.comp (contDiff_const.sub (contDiff_V p))).smul (contDiff_field p)

theorem hasCompactSupport_cutoffField (c : ℝ) : HasCompactSupport (cutoffField p c) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : State) (Real.sqrt (c + 1) + |p.ρ + p.σ|)) ?_
  intro u hu
  apply cutoffField_of_ge
  by_contra hcon
  apply hu
  rw [mem_closedBall_zero_iff]
  exact norm_le_of_V_le (not_le.mp hcon).le

/-- The cut-off field is globally Lipschitz. -/
theorem exists_lipschitzWith_cutoffField (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffField p c) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_cutoffField p c)
    (contDiff_cutoffField p c) one_ne_zero

/-- **Local Lipschitz bound.** The Lorenz field is Lipschitz on every sublevel set of `V`. -/
theorem exists_lipschitzOnWith_field (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field p) {u | V p u ≤ c} := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffField p c
  refine ⟨K, fun u hu v hv => ?_⟩
  have hu' : V p u ≤ c := hu
  have hv' : V p v ≤ c := hv
  rw [← cutoffField_of_le hu', ← cutoffField_of_le hv']
  exact hK u v

/-! ### Global integral curves of the cut-off field -/

/-- Picard–Lindelöf with a time step that is uniform in the initial point. -/
theorem exists_local_cutoff (c : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : State, ∃ γ : ℝ → State, γ 0 = x ∧
      IsIntegralCurveOn γ (fun _ ↦ cutoffField p c) (Ioo (-ε) ε) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffField p c
  obtain ⟨C, hC⟩ := (contDiff_cutoffField p c).continuous.bounded_above_of_compact_support
    (hasCompactSupport_cutoffField p c)
  have hL0 : (0 : ℝ) ≤ max C 0 + 1 := by positivity
  set L : ℝ≥0 := ⟨max C 0 + 1, hL0⟩ with hL
  have hLcoe : (L : ℝ) = max C 0 + 1 := rfl
  have hLpos : (0 : ℝ) < L := by rw [hLcoe]; positivity
  refine ⟨1 / L, by positivity, fun x => ?_⟩
  have ht0 : (0 : ℝ) ∈ Icc (-(1 / (L : ℝ))) (1 / L) :=
    ⟨by have : (0 : ℝ) < 1 / L := by positivity
        linarith, by positivity⟩
  have hPL : IsPicardLindelof (fun _ ↦ cutoffField p c) (tmin := -(1 / (L : ℝ)))
      (tmax := 1 / L) ⟨0, ht0⟩ x 1 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro y _
      rw [hLcoe]
      exact (hC y).trans ((le_max_left C 0).trans (by linarith))
    · exact hK.lipschitzOnWith
    · have h1 : (L : ℝ) * (1 / L) = 1 := mul_one_div_cancel hLpos.ne'
      simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero]
      exact h1.le
  obtain ⟨γ, h0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, fun t ht => (hγ t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self⟩

variable {p}

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- On a normed space, an integral curve in the sense of `IsIntegralCurveOn` is an integral
curve in the manifold sense. -/
theorem isMIntegralCurveOn_of_isIntegralCurveOn {γ : ℝ → E} {v : E → E}
    {s : Set ℝ} (h : IsIntegralCurveOn γ (fun _ ↦ v) s) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ v s := by
  intro t ht
  have h1 : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) s t := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact h t ht
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr h1

set_option backward.isDefEq.respectTransparency false in
/-- On a normed space, a global integral curve in the manifold sense has the expected
derivative at every time. -/
theorem hasDerivAt_of_isMIntegralCurve {γ : ℝ → E} {v : E → E}
    (h : IsMIntegralCurve (I := 𝓘(ℝ, E)) γ v) (t : ℝ) : HasDerivAt γ (v (γ t)) t := by
  have h1 : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (h t)
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at h1
  exact h1

set_option backward.isDefEq.respectTransparency false in
/-- **Uniform local existence implies global existence.** A `C¹` vector field on a complete
normed space whose local integral curves all live on a common interval `(-ε, ε)` has a
global integral curve through every point. This transfers Mathlib's manifold statement
`exists_isMIntegralCurve_of_isMIntegralCurveOn` to the vector-space setting. -/
theorem exists_global_of_uniform [CompleteSpace E] {v : E → E} (hv : ContDiff ℝ 1 v) {ε : ℝ}
    (hε : 0 < ε)
    (h : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ v) (Ioo (-ε) ε))
    (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  have hv' :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := E) (V := v) (n := 1)).mpr hv
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn (I := 𝓘(ℝ, E))
    hv' hε (fun x => by
      obtain ⟨γ, h0, hγ⟩ := h x
      exact ⟨γ, h0, isMIntegralCurveOn_of_isIntegralCurveOn hγ⟩) x
  exact ⟨γ, h0, hasDerivAt_of_isMIntegralCurve hγ⟩

end VectorSpace

/-! ### The barrier argument -/

/-- The derivative of `V` along an arbitrary differentiable curve. -/
theorem hasDerivWithinAt_V_of {γ : ℝ → State} {w : State} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ w s t) :
    HasDerivWithinAt (fun τ => V p (γ τ))
      (2 * (γ t).1 * w.1 + 2 * (γ t).2.1 * w.2.1 + 2 * ((γ t).2.2 - p.ρ - p.σ) * w.2.2)
      s t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  have h21 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (γ t).2)).comp_hasDerivWithinAt t h2
  have h22 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (γ t).2)).comp_hasDerivWithinAt t h2
  have hx : HasDerivWithinAt (fun τ => (γ τ).1) w.1 s t := h1
  have hy : HasDerivWithinAt (fun τ => (γ τ).2.1) w.2.1 s t := h21
  have hz : HasDerivWithinAt (fun τ => (γ τ).2.2) w.2.2 s t := h22
  have key := ((hx.pow 2).add (hy.pow 2)).add (((hz.sub_const p.ρ).sub_const p.σ).pow 2)
  refine HasDerivWithinAt.congr_deriv (f := fun τ => V p (γ τ)) key ?_
  push_cast
  ring

/-- **Barrier lemma.** A global integral curve of the cut-off field that starts in `V ≤ c`,
with `c > C_l`, stays in `V ≤ c` for all forward time. -/
theorem V_le_of_cutoff {l c : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hlσ : l ≤ p.σ) (hlβ : l < p.β)
    (hc : absorbingLevel p l < c) {γ : ℝ → State}
    (hγ : ∀ t, HasDerivAt γ (cutoffField p c (γ t)) t) (h0 : V p (γ 0) ≤ c) :
    ∀ t, 0 ≤ t → V p (γ t) ≤ c := by
  intro T hT
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => V p (γ t))
    (f' := fun t => 2 * (γ t).1 * (cutoffField p c (γ t)).1
      + 2 * (γ t).2.1 * (cutoffField p c (γ t)).2.1
      + 2 * ((γ t).2.2 - p.ρ - p.σ) * (cutoffField p c (γ t)).2.2)
    (a := 0) (b := T) (continuous_V.comp hcont).continuousOn
    (fun t _ => hasDerivWithinAt_V_of (hγ t).hasDerivWithinAt)
    (B := fun _ => c) (B' := fun _ => 0) h0 continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t _ heq => by
      have heq' : V p (γ t) = c := heq
      have hle := lieV_le p l hl0 hl1 hlσ hlβ (γ t)
      rw [heq'] at hle
      have hneg : -(2 * l) * (c - absorbingLevel p l) < 0 := by nlinarith
      rw [cutoffField_of_le heq'.le]
      exact lt_of_le_of_lt hle hneg)
  exact key ⟨hT, le_rfl⟩

variable (p)

/-! ### Global existence -/

/-- **Global existence.** For `σ, β > 0` and every initial state `u₀`, the Lorenz system has
a solution `γ` with `γ 0 = u₀`, differentiable with `γ' = F ∘ γ` at every time `t ≥ 0`. -/
theorem exists_forward_solution (hσ : 0 < p.σ) (hβ : 0 < p.β) (u₀ : State) :
    ∃ γ : ℝ → State, γ 0 = u₀ ∧ ∀ t, 0 ≤ t → HasDerivAt γ (field p (γ t)) t := by
  set c : ℝ := max (V p u₀) (absorbingLevel p (defaultRate p)) + 1 with hc
  obtain ⟨ε, hε, hloc⟩ := exists_local_cutoff p c
  obtain ⟨γ, h0, hγ⟩ := exists_global_of_uniform (contDiff_cutoffField p c) hε hloc u₀
  refine ⟨γ, h0, fun t ht => ?_⟩
  have hV : V p (γ t) ≤ c :=
    V_le_of_cutoff (defaultRate_pos hσ hβ) defaultRate_le_one defaultRate_le_σ
      (defaultRate_lt_β hβ)
      (by have := le_max_right (V p u₀) (absorbingLevel p (defaultRate p)); linarith) hγ
      (by rw [h0]; have := le_max_left (V p u₀) (absorbingLevel p (defaultRate p)); linarith)
      t ht
  rw [← cutoffField_of_le hV]
  exact hγ t

variable {p}

/-! ### Uniqueness -/

/-- **Uniqueness.** For `σ, β > 0`, two solutions on `[0, T]` with the same initial state
agree on `[0, T]`. -/
theorem SolvesOn.eqOn (hσ : 0 < p.σ) (hβ : 0 < p.β) {γ₁ γ₂ : ℝ → State} {T : ℝ}
    (h₁ : SolvesOn p γ₁ T) (h₂ : SolvesOn p γ₂ T) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  set c : ℝ := max (V p (γ₁ 0)) (absorbingLevel p (defaultRate p)) with hc
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field p c
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p)
    (s := fun _ => {u | V p u ≤ c}) (K := K) (fun _ _ => hK)
    h₁.continuousOn h₁.hasDerivWithinAt (fun t ht => ?_)
    h₂.continuousOn h₂.hasDerivWithinAt (fun t ht => ?_) h0
  · exact V_le_max_of_solvesOn h₁ (defaultRate_pos hσ hβ) defaultRate_le_one
      defaultRate_le_σ (defaultRate_lt_β hβ) t ⟨ht.1, ht.2.le⟩
  · have := V_le_max_of_solvesOn h₂ (defaultRate_pos hσ hβ) defaultRate_le_one
      defaultRate_le_σ (defaultRate_lt_β hβ) t ⟨ht.1, ht.2.le⟩
    rw [← h0] at this
    exact this

/-- Two forward solutions with the same initial state agree on `[0, ∞)`. -/
theorem IsForwardSolution.eqOn (hσ : 0 < p.σ) (hβ : 0 < p.β) {γ₁ γ₂ : ℝ → State}
    (h₁ : IsForwardSolution p γ₁) (h₂ : IsForwardSolution p γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ici 0) := fun t ht =>
  SolvesOn.eqOn hσ hβ (h₁.solvesOn t) (h₂.solvesOn t) h0 ⟨ht, le_rfl⟩

theorem isForwardSolution_of_hasDerivAt {γ : ℝ → State}
    (h : ∀ t, 0 ≤ t → HasDerivAt γ (field p (γ t)) t) : IsForwardSolution p γ :=
  fun t ht => (h t ht).hasDerivWithinAt

/-! ### The semiflow -/

variable (p)

open Classical in
/-- **The Lorenz semiflow.** For `σ, β > 0`, `flow p t u` is the state at time `t ≥ 0` of the
unique solution starting at `u`. (For other parameter values, and for `t < 0`, the value is
unspecified.) -/
noncomputable def flow (t : ℝ) (u : State) : State :=
  if h : 0 < p.σ ∧ 0 < p.β then Classical.choose (exists_forward_solution p h.1 h.2 u) t
  else u

variable {p}

theorem flow_eq_choose (hσ : 0 < p.σ) (hβ : 0 < p.β) (t : ℝ) (u : State) :
    flow p t u = Classical.choose (exists_forward_solution p hσ hβ u) t := by
  simp only [flow, hσ, hβ, and_self, ↓reduceDIte]

theorem flow_zero (hσ : 0 < p.σ) (hβ : 0 < p.β) (u : State) : flow p 0 u = u := by
  rw [flow_eq_choose hσ hβ]
  exact (Classical.choose_spec (exists_forward_solution p hσ hβ u)).1

/-- The semiflow solves the Lorenz system: `d/dt (flow p t u) = F (flow p t u)` for `t ≥ 0`. -/
theorem hasDerivAt_flow (hσ : 0 < p.σ) (hβ : 0 < p.β) (u : State) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ => flow p τ u) (field p (flow p t u)) t := by
  have hfun : (fun τ => flow p τ u) = Classical.choose (exists_forward_solution p hσ hβ u) :=
    funext fun τ => flow_eq_choose hσ hβ τ u
  rw [hfun, flow_eq_choose hσ hβ]
  exact (Classical.choose_spec (exists_forward_solution p hσ hβ u)).2 t ht

theorem isForwardSolution_flow (hσ : 0 < p.σ) (hβ : 0 < p.β) (u : State) :
    IsForwardSolution p (fun t => flow p t u) :=
  isForwardSolution_of_hasDerivAt fun _ ht => hasDerivAt_flow hσ hβ u ht

/-- Every forward solution is given by the semiflow. -/
theorem IsForwardSolution.eq_flow (hσ : 0 < p.σ) (hβ : 0 < p.β) {γ : ℝ → State}
    (hγ : IsForwardSolution p γ) {t : ℝ} (ht : 0 ≤ t) : γ t = flow p t (γ 0) :=
  IsForwardSolution.eqOn hσ hβ hγ (isForwardSolution_flow hσ hβ (γ 0))
    (flow_zero hσ hβ (γ 0)).symm ht

/-- **Semigroup property.** `flow (s + t) = flow s ∘ flow t` for `s, t ≥ 0`. -/
theorem flow_add (hσ : 0 < p.σ) (hβ : 0 < p.β) (u : State) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : flow p (s + t) u = flow p s (flow p t u) := by
  have hshift : IsForwardSolution p (fun τ => flow p (τ + t) u) :=
    isForwardSolution_of_hasDerivAt fun τ hτ =>
      (hasDerivAt_flow hσ hβ u (add_nonneg hτ ht)).comp_add_const τ t
  have h := hshift.eq_flow hσ hβ hs
  simpa using h

/-- **Absorbing ball for the semiflow.** For `0 < l ≤ min 1 σ`, `l < β` and `t ≥ 0`,

`V (flow p t u) ≤ C_l + (V u - C_l) e^{-2 l t}`. -/
theorem V_flow_le (hσ : 0 < p.σ) (hβ : 0 < p.β) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hlσ : l ≤ p.σ) (hlβ : l < p.β) (u : State) {t : ℝ} (ht : 0 ≤ t) :
    V p (flow p t u) ≤
      absorbingLevel p l + (V p u - absorbingLevel p l) * Real.exp (-(2 * l) * t) := by
  have h := V_le_of_solvesOn ((isForwardSolution_flow hσ hβ u).solvesOn t) hl0 hl1 hlσ hlβ t
    ⟨ht, le_rfl⟩
  simpa [flow_zero hσ hβ u] using h

/-- **Continuous dependence on the initial state.** On every sublevel set `V ≤ c` with
`c ≥ C_{l₀}` there is a constant `K` such that two trajectories starting in the set separate
at most like `e^{K t}`:

`dist (flow p t u) (flow p t v) ≤ dist u v * e^{K t}`. -/
theorem exists_dist_flow_le (hσ : 0 < p.σ) (hβ : 0 < p.β) {c : ℝ}
    (hc : absorbingLevel p (defaultRate p) ≤ c) :
    ∃ K : ℝ≥0, ∀ u v : State, V p u ≤ c → V p v ≤ c → ∀ t, 0 ≤ t →
      dist (flow p t u) (flow p t v) ≤ dist u v * Real.exp (K * t) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field p c
  refine ⟨K, fun u v hu hv t ht => ?_⟩
  have hsu := (isForwardSolution_flow hσ hβ u).solvesOn t
  have hsv := (isForwardSolution_flow hσ hβ v).solvesOn t
  have hinv : ∀ w : State, V p w ≤ c → ∀ τ ∈ Ico 0 t, flow p τ w ∈ {x | V p x ≤ c} :=
    fun w hw τ hτ =>
      V_le_of_le ((isForwardSolution_flow hσ hβ w).solvesOn t) (defaultRate_pos hσ hβ)
        defaultRate_le_one defaultRate_le_σ (defaultRate_lt_β hβ) hc
        (show V p (flow p 0 w) ≤ c by rw [flow_zero hσ hβ]; exact hw) τ ⟨hτ.1, hτ.2.le⟩
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => field p)
    (s := fun _ => {x | V p x ≤ c}) (K := K) (fun _ _ => hK)
    hsu.continuousOn hsu.hasDerivWithinAt (hinv u hu)
    hsv.continuousOn hsv.hasDerivWithinAt (hinv v hv)
    (δ := dist u v)
    (show dist (flow p 0 u) (flow p 0 v) ≤ dist u v by
      rw [flow_zero hσ hβ, flow_zero hσ hβ]) t ⟨ht, le_rfl⟩
  simpa using h

/-! ### Main theorems -/

/-- **Main theorem: the Lorenz system is globally well posed and dissipative.**

Let `σ, β > 0` and let `ρ` be any real number. For every initial state `u₀`:

1. there is a curve `γ` with `γ 0 = u₀` and `γ'(t) = F(γ(t))` for all `t ≥ 0`;
2. every forward solution starting at `u₀` coincides with `γ` on `[0, ∞)`;
3. for every `l` with `0 < l ≤ min 1 σ` and `l < β`, and all `t ≥ 0`,
   `V (γ t) ≤ C_l + (V u₀ - C_l) e^{-2 l t}` with `C_l = β² (ρ + σ)² / (4 l (β - l))`. -/
theorem lorenz_wellposed_dissipative (hσ : 0 < p.σ) (hβ : 0 < p.β) (u₀ : State) :
    ∃ γ : ℝ → State, γ 0 = u₀ ∧ (∀ t, 0 ≤ t → HasDerivAt γ (field p (γ t)) t) ∧
      (∀ γ' : ℝ → State, IsForwardSolution p γ' → γ' 0 = u₀ → EqOn γ' γ (Ici 0)) ∧
      ∀ l : ℝ, 0 < l → l ≤ 1 → l ≤ p.σ → l < p.β → ∀ t, 0 ≤ t →
        V p (γ t) ≤
          absorbingLevel p l + (V p u₀ - absorbingLevel p l) * Real.exp (-(2 * l) * t) := by
  refine ⟨fun t => flow p t u₀, flow_zero hσ hβ u₀, fun t ht => hasDerivAt_flow hσ hβ u₀ ht,
    fun γ' hγ' h0 => ?_, fun l hl0 hl1 hlσ hlβ t ht => V_flow_le hσ hβ hl0 hl1 hlσ hlβ u₀ ht⟩
  exact IsForwardSolution.eqOn hσ hβ hγ' (isForwardSolution_flow hσ hβ u₀)
    (h0.trans (flow_zero hσ hβ u₀).symm)

/-- **The main theorem at Lorenz's parameter values** `σ = 10`, `ρ = 28`, `β = 8/3`: for every
initial state `(x₀, y₀, z₀)` there is a unique forward solution, and it satisfies

`x² + y² + (z - 38)² ≤ 23104/15 + (x₀² + y₀² + (z₀ - 38)² - 23104/15) e^{-2 t}`

for all `t ≥ 0`. -/
theorem lorenz_classical (x₀ y₀ z₀ : ℝ) :
    ∃ γ : ℝ → State, γ 0 = (x₀, y₀, z₀) ∧
      (∀ t, 0 ≤ t → HasDerivAt γ (field classical (γ t)) t) ∧
      (∀ γ' : ℝ → State, IsForwardSolution classical γ' → γ' 0 = (x₀, y₀, z₀) →
        EqOn γ' γ (Ici 0)) ∧
      ∀ t, 0 ≤ t → (γ t).1 ^ 2 + (γ t).2.1 ^ 2 + ((γ t).2.2 - 38) ^ 2 ≤
        23104 / 15 + (x₀ ^ 2 + y₀ ^ 2 + (z₀ - 38) ^ 2 - 23104 / 15) * Real.exp (-2 * t) := by
  have hσ : 0 < classical.σ := by norm_num [classical]
  have hβ : 0 < classical.β := by norm_num [classical]
  obtain ⟨γ, h0, hγ, huniq, -⟩ := lorenz_wellposed_dissipative hσ hβ (x₀, y₀, z₀)
  refine ⟨γ, h0, hγ, huniq, fun t ht => ?_⟩
  have h := V_le_classical ((isForwardSolution_of_hasDerivAt hγ).solvesOn t) t ⟨ht, le_rfl⟩
  rw [h0] at h
  exact h

end Lorenz63
