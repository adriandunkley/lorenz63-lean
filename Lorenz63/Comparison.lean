/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Mathlib

/-!
# A scalar comparison lemma

If a continuous function `W` on `[0, T]` has a right derivative `W'` on `[0, T)` with
`W' ≤ -l (W - c)`, then `W t ≤ c + (W 0 - c) e^{-l t}`. This is the linear Grönwall
inequality in the form needed for dissipation estimates: no sign condition on `l` or `c` is
required, and only right derivatives are used.

The proof applies Mathlib's `image_le_of_deriv_right_le_deriv_boundary` to the function
`t ↦ (W t - c) e^{l t}`, whose right derivative is non-positive.
-/

@[expose] public section

namespace Lorenz63

open Set

/-- **Linear comparison lemma (upper bound).** -/
theorem le_of_deriv_right_le {W W' : ℝ → ℝ} {l c T : ℝ}
    (hW : ContinuousOn W (Icc 0 T))
    (hW' : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (W' t) (Ici t) t)
    (hle : ∀ t ∈ Ico 0 T, W' t ≤ -l * (W t - c)) :
    ∀ t ∈ Icc 0 T, W t ≤ c + (W 0 - c) * Real.exp (-l * t) := by
  have key : ∀ t ∈ Icc 0 T,
      (W t - c) * Real.exp (l * t) ≤ (W 0 - c) * Real.exp (l * 0) := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun t => (W t - c) * Real.exp (l * t))
      (f' := fun t => W' t * Real.exp (l * t) + (W t - c) * (Real.exp (l * t) * l))
      (B := fun _ => (W 0 - c) * Real.exp (l * 0)) (B' := fun _ => 0)
      ?_ ?_ le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _) ?_
    · exact (hW.sub continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
    · intro t ht
      have h1 : HasDerivWithinAt (fun t => W t - c) (W' t) (Ici t) t :=
        (hW' t ht).sub_const c
      have h2 : HasDerivWithinAt (fun t => Real.exp (l * t)) (Real.exp (l * t) * l)
          (Ici t) t := by
        have h := ((hasDerivAt_id t).const_mul l).exp
        simpa using h.hasDerivWithinAt
      exact h1.mul h2
    · intro t ht
      have h := hle t ht
      have hpos := Real.exp_pos (l * t)
      have hrw : W' t * Real.exp (l * t) + (W t - c) * (Real.exp (l * t) * l)
          = Real.exp (l * t) * (W' t + l * (W t - c)) := by ring
      change W' t * Real.exp (l * t) + (W t - c) * (Real.exp (l * t) * l) ≤ 0
      rw [hrw]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
  intro t ht
  have h := key t ht
  have hinv : Real.exp (l * t) * Real.exp (-l * t) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : W t - c = (W t - c) * Real.exp (l * t) * Real.exp (-l * t) := by
    rw [mul_assoc, hinv, mul_one]
  have h2 : (W t - c) * Real.exp (l * t) * Real.exp (-l * t)
      ≤ (W 0 - c) * Real.exp (l * 0) * Real.exp (-l * t) :=
    mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  simp only [mul_zero, Real.exp_zero, mul_one] at h2
  linarith

/-- **Linear comparison lemma (lower bound).** -/
theorem ge_of_deriv_right_ge {W W' : ℝ → ℝ} {l c T : ℝ}
    (hW : ContinuousOn W (Icc 0 T))
    (hW' : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (W' t) (Ici t) t)
    (hge : ∀ t ∈ Ico 0 T, -l * (W t - c) ≤ W' t) :
    ∀ t ∈ Icc 0 T, c + (W 0 - c) * Real.exp (-l * t) ≤ W t := by
  intro t ht
  have h : -W t ≤ -c + (-W 0 - -c) * Real.exp (-l * t) :=
    le_of_deriv_right_le (W := fun t => -W t) (W' := fun t => -W' t) (l := l)
      (c := -c) hW.neg (fun t ht => (hW' t ht).neg)
      (fun t ht => by
        have := hge t ht
        linarith) t ht
  linarith

end Lorenz63
