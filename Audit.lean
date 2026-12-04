/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
import Lorenz63

/-!
# Axiom audit

Each block below asks Lean which axioms a theorem depends on and compares the answer with the
expected text. The build of this file fails if any listed theorem depends on `sorryAx` or on
any axiom other than the three standard axioms of Lean's logic used throughout Mathlib:
`propext`, `Classical.choice` and `Quot.sound`.

Run `lake build Audit` to execute the audit.
-/

set_option linter.style.longLine false

/-- info: 'Lorenz63.lorenz_wellposed_dissipative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.lorenz_wellposed_dissipative

/-- info: 'Lorenz63.lorenz_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.lorenz_classical

/-- info: 'Lorenz63.exists_forward_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_forward_solution

/-- info: 'Lorenz63.SolvesOn.eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.SolvesOn.eqOn

/-- info: 'Lorenz63.IsForwardSolution.eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.IsForwardSolution.eqOn

/-- info: 'Lorenz63.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.flow_zero

/-- info: 'Lorenz63.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.flow_add

/-- info: 'Lorenz63.hasDerivAt_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.hasDerivAt_flow

/-- info: 'Lorenz63.IsForwardSolution.eq_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.IsForwardSolution.eq_flow

/-- info: 'Lorenz63.exists_dist_flow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_dist_flow_le

/-- info: 'Lorenz63.lieV_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.lieV_identity

/-- info: 'Lorenz63.lieV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.lieV_le

/-- info: 'Lorenz63.exists_lieV_eq_zero_of_V_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_lieV_eq_zero_of_V_eq

/-- info: 'Lorenz63.not_forall_lieV_le_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.not_forall_lieV_le_of_lt

/-- info: 'Lorenz63.absorbingLevel_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.absorbingLevel_classical

/-- info: 'Lorenz63.V_le_of_solvesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.V_le_of_solvesOn

/-- info: 'Lorenz63.V_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.V_le_of_le

/-- info: 'Lorenz63.exists_absorbing_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_absorbing_time

/-- info: 'Lorenz63.eventually_V_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.eventually_V_le

/-- info: 'Lorenz63.IsForwardSolution.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.IsForwardSolution.bounded

/-- info: 'Lorenz63.parabola_le_of_solvesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.parabola_le_of_solvesOn

/-- info: 'Lorenz63.parabola_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.parabola_invariant

/-- info: 'Lorenz63.eventually_neg_le_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.eventually_neg_le_z

/-- info: 'Lorenz63.V_le_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.V_le_classical

/-- info: 'Lorenz63.energy_le_of_solvesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.energy_le_of_solvesOn

/-- info: 'Lorenz63.IsForwardSolution.tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.IsForwardSolution.tendsto_zero

/-- info: 'Lorenz63.field_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.field_eq_zero_iff

/-- info: 'Lorenz63.field_eq_zero_iff_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.field_eq_zero_iff_of_le_one

/-- info: 'Lorenz63.eqPlus_ne_eqMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.eqPlus_ne_eqMinus

/-- info: 'Lorenz63.field_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.field_reflect

/-- info: 'Lorenz63.IsForwardSolution.reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.IsForwardSolution.reflect

/-- info: 'Lorenz63.isForwardSolution_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.isForwardSolution_axis

/-- info: 'Lorenz63.field_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.field_add

/-- info: 'Lorenz63.hasFDerivAt_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.hasFDerivAt_field

/-- info: 'Lorenz63.trace_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.trace_jacobian

/-- info: 'Lorenz63.charDet_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.charDet_zero

/-- info: 'Lorenz63.re_neg_of_charDet_zero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.re_neg_of_charDet_zero_eq_zero

/-- info: 'Lorenz63.exists_pos_eigenvalue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_pos_eigenvalue_zero

/-- info: 'Lorenz63.charDet_eqPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.charDet_eqPlus

/-- info: 'Lorenz63.charDet_eqMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.charDet_eqMinus

/-- info: 'Lorenz63.routhHurwitz_iff_lt_hopfThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.routhHurwitz_iff_lt_hopfThreshold

/-- info: 'Lorenz63.re_neg_of_charDet_eqPlus_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.re_neg_of_charDet_eqPlus_eq_zero

/-- info: 'Lorenz63.re_neg_of_charDet_eqMinus_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.re_neg_of_charDet_eqMinus_eq_zero

/-- info: 'Lorenz63.exists_imaginary_eigenvalue_hopf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_imaginary_eigenvalue_hopf

/-- info: 'Lorenz63.exists_re_pos_eigenvalue_eqPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_re_pos_eigenvalue_eqPlus

/-- info: 'Lorenz63.hopfThreshold_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.hopfThreshold_classical

/-- info: 'Lorenz63.exists_re_pos_eigenvalue_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_re_pos_eigenvalue_classical

/-- info: 'Lorenz63.re_neg_of_cubic_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.re_neg_of_cubic_root

/-- info: 'Lorenz63.exists_re_pos_cubic_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_re_pos_cubic_root

/-- info: 'Lorenz63.exists_re_pos_eigenvalue_eqMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_re_pos_eigenvalue_eqMinus

/-- info: 'Lorenz63.routhHurwitz_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.routhHurwitz_of_le

/-- info: 'Lorenz63.hopfThreshold_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.hopfThreshold_lt_iff

/-- info: 'Lorenz63.exists_imaginary_eigenvalue_hopf_eqMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_imaginary_eigenvalue_hopf_eqMinus

/-- info: 'Lorenz63.exists_re_pos_eigenvalue_classical_eqMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_re_pos_eigenvalue_classical_eqMinus

/-- info: 'Lorenz63.le_of_deriv_right_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.le_of_deriv_right_le

/-- info: 'Lorenz63.ge_of_deriv_right_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.ge_of_deriv_right_ge

/-- info: 'Lorenz63.exists_global_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.exists_global_of_uniform

/-- info: 'Lorenz63.charDet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.charDet_eq

/-- info: 'Lorenz63.cubic_hopf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.cubic_hopf

/-- info: 'Lorenz63.energy_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lorenz63.energy_deriv_le
