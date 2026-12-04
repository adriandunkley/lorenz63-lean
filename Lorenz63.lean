/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Lorenz63.Basic
public import Lorenz63.Comparison
public import Lorenz63.Dissipative
public import Lorenz63.Stability
public import Lorenz63.Equilibria
public import Lorenz63.Linearization
public import Lorenz63.Existence

/-!
# Lorenz63

A machine-checked account of the analytic core of Lorenz's 1963 paper
"Deterministic Nonperiodic Flow": global well-posedness, the absorbing ball, global stability
of the rest state below the onset of convection, the equilibria, and the linear stability
thresholds, including the threshold Rayleigh number `470 / 19`.

The main theorem is `Lorenz63.lorenz_wellposed_dissipative` in `Lorenz63.Existence`.
-/
