# Lorenz63 proof and manuscript review

Review date: 4 December 2026. Author: Adrian Dunkley. This is an internal technical and editorial review, not external peer review.

The original v5 Lean development compiles with its pinned compiler and Mathlib revision. The build accepts all 108 theorem declarations and the executable 60-theorem axiom audit. The review found errors in the manuscript's interpretation and reporting. The formal theorem statements passed. The revised manuscript corrects those errors while retaining the original Lean sources byte for byte.

## Material inspected

The review used the exact `lorenz63-lean-v5.zip` and `lorenz63-arxiv-source-v5.tar.gz` from the author's supplied folder. The two archives contain identical manuscript source. The inspection covered the seven Lean modules, their root import, `Audit.lean`, the toolchain and dependency manifest, both Python validation scripts, saved numerical output, both figures, the full LaTeX manuscript and its rendered PDF, the workflow, licence and citation metadata. The original source package and PDF are retained in Git history.

The checked configuration is Lean `4.37.0-rc2`, compiler commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`, and Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The Python checks used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and Matplotlib 3.10.8. Direct package versions are recorded in `validation/requirements-lock.txt`.

## Proof assessment

The vector field is the intended three-dimensional Lorenz system. Its coordinates, parameter positions and equilibrium definitions agree with the equations in the paper. The product-space norm is the maximum norm; the shifted quadratic function describes Euclidean balls. The revision now states that distinction at the result statement.

The shifted energy identity cancels the cubic terms exactly. The restrictions on the rate make the three square coefficients non-positive and the denominator positive. The scalar comparison lemma then gives the exponential bound for an already existing solution. This estimate does not assume the global existence conclusion.

Global existence uses a smooth compactly supported cut-off of the field. Compact support and continuous differentiability supply boundedness and global Lipschitz continuity in this finite-dimensional space. The local solution interval is uniform over initial states. The Banach-space bridge invokes Mathlib's existing uniform-time manifold theorem; it does not assume the Lorenz solution exists globally. The strict barrier level keeps the constructed solution where the cut-off field equals the original field. This removes a possible circularity between boundedness and continuation.

Uniqueness follows by bounding two finite-interval solutions in a common sublevel set and applying a Lipschitz uniqueness theorem there. The chosen global solutions consequently define a semiflow independent of the choice of witness. Continuous dependence is proved on bounded invariant sublevels, with an existential, non-explicit Lipschitz constant.

The equilibrium classification has the necessary assumptions on sigma and beta. The quadratic and cubic root arguments correctly distinguish a stable spectrum from a root with positive real part. The instability threshold requires sigma greater than beta plus one. A purely imaginary pair at the threshold is a spectral statement. It does not by itself establish a nonlinear Hopf bifurcation.

The optimality witness establishes the smallest constant for the stated differential inequality at rate one and the specified quadratic function. It does not establish a globally smallest trapping region among all possible Lyapunov functions.

The compiler accepted every proof without warnings. The guarded axiom audit accepted exactly `propext`, `Classical.choice` and `Quot.sound` for its 60 named declarations. Source inspection found no proof placeholder, added axiom, `native_decide`, external implementation override or unsafe proof construction in the project proof files. Kernel replay results are recorded separately in `kernel-replay.json`. Replay checks the project modules against their imports; a complete reconstruction and fresh replay of every imported Mathlib declaration was not performed.

## Findings and corrections

| ID | Severity | Original location | Finding | Applied correction and evidence |
| --- | --- | --- | --- | --- |
| L01 | Major | Abstract and README introduction | The threshold summary omitted sigma > beta + 1 and the existence range rho > 1 for the convective equilibria. | Restored both conditions from `Linearization.lean`. Preserved the restriction to linear stability. |
| L02 | Major | Absorbing-ball corollary and Figure 1 caption | An asymptotic envelope was described as establishing finite entry into its limiting closed ball. | Distinguished forward invariance at level C from finite absorption into each level C + epsilon. `exists_absorbing_time` explicitly requires epsilon > 0. |
| L03 | Major | Remark after the linearization theorem | General radius formulas could be negative when rho + sigma < 0. | Replaced rho + sigma by its absolute value in the radii. The level depends on its square. |
| L04 | Major | Final discussion paragraph | Literal eventual entry into z >= 0 for every initial state conflicts with the explicit negative-axis solution in the same development. | Added the counterexample z(t) = z0 exp(-beta t), z0 < 0. Stated the proved eventual z >= -epsilon conclusion precisely. |
| L05 | Major | Numerical validation and Python result fields | The paper conflated integration tolerances, scaled inequality residuals and an unscaled logarithmic energy residual. | Defined each residual, recorded the separate 1e-6 pass thresholds and the 1e-14 energy floor, and separated the JSON fields. |
| L06 | Major | Numerical validation script and CI | A failed inequality or spectral check could be printed while the script still exited successfully. | Added a combined pass condition and a nonzero exit on failure. Included the boundary-case script in CI. |
| L07 | Major | Abstract and localization caption | A bare parabolic-region statement could be read as a bound from arbitrary initial states at every time. | Made forward invariance conditional on the initial state; retained the general time-dependent lower bound and asymptotic conclusion. |
| L08 | Minor | Limits paragraph and README | The statement that rho = 1 was outside scope was too broad. | Global existence and dissipativity include rho = 1; the formalized nonlinear convergence result excludes it. |
| L09 | Major | Introduction and related work | Universal trajectory wording ignored equilibria, and an incomplete search was used for a broad priority assertion. | Described Lorenz's numerical trajectories without a universal claim. Replaced the priority assertion with comparisons to identified primary work. |
| L10 | Minor | Norm convention and main result | Readers could interpret the continuous-dependence norm as Euclidean. | Defined the maximum-norm convention before the theorem and distinguished the Euclidean geometry of V. |
| L11 | Minor | Proposed applications | Agreement with a trapping envelope was presented too close to a guarantee of emulator accuracy. | Explained that agreement is a consistency check, while a violation must exceed a separately justified approximation allowance. |
| L12 | Minor | Related work and transfer discussion | General ODE theory already in Mathlib and requirements for extending the proof needed clearer attribution. | Identified the Banach-space result as a transfer of an existing theorem and made extension assumptions explicit. |
| L13 | Minor | Abstract, introduction and section labels | Historical generalizations, an open-problem aside and repeated trust explanations slowed the argument. | Rewrote the abstract around the checked results, removed the aside and shortened commentary. |
| R01 | Major | Rendered Lean excerpts | The available PDF engine dropped Unicode mathematical characters from the code listings. | Added portable LaTeX math escapes within the two displayed excerpts and inspected the restored glyphs. Actual Lean source files are unchanged. |
| L14 | Minor | PDF metadata and AI declaration | The PDF author metadata was empty; the original disclosure did not cover this review. | Set Adrian Dunkley as PDF author and retained the original Claude disclosure while adding the subsequent ChatGPT review assistance. |

All corrections are within the requested proof, methodology and writing review. No theorem statement or proof term was altered. The change in the reported parabolic numerical residual reflects the reproduced run, not an alteration of the theorem or silent substitution of the original result.

## Computational evidence

The 17 symbolic identities all agree with independent SymPy recomputation. These include the dissipation identity, optimality witness, energy and parabolic derivatives, characteristic determinants, threshold factorization, cubic-root reductions, exact Taylor remainder and the two rational constants.

The seeded 400-trajectory run passes all comparisons. It checks 1,600 dissipation-bound cases, 375 parabolic-bound cases and 400 energy-bound cases, including 105 in the decay regime. The largest scaled excesses are approximately 2.23e-14 for V and 3.99e-11 for the parabolic inequality. The maximum log-energy excess is zero after the documented energy-floor exclusion. These are finite-grid consistency checks. They do not replace exact proof or bound the solver's global numerical error.

All 200 sampled spectral triples have a negative leading real part below the threshold, a near-zero leading real part at the threshold and a positive one above it. The negative, threshold and positive cases use the exact parameter construction in the script. The finite sample does not establish a theorem by itself.

The additional 12 deterministic cases cover rho below -1, zero shift rho = -sigma, small positive parameters, rho = 1, beta = 2 sigma, sigma = beta + 1, sigma < beta + 1, the zero equilibrium and a negative-axis solution. They pass on their stated finite grid. Their exact parameters and residuals are in `validation/edge-results.json`.

## Literature and contribution

The contribution is a Lean formalization of classical analytic Lorenz results and a reusable interface to existing continuation machinery. The work does not introduce new Lorenz mathematics. The strongest contribution is the connected, parametric chain from existence through dissipativity and semiflow properties to eigenvalue location.

The related-work comparisons were checked against Wang, Mischaikow and Gameiro's [radii-polynomial paper](https://arxiv.org/html/2610.02335v2), especially Theorem 5.4; Doll and Shames' [control-theory paper](https://arxiv.org/html/2607.19727v1); Cassie's [Lyapunov library documentation](https://github.com/velvetmonkey/lyapunov-odes-lean); and Immler's [verified ODE solver article](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044317/). The first certifies a local Lorenz initial-value problem in a specified trajectory ball. The latter works cover different general stability results or validated numerical computations. These comparisons do not certify priority across all repositories and proof assistants.

The finite-entry wording attributed to Sparrow was checked in Section 4 of Giacomini and Neukirch's [primary paper](https://arxiv.org/pdf/chao-dyn/9702016). Its literal all-initial-state reading needs qualification because of the axis solution. The revision preserves the attribution while showing the relevant counterexample.

The continuation bridge was checked against the pinned Mathlib source `Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean`. That source identifies Lee's Lemma 9.15 and exposes the exact theorem used here. The remaining classical bibliography was checked selectively for identity and relevance; a page-by-page audit of all cited books and a systematic exhaustive novelty search were not performed.

For the Physics AI research programme, this is a supporting formal-methods output. Its connection is to certified dynamics and invariant-region checks for reduced climate models. The present result is not a validated regional weather or climate forecast, and institutional doctoral eligibility has not been assessed.

## Editorial measurement

The original was scored before rewriting, using the frozen HG2-1.0 editorial rubric. The same extraction rule and weights apply to the revision: title through the acknowledgements, including the abstract, headings, theorem prose, captions and disclosures; the bibliography is excluded from the score but inspected separately. Mathematical notation and code listings are retained in the saved extraction and checked for fidelity rather than treated as stylistic defects.

The editorial pattern score is **25/100 before revision and 5/100 after revision**, where lower is better. This is an editorial pattern score, not a probability of AI authorship. A mild repeated scope sentence remains in the limitations paragraph. The baseline and final excerpts, hashes, severity ratings and arithmetic are recorded in `editorial-audit.json`. Lexical checks and full-text reading were completed separately; a banned-word count alone was not used as a score. The active writing rules were read from the author's current tracker dated 30 November 2026.

No external AI-text detector was used. The original AI-use statement remains visible. Sole authorship and sole recorded Git contribution do not mean that no software or AI assistance was used.

## Release scope and remaining limits

The repository includes the manuscript source, PDF, figures, original Lean proof, reproducibility scripts and this review record. The full mathematical result set is supported by the executed build and statement review. A target-journal compliance assessment, author submission declarations, and independent human specialist review have not been completed. This review does not imply journal acceptance or arXiv submission.

No additional experiment is required to support the existing formal statements. Extending the statements to a nonlinear Hopf theorem, a chaos result, a different parameter domain or another physical system would require new proof work. A stable-toolchain rebuild is an optional compatibility check; the currently tested release candidate and dependency commit remain pinned.
