# Lean formalization

The definitions, theorems, propositions, lemmas, corollaries and remarks of [arXiv:2612.16109v1](https://arxiv.org/abs/2612.16109v1) are stated and proved here in Lean 4 with Mathlib, together with the displayed steps of the proofs in the appendices. The examples behind Theorems 4.3 and 6.5 and Proposition 5.2 are the ones constructed in the paper. There is no `sorry`, and every declaration depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Not formalized:** the spiral example cited in Section 3.3 (see the companion note), the numerical experiments in Section 7, and the remark on `O(d³)` cost per iteration in Section 2.3.

## Build

Install [elan](https://github.com/leanprover/elan), then run in this folder:

```bash
lake exe cache get
lake build
```

The Lean version (4.33.0) and the Mathlib commit are pinned. To see which axioms a result uses, save this as `Check.lean` and run `lake env lean Check.lean`:

```lean
import FisherRaoGVI
open FisherRaoGVI

#print axioms flow_hessian_init
#print axioms fixed_step_sharp
#print axioms stochastic_convergence
#print axioms local_sharp_dimension
```

## Where to start

- [Basic.lean](FisherRaoGVI/Basic.lean) has the definitions of Section 2: curvature assumption, objective, metric, flow, both updates, and `kappaAff`.
- [Main.lean](FisherRaoGVI/Main.lean) has Theorems 3.4, 4.1 and 4.2.

## Results

All names are in the namespace `FisherRaoGVI`.

| Paper | Lean |
|---|---|
| Theorem 1.1 | `flow_hessian_init` ([Main](FisherRaoGVI/Main.lean)), `globalTime_le_hessian_init` ([ConvergenceComplements](FisherRaoGVI/ConvergenceComplements.lean)) |
| Theorem 1.2 | `riem_hessian_init`, `breg_hessian_init` ([Main](FisherRaoGVI/Main.lean)), `globalCount_hessian_init` ([ConvergenceComplements](FisherRaoGVI/ConvergenceComplements.lean)) |
| Theorems 1.3 and 5.3 | `stochastic_convergence`, `stochastic_complexity` ([Stochastic](FisherRaoGVI/Stochastic.lean)), `stochastic_complexity_integrable` ([InvarianceComplements](FisherRaoGVI/InvarianceComplements.lean)) |
| Theorem 1.4 | `local_rates` ([Complements](FisherRaoGVI/Complements.lean)) |
| Remark 2.2 | `riemHess_indefinite` ([Remarks](FisherRaoGVI/Remarks.lean)), `not_geodesically_convex` ([RemarkSupplement](FisherRaoGVI/RemarkSupplement.lean)) |
| Proposition 2.3 | `objective_pull`, `isFlow_pull`, `riemUpdate_iterate_pull`, `bregUpdate_iterate_pull` ([Affine](FisherRaoGVI/Affine.lean)), `metricInner_pull` ([Complements](FisherRaoGVI/Complements.lean)) |
| Definition 2.4, Proposition 2.5, (2.14) | `kappaAff_isLeast` ([ConditionNumbers](FisherRaoGVI/ConditionNumbers.lean)), `kappaAff_pull`, `exists_kappaAff` ([Kappa](FisherRaoGVI/Kappa.lean)), `kappa_comparison` ([Main](FisherRaoGVI/Main.lean)) |
| Lemma 3.1 | `flow_cov_bounds`, `flow_cov_band` ([Complements](FisherRaoGVI/Complements.lean)) |
| Remark 3.2 | `flow_cov_recovery_optimal`, `gaussian_gap_eq`, `gaussian_globalTime_ge` ([ConvergenceComplements](FisherRaoGVI/ConvergenceComplements.lean)), `gaussian_recovery_normalized` ([InvarianceComplements](FisherRaoGVI/InvarianceComplements.lean)) |
| Lemma 3.3 | `gradient_domination` ([Optimum](FisherRaoGVI/Optimum.lean)) |
| Theorem 3.4 | `flow_hessian_init`, `flow_arbitrary_init`, `flow_time` ([Main](FisherRaoGVI/Main.lean)), `globalTime_le` ([ConvergenceComplements](FisherRaoGVI/ConvergenceComplements.lean)) |
| Theorem 4.1 | `riem_hessian_init`, `breg_hessian_init` ([Main](FisherRaoGVI/Main.lean)) |
| Theorem 4.2 | `riem_arbitrary_init`, `breg_arbitrary_init` ([Main](FisherRaoGVI/Main.lean)), `globalCount_le` ([ConvergenceComplements](FisherRaoGVI/ConvergenceComplements.lean)) |
| Theorem 4.3 | `fixed_step_sharp`, `fixed_step_iterations`, `fixedStepV_sharp` ([FixedStepExample](FisherRaoGVI/FixedStepExample.lean)) |
| Proposition 5.1 | `samplingVar_plain_le`, `samplingVar_stl_le`, `samplingVar_sub` ([Sampling](FisherRaoGVI/Sampling.lean)) |
| Proposition 5.2 | `hessVar_le`, `hessVar_optimal` ([HessianVariance](FisherRaoGVI/HessianVariance.lean)), `hessianSharpV_sharp` ([HessianExample](FisherRaoGVI/HessianExample.lean)) |
| Theorem 6.1 | `spectral_comparison`, `gammaStar_gt`, `local_spectral_bounds`, `local_spectral_condition` ([LocalSpectral](FisherRaoGVI/LocalSpectral.lean)) |
| Remark 6.2 | `eigenvalue_comparison_original`, `isBWFlow_preconditioned_iff`, `bw_extreme_eigenvalues` ([BuresGradient](FisherRaoGVI/BuresGradient.lean)) |
| Corollaries 6.3 and 6.4, Proposition D.5 | `local_convergence`, `local_flow_rate`, `local_flow_rate_optimal`, `threshold_sufficient` ([LocalConvergence](FisherRaoGVI/LocalConvergence.lean)), `flow_gap_ratio` ([LocalComplements](FisherRaoGVI/LocalComplements.lean)) |
| Theorem 6.5 | `local_sharp_dimension`, `local_sharp_conditioning`, and for the potentials of Appendix D.4 `sharp_dimension`, `sharp_conditioning` ([SharpRates](FisherRaoGVI/SharpRates.lean)) |
| Corollary 6.6, Remark 6.7 | `sharp_steps_dimension`, `sharp_steps_conditioning`, `no_uniform_step_dimension`, `no_uniform_step_conditioning` ([SharpRates](FisherRaoGVI/SharpRates.lean)); for general targets `bestRate_deficit`, `iteration_count`, `stable_step_le` ([LocalDeficit](FisherRaoGVI/LocalDeficit.lean)); `iteration_count` assumes that `Λ⋆/γ⋆` is at least a numerical constant |
| Lemma B.1 | `riem_cov_le`, `breg_cov_le`, `riem_cov_band`, `breg_cov_band` ([Complements](FisherRaoGVI/Complements.lean)) |
| Lemma B.2 | `retraction_smoothness` ([Complements](FisherRaoGVI/Complements.lean)) |
| Lemmas B.3, B.4 and B.5 | `riemUpdate_descent`, `bregUpdate_descent`, `bregUpdate_size` ([Descent](FisherRaoGVI/Descent.lean)) |
| Proposition C.1 | `algorithm_law_pull`, `algorithm_joint_law_pull` ([SamplingExamples](FisherRaoGVI/SamplingExamples.lean)), `sampledIter_pull` ([Equivariance](FisherRaoGVI/Equivariance.lean)) |
| Lemma C.2 | `sampled_riem_descent`, `sampled_breg_descent` ([SampledDescent](FisherRaoGVI/SampledDescent.lean)) |
| Lemma D.1 | `weighted_hessian_moment` ([WeightedHessian](FisherRaoGVI/WeightedHessian.lean)) |
| Proposition D.2 | `updateMap_hasFDerivAt`, `LKL_symmetric`, `LKL_spectrum` ([LinearizedUpdates](FisherRaoGVI/LinearizedUpdates.lean)) |
| Lemma D.3 | `gap_lower` ([LocalGap](FisherRaoGVI/LocalGap.lean)) |
| Lemma D.4 | `hessian_variation` ([HessianVariation](FisherRaoGVI/HessianVariation.lean)) |

The existence and uniqueness of the optimal Gaussian (`existsUnique_optimal` in [Main](FisherRaoGVI/Main.lean)) and of the flow for all time (`exists_flow`, `flow_unique` in [Existence](FisherRaoGVI/Existence.lean)) are also proved.

## Text and proofs

| Part of the paper | Files |
|---|---|
| Sections 1 and 2: Fisher metric, gradient, retraction, mirror map, condition numbers, target covariance | [Objective](FisherRaoGVI/Objective.lean), [RetractionGeometry](FisherRaoGVI/RetractionGeometry.lean), [KLExpansion](FisherRaoGVI/KLExpansion.lean), [MirrorMap](FisherRaoGVI/MirrorMap.lean), [Regularity](FisherRaoGVI/Regularity.lean), [ConditionNumbers](FisherRaoGVI/ConditionNumbers.lean), [BrascampLieb](FisherRaoGVI/BrascampLieb.lean), [TargetCovariance](FisherRaoGVI/TargetCovariance.lean), [ReferenceExample](FisherRaoGVI/ReferenceExample.lean), [InvarianceComplements](FisherRaoGVI/InvarianceComplements.lean) |
| Sections 3 and 4, Appendices A and B | [ConvergenceComplements](FisherRaoGVI/ConvergenceComplements.lean), [RootProofSteps](FisherRaoGVI/RootProofSteps.lean), [GlobalProofSteps](FisherRaoGVI/GlobalProofSteps.lean), [FixedStepExample](FisherRaoGVI/FixedStepExample.lean), [FixedStepEstimates](FisherRaoGVI/FixedStepEstimates.lean) |
| Section 5, Appendix C | [SamplingExamples](FisherRaoGVI/SamplingExamples.lean), [StochasticProofSteps](FisherRaoGVI/StochasticProofSteps.lean), [SampledDescentSteps](FisherRaoGVI/SampledDescentSteps.lean), [HessianExample](FisherRaoGVI/HessianExample.lean), [HessianExampleSteps](FisherRaoGVI/HessianExampleSteps.lean) |
| Section 6, Appendices D.1 to D.3 | [LocalComplements](FisherRaoGVI/LocalComplements.lean), [LocalIdentities](FisherRaoGVI/LocalIdentities.lean), [LocalProofSteps](FisherRaoGVI/LocalProofSteps.lean), [BuresGradient](FisherRaoGVI/BuresGradient.lean) |
| Appendix D.4: the shell and the bump | [ShellDefs](FisherRaoGVI/ShellDefs.lean), [ShellRadial](FisherRaoGVI/ShellRadial.lean), [ShellPotential](FisherRaoGVI/ShellPotential.lean), [ShellGeometry](FisherRaoGVI/ShellGeometry.lean), [ShellSpectral](FisherRaoGVI/ShellSpectral.lean), [ShellSpectralSteps](FisherRaoGVI/ShellSpectralSteps.lean), [SharpRates](FisherRaoGVI/SharpRates.lean) |

## How the statements are written

- `x ≍ y` is `Comparable c x y`, that is `y / c ≤ x ≤ c y`, with `c` chosen before the variables it must not depend on. An `O(·)` bound has an explicit constant.
- An expansion with remainder `o(ε)` is stated as a value and a derivative at `ε = 0`, or with Mathlib's `=o`.
- The displayed steps of a proof are separate theorems. The Lean proof of the result itself does not always pass through them: Lemmas D.1 and D.4 and the scalar inequality (B.5) are proved by a different route.

## How this was made

The Lean statements and proofs were written by Claude (Anthropic) from the TeX source of the paper. Separate AI agents compared the statements with the paper.
