module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Basic
public import FisherRaoGVI.ConditionNumbers
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.LocalComplements
public import FisherRaoGVI.LocalConvergence
public import FisherRaoGVI.LocalDeficit
public import FisherRaoGVI.LocalDefs
public import FisherRaoGVI.LocalGap
public import FisherRaoGVI.LocalIdentities
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Regularity
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Stein
public import FisherRaoGVI.WeightedHessian
public import Mathlib.Tactic

/-! # Displayed steps in the proofs of Theorem 6.1, Propositions D.2 and D.5, Lemma D.3 and
Corollary 6.6

Coordinates are `C⋆`-normalized, `a⋆ = (0, I)`. Every link of a displayed chain is stated, and each
`≲` of the paper has a numerical constant. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} [NeZero d] {V : Vec d → ℝ}

open LocalConvergenceAux LocalComplementsAux

/-! ## Theorem 6.1: the quadratic form against the norm -/

namespace LocalProofStepsAux

/-- `E[(XZ)ᵀ ∇²V(Z) (XZ)] ≤ 32 m ‖X‖_F²` with the minimum `m ≥ 0` of Theorem 6.1. -/
theorem moment_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {X : Mat d} (hX : X.IsSymm) :
    0 ≤ min (betaRel V 1) (Real.log (4 * betaRel V 1) + √(d * Real.log (4 * betaRel V 1))) ∧
      ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d ≤
        32 * min (betaRel V 1) (Real.log (4 * betaRel V 1)
          + √(d * Real.log (4 * betaRel V 1))) * frobSq X := by
  have hβ := (LocalSpectralAux.rel_one hV ho).2
  have hl : 0 ≤ Real.log (4 * betaRel V 1) := Real.log_nonneg (by linarith)
  have hm : 0 ≤ min (betaRel V 1)
      (Real.log (4 * betaRel V 1) + √(d * Real.log (4 * betaRel V 1))) :=
    le_min (by linarith) (by positivity)
  refine ⟨hm, (weighted_hessian_moment hV ho hX).trans
    (mul_le_mul_of_nonneg_right ?_ (frobSq_nonneg X))⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 32)]
  exact min_le_min_right _ (by linarith)

end LocalProofStepsAux

open LocalProofStepsAux

/-- Proof of Theorem 6.1, the chain bounding `‖(u, X)‖_⋆²` by `Q_⋆(u, X)`, with
`b = E[∇²V(Z) X Z]`, `W = E[(XZ)ᵀ ∇²V(Z) (XZ)]` and the constant `64`. -/
theorem norm_sq_le_quadratic_chain (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d)
    {b : Vec d} {W : ℝ} (hb : b = ∫ z, act (hess V z) (act ξ.mat z) ∂stdG d)
    (hW : W = ∫ z, inner ℝ (act ξ.mat z) (act (hess V z) (act ξ.mat z)) ∂stdG d) :
    ‖ξ‖ ^ 2 ≤ 2 * ‖ξ.vec + (1 / 2 : ℝ) • b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 + 1 / 2 * frobSq ξ.mat ∧
      2 * ‖ξ.vec + (1 / 2 : ℝ) • b‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 + 1 / 2 * frobSq ξ.mat ≤
        2 * inner ℝ (Lstar V ξ) ξ + 1 / 2 * W + 1 / 2 * frobSq ξ.mat ∧
      2 * inner ℝ (Lstar V ξ) ξ + 1 / 2 * W + 1 / 2 * frobSq ξ.mat ≤
        64 * (1 + min (betaRel V 1) (Real.log (4 * betaRel V 1)
          + √(d * Real.log (4 * betaRel V 1)))) * inner ℝ (Lstar V ξ) ξ := by
  obtain ⟨h1, h2⟩ := quadratic_completion hV ho ξ hb hW
  obtain ⟨h3, h4⟩ := moment_le hV ho (X := ξ.mat) ξ.mat_transpose
  rw [← hW] at h4
  set m := min (betaRel V 1) (Real.log (4 * betaRel V 1) + √(d * Real.log (4 * betaRel V 1)))
  have h5 := frobSq_nonneg ξ.mat
  have h6 := sq_nonneg ‖ξ.vec + (1 / 2 : ℝ) • b‖
  refine ⟨?_, by linarith, ?_⟩
  · have e : ξ.vec = (ξ.vec + (1 / 2 : ℝ) • b) - (1 / 2 : ℝ) • b := by abel
    have h7 := parallelogram_law_with_norm ℝ (ξ.vec + (1 / 2 : ℝ) • b) ((1 / 2 : ℝ) • b)
    rw [← e, norm_smul (1 / 2 : ℝ) b, Real.norm_of_nonneg (by norm_num)] at h7
    rw [Tan.norm_sq]
    nlinarith [sq_nonneg ‖ξ.vec + (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • b‖]
  · have h7 : frobSq ξ.mat ≤ 4 * inner ℝ (Lstar V ξ) ξ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h7 h3]

/-- Proof of Theorem 6.1, the chain bounding `Q_⋆(u, X)` by `‖(u, X)‖_⋆²`, with constant `32`. -/
theorem quadratic_le_norm_sq_chain (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d)
    {W : ℝ} (hW : W = ∫ z, inner ℝ (act ξ.mat z) (act (hess V z) (act ξ.mat z)) ∂stdG d) :
    inner ℝ (Lstar V ξ) ξ ≤ 2 * ‖ξ.vec‖ ^ 2 + 1 / 2 * W + 1 / 4 * frobSq ξ.mat ∧
      2 * ‖ξ.vec‖ ^ 2 + 1 / 2 * W + 1 / 4 * frobSq ξ.mat ≤
        32 * (1 + min (betaRel V 1) (Real.log (4 * betaRel V 1)
          + √(d * Real.log (4 * betaRel V 1)))) * ‖ξ‖ ^ 2 := by
  have h1 := LocalSpectralAux.form_le (LocalSpectralAux.normalized_rel hV) ho ξ
  rw [LocalSpectralAux.WW, ← hW] at h1
  obtain ⟨h3, h4⟩ := moment_le hV ho (X := ξ.mat) ξ.mat_transpose
  rw [← hW] at h4
  set m := min (betaRel V 1) (Real.log (4 * betaRel V 1) + √(d * Real.log (4 * betaRel V 1)))
  have h5 := frobSq_nonneg ξ.mat
  refine ⟨by linarith, ?_⟩
  rw [Tan.norm_sq]
  nlinarith [mul_nonneg h3 (sq_nonneg ‖ξ.vec‖), sq_nonneg ‖ξ.vec‖]

/-! ## Proposition D.2: the Bregman covariance step and the spectra -/

/-- Proof of Proposition D.2: with `C = I + ε X`, `ℒ_⋆(u, X) = (v, Y)`, the Bregman step is
`C⁺ = (1 + Δt) [(1 + Δt) I + ε (Δt Y - (1 + Δt) X) + o(ε)]⁻¹ = I + ε (X - Δt / (1 + Δt) Y) + o(ε)`.
Each expansion is stated as its value and its derivative at `ε = 0`. -/
theorem bregman_cov_expansion (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {τ : ℝ}
    (hτ : 0 < τ) (ξ : Tan d) :
    (∀ ε : ℝ, (exactUpdate .bregman V τ (ε • ξ).param).2 =
      (1 + τ) • ((ε • ξ).param.2⁻¹ + τ • meanHess V (ε • ξ).param)⁻¹) ∧
    ((0 : ℝ) • ξ).param.2⁻¹ + τ • meanHess V ((0 : ℝ) • ξ).param = (1 + τ) • 1 ∧
    HasDerivAt (fun ε : ℝ => (ε • ξ).param.2⁻¹ + τ • meanHess V (ε • ξ).param)
      (τ • (Lstar V ξ).mat - (1 + τ) • ξ.mat) 0 ∧
    (exactUpdate .bregman V τ ((0 : ℝ) • ξ).param).2 = 1 ∧
    HasDerivAt (fun ε : ℝ => (exactUpdate .bregman V τ (ε • ξ).param).2)
      (ξ.mat - (τ / (1 + τ)) • (Lstar V ξ).mat) 0 := by
  have hr : HasDerivAt (fun ε : ℝ => ε • ξ) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have h0 : ((0 : ℝ) • ξ).param.2⁻¹ + τ • meanHess V ((0 : ℝ) • ξ).param = (1 + τ) • 1 := by
    obtain ⟨-, h2⟩ := optimal_stationary (LocalConvergenceAux.normalized hV) ho
    have h3 : meanHess V ((0 : ℝ) • ξ).param = 1 := by
      rw [zero_smul, LocalConvergenceAux.param_zero, ← h2, inv_one]
    rw [h3, zero_smul, LinearizedUpdatesAux.param_zero, inv_one, add_smul, one_smul]
  have hf : ∀ ε : ℝ, (exactUpdate .bregman V τ (ε • ξ).param).2 =
      (1 + τ) • ((ε • ξ).param.2⁻¹ + τ • meanHess V (ε • ξ).param)⁻¹ := fun ε => rfl
  refine ⟨hf, h0, ?_, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    have h1 := (LinearizedUpdatesAux.inv_deriv (LinearizedUpdatesAux.param_deriv (d := d))
      LinearizedUpdatesAux.param_zero).comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp)
    have h2 := h1.add ((score_meanHess_deriv hV ho ξ).2.const_smul τ)
    refine h2.congr_deriv ?_
    rw [_root_.neg_apply, LinearizedUpdatesAux.matL_apply]
    module
  · rw [hf, h0, Matrix.inv_eq_left_inv (B := (1 + τ)⁻¹ • (1 : Mat d)), smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · open scoped Matrix.Norms.L2Operator in
    have h1 := (LinearizedUpdatesAux.cov_deriv hV ho hτ .bregman).comp_hasDerivAt_of_eq (0 : ℝ) hr
      (by simp)
    exact h1.congr_deriv (linUpdate_bregman τ ξ).2

/-- Proof of Proposition D.2: when `Δt Λ_⋆ ≤ 1`, both linearized maps have nonnegative spectra. -/
theorem linUpdate_eigen_nonneg (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ * lambdaStar V ≤ 1) {c : ℝ}
    (hc : Module.End.HasEigenvalue (linUpdate u V τ) c) : 0 ≤ c := by
  have h := ((LocalDeficitAux.gen_spectrum hV ho u hτ).1 _
    (LocalDeficitAux.eigen_sub hτ.ne' hc)).2
  rw [div_le_iff₀ hτ] at h
  linarith

/-! ## Lemma D.3: small gaps -/

/-- Proof of Lemma D.3: `s - 1 - log s > 1/32` for `s ≥ 3/2`. -/
theorem sub_one_sub_log_gt {s : ℝ} (hs : 3 / 2 ≤ s) : 1 / 32 < s - 1 - Real.log s := by
  have h0 : 0 < s := by linarith
  -- `log s = 2 log √s ≤ 2 (√s - 1)`
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
  rw [Real.log_sqrt h0.le] at h1
  have h2 := Real.sq_sqrt h0.le
  have h3 : 6 / 5 ≤ √s := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith

/-- Proof of Lemma D.3: if `Δ(a) ≤ 1/32` then every eigenvalue of `S = C^{1/2}` has `s_i < 3/2`,
`‖C - I‖_F² = ∑ (s_i + 1)² (s_i - 1)² ≤ (25/4) ‖S - I‖_F²` and
`‖a - a⋆‖_⋆² ≤ (25/8) (‖m‖² + ‖S - I‖_F²) ≤ 25 / (4 α_⋆) Δ(a) ≤ (8 / α_⋆) Δ(a)`. -/
theorem gap_small_eigenvalues (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {a : Param d}
    (ha : a.2.PosDef) (hs : (CFC.sqrt a.2).IsHermitian) (h : gap V (0, 1) a ≤ 1 / 32) :
    (∀ i, hs.eigenvalues i < 3 / 2) ∧
      frobSq (a.2 - 1) = ∑ i, (hs.eigenvalues i + 1) ^ 2 * (hs.eigenvalues i - 1) ^ 2 ∧
      ∑ i, (hs.eigenvalues i + 1) ^ 2 * (hs.eigenvalues i - 1) ^ 2 ≤
        25 / 4 * frobSq (CFC.sqrt a.2 - 1) ∧
      ‖Tan.ofParam a‖ ^ 2 ≤ 25 / 8 * (‖a.1‖ ^ 2 + frobSq (CFC.sqrt a.2 - 1)) ∧
      25 / 8 * (‖a.1‖ ^ 2 + frobSq (CFC.sqrt a.2 - 1)) ≤
        25 / (4 * alphaRel V 1) * gap V (0, 1) a ∧
      25 / (4 * alphaRel V 1) * gap V (0, 1) a ≤ 8 / alphaRel V 1 * gap V (0, 1) a := by
  have hα := (LocalGapAux.normalized hV).pos
  have hg := gap_lower hV ho ha hs
  obtain ⟨hpos, -, hfr1, -, hfr, -⟩ := LocalGapAux.spectral ha hs
  rw [hfr1, hfr]
  set s := hs.eigenvalues
  have hlog : ∀ i, 0 ≤ s i - 1 - Real.log (s i) := fun i => by
    linarith [Real.log_le_sub_one_of_pos (hpos i)]
  have hterm : ∀ i, 0 ≤ alphaRel V 1 / 2 * (s i - 1) ^ 2 := fun i => by positivity
  have hm : 0 ≤ alphaRel V 1 / 2 * ‖a.1‖ ^ 2 := by positivity
  have hlt : ∀ i, s i < 3 / 2 := fun i => by
    by_contra hi
    have h1 := sub_one_sub_log_gt (not_lt.1 hi)
    have h2 := Finset.single_le_sum (f := fun i => s i - 1 - Real.log (s i)
      + alphaRel V 1 / 2 * (s i - 1) ^ 2) (fun j _ => add_nonneg (hlog j) (hterm j))
      (Finset.mem_univ i)
    linarith [hterm i]
  have he : ∑ i, (s i ^ 2 - 1) ^ 2 = ∑ i, (s i + 1) ^ 2 * (s i - 1) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hsq : ∑ i, (s i + 1) ^ 2 * (s i - 1) ^ 2 ≤ 25 / 4 * ∑ i, (s i - 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hpos i, hlt i]
  have hsum : alphaRel V 1 / 2 * (‖a.1‖ ^ 2 + ∑ i, (s i - 1) ^ 2) ≤ gap V (0, 1) a := by
    refine le_trans ?_ hg
    rw [mul_add, Finset.mul_sum]
    gcongr with i
    linarith [hlog i]
  have h0 : 0 ≤ ∑ i, (s i - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgap : 0 ≤ gap V (0, 1) a := le_trans (by positivity) hsum
  refine ⟨hlt, he, hsq, ?_, ?_, ?_⟩
  · rw [Tan.norm_sq, ofParam_mat ha, hfr, he, Tan.ofParam, Tan.vec_mk]
    linarith [sq_nonneg ‖a.1‖]
  · rw [div_mul_eq_mul_div 25 (4 * alphaRel V 1), le_div_iff₀ (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hα]
    nlinarith [mul_nonneg hgap hα.le]

/-! ## Proposition D.5: the gradient, the displacement and the Taylor step -/

namespace LocalProofStepsAux

omit [NeZero d] in
/-- Cyclicity: `‖C^{1/2} P C^{1/2}‖_F² = Tr(P C P C)` for symmetric `P`. -/
theorem frobSq_conj_eq_trace {C P : Mat d} (hC : C.PosDef) (hP : Pᵀ = P) :
    frobSq (CFC.sqrt C * P * CFC.sqrt C) = (P * C * P * C).trace := by
  rw [frobSq_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul, sqrt_transpose, hP]
  calc _ = (CFC.sqrt C * (P * (CFC.sqrt C * CFC.sqrt C) * P * CFC.sqrt C)).trace := by
        congr 1; noncomm_ring
    _ = (P * (CFC.sqrt C * CFC.sqrt C) * P * (CFC.sqrt C * CFC.sqrt C)).trace := by
        rw [Matrix.trace_mul_comm]; congr 1; noncomm_ring
    _ = _ := by rw [sqrt_mul_sqrt hC]

/-- `H - C⁻¹` is symmetric. -/
theorem precDiff_symm (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    (meanHess V a - a.2⁻¹)ᵀ = meanHess V a - a.2⁻¹ := by
  rw [Matrix.transpose_sub, (meanHess_isSymm (LocalConvergenceAux.normalized hV) a).eq,
    (posDef_isSymm ha.inv).eq]

omit [NeZero d] in
/-- `p` is the fixed-metric gradient at `a`. -/
theorem gradient_eq (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) {p : Tan d}
    (hp : p = Tan.mk (-score V a) (meanHess V a - a.2⁻¹)) :
    p = gradient (objT V) (Tan.ofParam a) ∧ p = grad V (Tan.ofParam a) := by
  have h : p = grad V (Tan.ofParam a) := by rw [hp, grad, param_ofParam ha]
  exact ⟨by rw [h, (objT_gradient hV (by rwa [param_ofParam ha])).gradient], h⟩

omit [NeZero d] in
/-- A symmetric matrix and its functions in one eigenbasis, with the eigenvalues in the spectrum. -/
theorem exists_dg_spectrum {S : Mat d} (hS : S.IsSymm) : ∃ (U : Mat d) (z : Fin d → ℝ),
    Uᵀ * U = 1 ∧ S = dg U z ∧ (∀ f : ℝ → ℝ, cfc f S = dg U fun i => f (z i)) ∧
      ∀ i, z i ∈ spectrum ℝ S := by
  have hH : S.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hH.eigenvectorUnitary : Mat d), hH.eigenvalues, ?_, ?_, fun f => ?_, fun i => ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  · rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp [Matrix.star_eq_conjTranspose, Function.comp_def]
  · rw [hH.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩

omit [NeZero d] in
/-- `‖S φ(S)‖_F² = Tr(S² φ(S)²) ≤ (8/7) Tr(S² φ(S))` when `8/13 ≤ φ ≤ 8/7` on the spectrum. -/
theorem phi_traces {S : Mat d} (hS : S.IsSymm) {f : ℝ → ℝ}
    (hf : ∀ z ∈ spectrum ℝ S, 8 / 13 ≤ f z ∧ f z ≤ 8 / 7) :
    frobSq (S * cfc f S) = (S ^ 2 * cfc f S ^ 2).trace ∧ 0 ≤ (S ^ 2 * cfc f S).trace ∧
      (S ^ 2 * cfc f S ^ 2).trace ≤ 8 / 7 * (S ^ 2 * cfc f S).trace := by
  obtain ⟨U, z, h2, h3, h4, h5⟩ := exists_dg_spectrum hS
  have hz := fun i => hf _ (h5 i)
  have t1 : (S ^ 2 * cfc f S).trace = ∑ i, z i * z i * f (z i) := by
    rw [h4, sq]; conv_lhs => rw [h3]
    rw [dg_mul h2, dg_mul h2]; exact trace_diag h2
  have t2 : (S ^ 2 * cfc f S ^ 2).trace = ∑ i, z i * z i * (f (z i) * f (z i)) := by
    rw [h4, sq, sq]; conv_lhs => rw [h3]
    rw [dg_mul h2, dg_mul h2, dg_mul h2]; exact trace_diag h2
  refine ⟨?_, ?_, ?_⟩
  · rw [t2, h4]; conv_lhs => rw [h3]
    rw [dg_mul h2]
    exact (frobSq_diag h2).trans (Finset.sum_congr rfl fun i _ => by ring)
  · rw [t1]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (by linarith [(hz i).1])
  · rw [t1, t2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h6 := mul_le_mul_of_nonneg_right (hz i).2 (by linarith [(hz i).1] : 0 ≤ f (z i))
    nlinarith [mul_le_mul_of_nonneg_left h6 (mul_self_nonneg (z i))]

omit [NeZero d] in
/-- The two components of the displacement (D.12). -/
theorem displacement_comp (hV : UniformCurvature V) (u : Update) {τ : ℝ} (hτ : 0 < τ) {a : Param d}
    (ha : a.2.PosDef) {S : Mat d}
    (hS : S = CFC.sqrt a.2 * (meanHess V a - a.2⁻¹) * CFC.sqrt a.2) {η : Tan d}
    (hη : η = Tan.ofParam (exactUpdate u V τ a) - Tan.ofParam a) :
    η.vec = -(τ • act a.2 (-score V a)) ∧
      η.mat = -(τ • (CFC.sqrt a.2 * (S * cfc (stepPhi u τ) S) * CFC.sqrt a.2)) := by
  have h := update_displacement hV u hτ ha hS
  have ha' : (exactUpdate u V τ a).2.PosDef := iterate_posDef hV u hτ ha 1
  constructor
  · rw [hη]; exact congrArg Prod.fst h
  · rw [hη]
    change (Tan.ofParam (exactUpdate u V τ a)).mat - (Tan.ofParam a).mat = _
    rw [ofParam_mat ha', ofParam_mat ha, sub_sub_sub_cancel_right]
    exact congrArg Prod.snd h

end LocalProofStepsAux

/-- Proof of Proposition D.5: with `p = ∇_⋆ℰ(a) = (p_m, p_C)`,
`‖grad ℰ(a)‖²_a = p_mᵀ C p_m + ½ Tr(p_C C p_C C)`. In the band `⅞ I ≼ C ≼ ⁹⁄₈ I` this is at least
`(49/64) ‖p‖_⋆²`, and `(49/64) ‖p‖_⋆² ≥ γ_⋆ Δ(a)` in the ball of radius `R = γ_⋆ / (256 β_⋆)`. -/
theorem gradNormSq_fixed_chain (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {a : Param d}
    (ha : a.2.PosDef) {p : Tan d} (hp : p = Tan.mk (-score V a) (meanHess V a - a.2⁻¹)) :
    gradNormSq V a =
        inner ℝ p.vec (act a.2 p.vec) + 1 / 2 * (p.mat * a.2 * p.mat * a.2).trace ∧
      ((7 / 8 : ℝ) • (1 : Mat d) ≤ a.2 → a.2 ≤ (9 / 8 : ℝ) • (1 : Mat d) →
        49 / 64 * ‖p‖ ^ 2 ≤
          inner ℝ p.vec (act a.2 p.vec) + 1 / 2 * (p.mat * a.2 * p.mat * a.2).trace) ∧
      (‖Tan.ofParam a‖ ≤ gammaStar V / (256 * betaRel V 1) →
        gammaStar V * gap V (0, 1) a ≤ 49 / 64 * ‖p‖ ^ 2) := by
  have hP := precDiff_symm hV ha
  have hm : p.mat = meanHess V a - a.2⁻¹ := by rw [hp, Tan.mat_mk hP]
  refine ⟨?_, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [hm, ← frobSq_conj_eq_trace ha hP, conj_sub ha, ← frobSq_neg (_ - 1), neg_sub, hp,
      Tan.vec_mk, HessianVariationAux.act_neg, inner_neg_neg, gradNormSq]
    ring
  · rw [← frobSq_conj_eq_trace ha p.mat_transpose, Tan.norm_sq]
    have h3 := (frobSq_conj ha (by norm_num) (by norm_num) h1 h2 p.mat).1
    have h4 := (smul_one_le_iff (posDef_isSymm ha)).1 h1 p.vec
    nlinarith [sq_nonneg ‖p.vec‖]
  · obtain ⟨h1, h2, -, -⟩ := ball_gradient_bounds hV ho h (gradient_eq hV ha hp).1
    have hγ := (gammaStar_le_one hV ho).1
    rw [param_ofParam ha] at h1
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hγ.le
    have e : gammaStar V * (2 / (3 * gammaStar V) * ‖p‖ ^ 2) = 2 / 3 * ‖p‖ ^ 2 := by field_simp
    rw [e] at h3
    nlinarith [sq_nonneg ‖p‖]

/-- Proof of Proposition D.5: for either update and every step,
`-⟨p, a⁺ - a⟩_⋆ = Δt p_mᵀ C p_m + (Δt/2) Tr(S² φ_s(S))` with `S = C^{1/2} p_C C^{1/2}`. -/
theorem inner_displacement (hV : UniformCurvature V) (u : Update) {τ : ℝ} (hτ : 0 < τ)
    {a : Param d} (ha : a.2.PosDef) {p η : Tan d}
    (hp : p = Tan.mk (-score V a) (meanHess V a - a.2⁻¹)) {S : Mat d}
    (hS : S = CFC.sqrt a.2 * p.mat * CFC.sqrt a.2)
    (hη : η = Tan.ofParam (exactUpdate u V τ a) - Tan.ofParam a) :
    -inner ℝ p η = τ * inner ℝ p.vec (act a.2 p.vec) +
      τ / 2 * (S ^ 2 * cfc (stepPhi u τ) S).trace := by
  have hm : p.mat = meanHess V a - a.2⁻¹ := by rw [hp, Tan.mat_mk (precDiff_symm hV ha)]
  obtain ⟨h1, h2⟩ := displacement_comp hV u hτ ha (S := S) (by rw [hS, hm]) hη
  have h3 : (p.mat * (CFC.sqrt a.2 * (S * cfc (stepPhi u τ) S) * CFC.sqrt a.2)).trace =
      (S ^ 2 * cfc (stepPhi u τ) S).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, sq, Matrix.mul_assoc S S]
    conv_rhs => enter [1, 1]; rw [hS]
    congr 1; noncomm_ring
  have hv : p.vec = -score V a := by rw [hp]; rfl
  rw [Tan.inner_def, h1, h2, ← hv, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg,
    Matrix.trace_smul, h3, inner_neg_right, inner_smul_right, smul_eq_mul]
  ring

/-- Proof of Proposition D.5, the three displays after (D.12), on the sublevel set and with
`Δt = (2 Λ_⋆)⁻¹`:
`-⟨p, a⁺ - a⟩_⋆ = Δt p_mᵀ C p_m + (Δt/2) Tr(S² φ_s(S)) ≥ (Δt/2) ‖grad ℰ(a)‖²_a`,
`‖a⁺ - a‖_⋆² ≤ (9/8) Δt² p_mᵀ C p_m + ½ (9/8)² Δt² Tr(S² φ_s(S)²) ≤ -(3Δt/2) ⟨p, a⁺ - a⟩_⋆` and
`‖a⁺ - a‖_⋆ ≤ (3Δt/2) ‖p‖_⋆ ≤ (15/16) ‖a - a⋆‖_⋆`. -/
theorem displacement_chain (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    {c₀ τ : ℝ} (hc : c₀ ≤ 2⁻¹ ^ 24) (hτ : τ = (2 * lambdaStar V)⁻¹) {a : Param d}
    (ha : a.2.PosDef) (h : gap V (0, 1) a ≤ c₀ * localThreshold V) {p η : Tan d}
    (hp : p = Tan.mk (-score V a) (meanHess V a - a.2⁻¹)) {S : Mat d}
    (hS : S = CFC.sqrt a.2 * p.mat * CFC.sqrt a.2)
    (hη : η = Tan.ofParam (exactUpdate u V τ a) - Tan.ofParam a) :
    (-inner ℝ p η = τ * inner ℝ p.vec (act a.2 p.vec) +
        τ / 2 * (S ^ 2 * cfc (stepPhi u τ) S).trace ∧
      τ / 2 * gradNormSq V a ≤ τ * inner ℝ p.vec (act a.2 p.vec) +
        τ / 2 * (S ^ 2 * cfc (stepPhi u τ) S).trace) ∧
    (‖η‖ ^ 2 ≤ 9 / 8 * τ ^ 2 * inner ℝ p.vec (act a.2 p.vec) +
        1 / 2 * (9 / 8) ^ 2 * τ ^ 2 * (S ^ 2 * cfc (stepPhi u τ) S ^ 2).trace ∧
      9 / 8 * τ ^ 2 * inner ℝ p.vec (act a.2 p.vec) +
        1 / 2 * (9 / 8) ^ 2 * τ ^ 2 * (S ^ 2 * cfc (stepPhi u τ) S ^ 2).trace ≤
          -(3 * τ / 2 * inner ℝ p η)) ∧
    ‖η‖ ≤ 3 * τ / 2 * ‖p‖ ∧ 3 * τ / 2 * ‖p‖ ≤ 15 / 16 * ‖Tan.ofParam a‖ := by
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτΛ : τ * lambdaStar V = 1 / 2 := by rw [hτ]; field_simp
  have hP := precDiff_symm hV ha
  have hm : p.mat = meanHess V a - a.2⁻¹ := by rw [hp, Tan.mat_mk hP]
  have hv : p.vec = -score V a := by rw [hp]; rfl
  have hS' : S = CFC.sqrt a.2 * (meanHess V a - a.2⁻¹) * CFC.sqrt a.2 := by rw [hS, hm]
  have hI := inner_displacement hV u hτ0 ha hp hS hη
  obtain ⟨g1, -⟩ := local_update_step hV ho u hc hτ ha h hp hη
  obtain ⟨d1, d2⟩ := displacement_comp hV u hτ0 ha hS' hη
  have hn := sublevel_subset_ball hV ho hc ha h
  have hn0 := norm_nonneg (Tan.ofParam a)
  have hnR : ‖Tan.ofParam a‖ ≤ gammaStar V / (256 * betaRel V 1) := by linarith
  have hC := (hessian_band hV ho hnR).2
  rw [param_ofParam ha] at hC
  obtain ⟨-, -, -, hpn⟩ := ball_gradient_bounds hV ho hnR (gradient_eq hV ha hp).1
  have hSs : S.IsSymm := by
    rw [hS, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, sqrt_transpose,
      p.mat_transpose, Matrix.mul_assoc]
  obtain ⟨t3, t4, t5⟩ := phi_traces hSs fun z hz =>
    (stepPhi_bounds hV ho u hc hτ ha h hS' hz).2
  have hA := norm_act_sq_le ha (by norm_num) hC.2 p.vec
  have hA0 : 0 ≤ inner ℝ p.vec (act a.2 p.vec) := by nlinarith [sq_nonneg ‖act a.2 p.vec‖]
  have hle : ‖η‖ ^ 2 ≤ 9 / 8 * τ ^ 2 * inner ℝ p.vec (act a.2 p.vec) +
      1 / 2 * (9 / 8) ^ 2 * τ ^ 2 * (S ^ 2 * cfc (stepPhi u τ) S ^ 2).trace := by
    have h6 := (frobSq_conj ha (by norm_num) (by norm_num) hC.1 hC.2
      (S * cfc (stepPhi u τ) S)).2
    have e : ∀ X : Mat d, frobSq (-(τ • X)) = τ ^ 2 * frobSq X := fun X => by
      rw [frobSq_neg]
      simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [Tan.norm_sq, d1, d2, ← hv, norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg hτ0.le, e,
      ← t3]
    nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg τ),
      mul_le_mul_of_nonneg_left h6 (sq_nonneg τ)]
  have hle' : 9 / 8 * τ ^ 2 * inner ℝ p.vec (act a.2 p.vec) +
      1 / 2 * (9 / 8) ^ 2 * τ ^ 2 * (S ^ 2 * cfc (stepPhi u τ) S ^ 2).trace ≤
        -(3 * τ / 2 * inner ℝ p η) := by
    rw [show -(3 * τ / 2 * inner ℝ p η) = 3 * τ / 2 * -inner ℝ p η by ring, hI]
    nlinarith [mul_le_mul_of_nonneg_left t5 (sq_nonneg τ), mul_nonneg (sq_nonneg τ) t4,
      mul_nonneg (sq_nonneg τ) hA0]
  refine ⟨⟨hI, hI ▸ g1⟩, ⟨hle, hle'⟩, ?_, ?_⟩
  · rcases (norm_nonneg η).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      have c1 : -inner ℝ p η ≤ ‖p‖ * ‖η‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      nlinarith [mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 3 / 2 * τ)]
  · calc 3 * τ / 2 * ‖p‖ ≤ 3 * τ / 2 * (5 / 4 * lambdaStar V * ‖Tan.ofParam a‖) := by gcongr
      _ = 15 / 8 * (τ * lambdaStar V) * ‖Tan.ofParam a‖ := by ring
      _ = _ := by rw [hτΛ]; ring

/-- Proof of Proposition D.5: when `Δ(a) ≤ δ` the segment from `a` to `a⁺` lies in the ball of
radius `2R/3`, and `ℰ(a⁺) - ℰ(a) ≤ ⟨p, a⁺ - a⟩_⋆ + (5Λ_⋆/8) ‖a⁺ - a‖_⋆²
≤ (1 - 15 Λ_⋆ Δt/16) ⟨p, a⁺ - a⟩_⋆ = (17/32) ⟨p, a⁺ - a⟩_⋆ ≤ -(Δt/4) ‖grad ℰ(a)‖²_a`. -/
theorem local_taylor_chain (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    {c₀ τ : ℝ} (hc : c₀ ≤ 2⁻¹ ^ 24) (hτ : τ = (2 * lambdaStar V)⁻¹) {a : Param d}
    (ha : a.2.PosDef) (h : gap V (0, 1) a ≤ c₀ * localThreshold V) {p η : Tan d}
    (hp : p = Tan.mk (-score V a) (meanHess V a - a.2⁻¹))
    (hη : η = Tan.ofParam (exactUpdate u V τ a) - Tan.ofParam a) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖Tan.ofParam a + s • η‖ ≤ 2 * (gammaStar V / (256 * betaRel V 1)) / 3) ∧
    objective V (exactUpdate u V τ a) - objective V a ≤
      inner ℝ p η + 5 * lambdaStar V / 8 * ‖η‖ ^ 2 ∧
    inner ℝ p η + 5 * lambdaStar V / 8 * ‖η‖ ^ 2 ≤
      (1 - 15 * lambdaStar V * τ / 16) * inner ℝ p η ∧
    (1 - 15 * lambdaStar V * τ / 16) * inner ℝ p η = 17 / 32 * inner ℝ p η ∧
    17 / 32 * inner ℝ p η ≤ -(τ / 4 * gradNormSq V a) := by
  obtain ⟨h1, h2, -, -⟩ := radius_eq hV ho
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hβ := betaRel_pos hV
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτΛ : τ * lambdaStar V = 1 / 2 := by rw [hτ]; field_simp
  obtain ⟨g1, g2, g3, -⟩ := local_update_step hV ho u hc hτ ha h hp hη
  have hn := sublevel_subset_ball hV ho hc ha h
  have hpg := (gradient_eq hV ha hp).2
  have ha' : (exactUpdate u V τ a).2.PosDef := iterate_posDef hV u hτ0 ha 1
  have e1 : objective V (exactUpdate u V τ a) = objT V (Tan.ofParam a + η) := by
    rw [hη, add_sub_cancel, objT, param_ofParam ha']
  have e2 : objective V a = objT V (Tan.ofParam a) := by rw [objT, param_ofParam ha]
  rw [e1, e2]
  set R := gammaStar V / (256 * betaRel V 1)
  set ξ := Tan.ofParam a
  have hR0 : 0 < R := by positivity
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ξ + s • η‖ ≤ 2 * R / 3 := fun s hs => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    linarith [mul_le_of_le_one_left (norm_nonneg η) hs.2]
  have hnew : ‖ξ + η‖ ≤ R := by
    have := hseg 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at this; linarith
  have t1 := (abs_le.1 (objT_near hV ho (by linarith) (by linarith : ‖ξ‖ ≤ R) hnew)).2
  have t2 := (Lstar_rayleigh hV ho η).2
  rw [add_sub_cancel_left, h2, ← hpg] at t1
  have t3 : gammaStar V * ‖η‖ ^ 2 ≤ lambdaStar V * ‖η‖ ^ 2 := by gcongr; linarith
  have t4 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ 5 * lambdaStar V / 8)
  refine ⟨hseg, by linarith, by linarith, ?_, ?_⟩
  · rw [show 15 * lambdaStar V * τ / 16 = 15 / 16 * (τ * lambdaStar V) by ring, hτΛ]; norm_num
  · have := mul_nonneg hτ0.le (gradNormSq_nonneg (V := V) ha)
    linarith

/-- The last display in the proof of Proposition D.5:
`α_⋆ γ_⋆² / β_⋆² ≥ max {β_⋆ / κ_⋆³, 1 / (36 κ_⋆ β_⋆³)}
≥ (β_⋆ / κ_⋆³)^{3/4} (1 / (36 κ_⋆ β_⋆³))^{1/4} = 1 / (√6 κ_⋆^{5/2})`. -/
theorem localThreshold_ge_max (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    max (betaRel V 1 / kappaRel V 1 ^ 3) (1 / (36 * kappaRel V 1 * betaRel V 1 ^ 3)) ≤
        alphaRel V 1 * gammaStar V ^ 2 / betaRel V 1 ^ 2 ∧
      (betaRel V 1 / kappaRel V 1 ^ 3) ^ (3 / 4 : ℝ) *
          (1 / (36 * kappaRel V 1 * betaRel V 1 ^ 3)) ^ (1 / 4 : ℝ) ≤
        max (betaRel V 1 / kappaRel V 1 ^ 3) (1 / (36 * kappaRel V 1 * betaRel V 1 ^ 3)) ∧
      (betaRel V 1 / kappaRel V 1 ^ 3) ^ (3 / 4 : ℝ) *
          (1 / (36 * kappaRel V 1 * betaRel V 1 ^ 3)) ^ (1 / 4 : ℝ) =
        1 / (√6 * kappaRel V 1 ^ (5 / 2 : ℝ)) := by
  obtain ⟨hα, hγ, hγ1, hΛ, hβ⟩ := constants hV ho
  have h3 := (le_max_right _ _).trans (gammaStar_lower hV ho)
  have hκ : kappaRel V 1 = betaRel V 1 / alphaRel V 1 := rfl
  set α := alphaRel V 1
  set β := betaRel V 1
  set γ := gammaStar V
  set κ := kappaRel V 1
  have hβ0 : 0 < β := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hακ : α = β / κ := by rw [hκ]; field_simp
  set x := β / κ ^ 3 with hx
  set y := 1 / (36 * κ * β ^ 3) with hy
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  refine ⟨max_le ?_ ?_, ?_, ?_⟩
  · calc x = α * α ^ 2 / β ^ 2 := by rw [hx, hακ]; field_simp
      _ ≤ _ := by gcongr
  · calc y = α * (1 / (6 * β)) ^ 2 / β ^ 2 := by rw [hy, hακ]; field_simp; norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ max x y ^ (3 / 4 : ℝ) * max x y ^ (1 / 4 : ℝ) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max x y := by
          rw [← Real.rpow_add (lt_max_of_lt_left hx0)]; norm_num
  · refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    have e1 : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]; norm_num
    have e2 : (y ^ (1 / 4 : ℝ)) ^ 4 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have e3 : (κ ^ (5 / 2 : ℝ)) ^ 4 = κ ^ 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le, ← Real.rpow_natCast]; norm_num
    have e4 : √6 ^ 4 = 36 := by
      rw [show √6 ^ 4 = (√6 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    rw [mul_pow, e1, e2, div_pow (1 : ℝ), mul_pow, e3, e4, hx, hy]
    field_simp

/-! ## Corollary 6.6: stable Bregman steps -/

/-- Proof of Corollary 6.6 for the Bregman update. If `Λ_⋆ ≥ T / c`, the largest eigenvalue of
`ℒ^{KL}_{⋆,Δt}` is at least `(T / c) / (1 + Δt)`. Stability requires `Δt λ_max < 2`, so
`Δt / (1 + Δt) < 2c / T`, and `Δt < 4c / T` once `T ≥ 4c`. The examples have `Λ_⋆ ≍ T`. -/
theorem breg_stable_ratio (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {c T τ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hΛ : T / c ≤ lambdaStar V) (hτ : 0 < τ) :
    ∃ l, IsGreatest {x | Module.End.HasEigenvalue (LKL V τ) x} l ∧ T / c / (1 + τ) ≤ l ∧
      (specRad (linUpdate .bregman V τ) < 1 → τ * l < 2 ∧ τ / (1 + τ) < 2 * c / T ∧
        (4 * c ≤ T → τ < 4 * c / T)) := by
  obtain ⟨-, -, ⟨x, hx, hxΛ⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho .bregman hτ
  obtain ⟨l, hl, hmax⟩ := Set.exists_max_image {x | Module.End.HasEigenvalue (LKL V τ) x} id
    (Module.End.finite_hasEigenvalue _) ⟨x, hx⟩
  have h1 : T / c / (1 + τ) ≤ l := by
    rw [div_le_iff₀ (by positivity)]
    have : x ≤ l := hmax x hx
    nlinarith
  refine ⟨l, ⟨hl, hmax⟩, h1, fun hs => ?_⟩
  have h2 : τ * l < 2 := (stable_iff hV ho .bregman hτ).1 hs l hl
  have h3 : τ * T < 2 * c * (1 + τ) := by
    rw [div_div, div_le_iff₀ (by positivity)] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hτ.le, mul_pos hc (by linarith : 0 < 1 + τ)]
  refine ⟨h2, ?_, fun h4 => ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hT]; linarith
  · rw [lt_div_iff₀ hT]
    have h5 : τ < 1 := by
      by_contra h6
      nlinarith [mul_le_mul_of_nonneg_left h4 hτ.le, mul_nonneg hc.le (sub_nonneg.2 (not_lt.1 h6))]
    nlinarith

/-! ## Section 6.1: the flow as an autonomous equation -/

omit [NeZero d] in
/-- Section 6.1: the flow is `ȧ_t = ℱ(a_t)` with `ℱ(m, C) = (C g(m, C), C - C H(m, C) C)`. In the
displacement coordinates `a_t - a⋆`, a curve in `𝒜` is a Fisher–Rao flow if and only if it solves
this equation for `t ≥ 0`. -/
theorem isFlow_iff_field (hV : UniformCurvature V) {a : ℝ → Param d} :
    IsFlow V a ↔ (∀ t, 0 ≤ t → (a t).2.PosDef) ∧ ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun s => Tan.ofParam (a s)) (field V (Tan.ofParam (a t))) (Set.Ici 0) t := by
  refine ⟨fun h => ⟨h.posDef, fun t ht => flow_deriv h ht⟩,
    fun ⟨hp, h⟩ => ⟨hp, fun t ht => ?_, fun t ht => ?_⟩⟩
  · have h1 := (LinearizedUpdatesAux.vecL (d := d)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    have h2 := (field_apply hV (Tan.ofParam (a t))).1
    rw [param_ofParam (hp t ht)] at h2
    exact h1.congr_deriv h2
  · open scoped Matrix.Norms.L2Operator in
    have h1 := ((LinearizedUpdatesAux.matL (d := d)).hasFDerivAt.comp_hasDerivWithinAt t
      (h t ht)).const_add (1 : Mat d)
    have h2 := (field_apply hV (Tan.ofParam (a t))).2
    rw [param_ofParam (hp t ht)] at h2
    have h3 : ∀ s ∈ Set.Ici (0 : ℝ), (a s).2 = 1 + (Tan.ofParam (a s)).mat := fun s hs => by
      rw [ofParam_mat (hp s hs), add_sub_cancel]
    exact (h1.congr h3 (h3 t ht)).congr_deriv h2

/-! ## Lemma D.1: the reduction to a diagonal matrix -/

omit [NeZero d] in
/-- Proof of Lemma D.1: orthogonal invariance allows us to take `X = diag(λ₁, …, λ_d)`. Every
symmetric `X` is `Q diag(λ) Qᵀ` with `Q` orthogonal. The rotated potential `V̂(z) = V(Qz)` satisfies
the same assumptions, with the same optimizer `(0, I)` and the same `β_⋆`. Both `‖X‖_F` and
`E[(XZ)ᵀ ∇²V(Z) (XZ)]` are unchanged when `(V, X)` is replaced by `(V̂, diag(λ))`, and both
expectations are finite. -/
theorem weightedHessian_diagonalize (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {X : Mat d}
    (hX : X.IsSymm) :
    ∃ (Q : Mat d) (l : Fin d → ℝ), Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ X = Q * Matrix.diagonal l * Qᵀ ∧
      UniformCurvature (pullV V Q 0) ∧ IsOptimal (pullV V Q 0) (0, 1) ∧
      betaRel (pullV V Q 0) 1 = betaRel V 1 ∧ frobSq (Matrix.diagonal l) = frobSq X ∧
      Integrable (fun z => inner ℝ (act X z) (act (hess V z) (act X z))) (stdG d) ∧
      Integrable (fun z => inner ℝ (act (Matrix.diagonal l) z)
        (act (hess (pullV V Q 0) z) (act (Matrix.diagonal l) z))) (stdG d) ∧
      ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d =
        ∫ z, inner ℝ (act (Matrix.diagonal l) z)
          (act (hess (pullV V Q 0) z) (act (Matrix.diagonal l) z)) ∂stdG d := by
  obtain ⟨Q, l, h1, h2, h3⟩ := exists_diag hX
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  have hQ := ConditionNumbersAux.isUnit_factor Matrix.PosDef.one h1
  have hU := uniformCurvature_pull hV hQ 0
  have h4 : pullA Q 0 (0, 1) = (0, 1) := by
    rw [pullA, sub_zero, Matrix.inv_eq_left_inv h2, Matrix.mul_one, Matrix.transpose_transpose, h2]
    simp [act]
  refine ⟨Q, l, h1, h2, h3, hU, h4 ▸ isOptimal_pull hQ hV.contDiff ho,
    (kappaRel_factor hV.contDiff Matrix.PosDef.one h1 0).2.1, ?_, LocalSpectralAux.integrable_WW h X,
    LocalSpectralAux.integrable_WW (WeightedHessianAux.normalized_rot h h2) _, ?_⟩
  · rw [h3, frobSq_diag h2, LocalIdentitiesAux.frobSq_diagonal]
  · rw [WeightedHessianAux.integral_rot h1 (WeightedHessianAux.form_continuous h X)]
    simp only [LocalIdentitiesAux.form_diag, h3, WeightedHessianAux.integrand_rot hV.contDiff h2]

/-! ## Theorem 6.1: second variation and curvature bounds -/

omit [NeZero d] in
/-- Proof of Theorem 6.1: along `m_ε = ε u`, `C_ε = I + ε X`, the expected potential and the entropy
term `-½ log det C_ε` are twice continuously differentiable at `ε = 0`, so the second derivatives in
`second_variation` exist. -/
theorem second_variation_contDiff (hV : UniformCurvature V) (ξ : Tan d) :
    ContDiffAt ℝ 2 (fun ε : ℝ => ∫ θ, V θ ∂law (ε • ξ).param) 0 ∧
      ContDiffAt ℝ 2 (fun ε : ℝ => -(1 / 2) * Real.log (ε • ξ).param.2.det) 0 := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  constructor
  · have h1 := (RegularityAux.expect_contDiffOn (HessianVariationAux.pg_pot h)).contDiffAt
      (RegularityAux.isOpen_param.mem_nhds (HessianVariationAux.zero_posDef (d := d)))
    have h2 : ContDiffAt ℝ 2 (fun ε : ℝ => ε • ξ) 0 := (contDiff_id.smul contDiff_const).contDiffAt
    have h3 : ContDiffAt ℝ 2 (fun ξ : Tan d => ∫ θ, V θ ∂law ξ.param) ((0 : ℝ) • ξ) := by
      rw [zero_smul]; exact_mod_cast contDiffAt_infty.1 h1 2
    exact h3.comp (0 : ℝ) h2
  · have h1 : ContDiff ℝ 2 fun ε : ℝ => (ε • ξ).param.2.det := by
      simp only [Matrix.det_apply, Tan.param, Tan.mat_smul, Matrix.add_apply, Matrix.smul_apply]
      exact ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ =>
        contDiff_const.add (contDiff_id.smul contDiff_const))
    exact contDiffAt_const.mul (h1.contDiffAt.log (by simp [Tan.param]))

/-- Proof of Theorem 6.1: `α_⋆ ‖(u, X)‖_⋆² ≤ Q_⋆(u, X) ≤ β_⋆ ‖(u, X)‖_⋆²`. -/
theorem quadratic_curvature_bounds (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    alphaRel V 1 * ‖ξ‖ ^ 2 ≤ inner ℝ (Lstar V ξ) ξ ∧
      inner ℝ (Lstar V ξ) ξ ≤ betaRel V 1 * ‖ξ‖ ^ 2 := by
  have h := Lstar_rayleigh hV ho ξ
  have h' := spectral_comparison hV ho
  exact ⟨(mul_le_mul_of_nonneg_right h'.1 (sq_nonneg _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right h'.2.2.1 (sq_nonneg _))⟩

/-- Proof of Theorem 6.1: `γ_⋆ ≥ max {β_⋆ / κ_⋆, 1 / (6 β_⋆)} ≥ 1 / √(6 κ_⋆)`. -/
theorem gammaStar_max_chain (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    max (betaRel V 1 / kappaRel V 1) (1 / (6 * betaRel V 1)) ≤ gammaStar V ∧
      1 / √(6 * kappaRel V 1) ≤ max (betaRel V 1 / kappaRel V 1) (1 / (6 * betaRel V 1)) := by
  refine ⟨gammaStar_lower hV ho, ?_⟩
  obtain ⟨-, hα, hαβ⟩ := curvature_rel hV Matrix.PosDef.one
  have hβ := hα.trans_le hαβ
  have hκ : 0 < kappaRel V 1 := div_pos hβ hα
  generalize kappaRel V 1 = κ at *
  generalize betaRel V 1 = β at *
  have h1 := le_max_left (β / κ) (1 / (6 * β))
  have h2 := le_max_right (β / κ) (1 / (6 * β))
  have h0 : 0 < max (β / κ) (1 / (6 * β)) := lt_max_of_lt_left (by positivity)
  refine abs_le_of_sq_le_sq' ?_ h0.le |>.2
  rw [div_pow, Real.sq_sqrt (by positivity), sq (max _ _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 (by positivity) h0.le)
  field_simp

/-! ## Proposition D.2: comparison of the two norms -/

omit [NeZero d] in
/-- Proof of Proposition D.2: `‖ξ‖_⋆² ≤ ‖ξ‖_{⋆,Δt}² ≤ (1 + Δt) ‖ξ‖_⋆²`. -/
theorem normW_comparison {τ : ℝ} (hτ : 0 < τ) (ξ : Tan d) :
    ‖ξ‖ ^ 2 ≤ normW τ ξ ^ 2 ∧ normW τ ξ ^ 2 ≤ (1 + τ) * ‖ξ‖ ^ 2 := by
  have h := LinearizedUpdatesAux.innerW_bounds hτ ξ
  rw [normW, Real.sq_sqrt ((sq_nonneg _).trans h.1)]
  exact h

/-! ## Lemma D.4: finiteness of the moments -/

/-- Proof of Lemma D.4: the integrals bounded there are finite. For symmetric `U`, `‖Uy‖⁴` is
integrable; the kernel `𝒦_{ξ,η}`, the Gaussian score `q_ζ` and `U Dy[ζ]` are in `L²(ρ_a)`; the
derivative `D𝒦_{ξ,η}[ζ]` and the product `𝒦_{ξ,η} q_ζ` are integrable. The covariance band of the
lemma is not needed for this. -/
theorem kernel_memLp (hV : UniformCurvature V) (a ξ η ζ : Tan d) {U : Mat d} (hU : U.IsSymm) :
    Integrable (fun x => ‖act U (HessianVariationAux.ys a x)‖ ^ 4) (law a.param) ∧
      MemLp (kerK V a ξ η) 2 (law a.param) ∧
      MemLp (fun x => inner ℝ ζ.vec (HessianVariationAux.ys a x) +
        1 / 2 * (inner ℝ (HessianVariationAux.ys a x) (act ζ.mat (HessianVariationAux.ys a x)) -
          (a.param.2⁻¹ * ζ.mat).trace)) 2 (law a.param) ∧
      MemLp (fun x => ‖act U (dotY a ζ x)‖) 2 (law a.param) ∧
      Integrable (kerD V a ξ η ζ) (law a.param) ∧
      Integrable (fun x => kerK V a ξ η x * HessianVariationAux.qs a ζ x) (law a.param) := by
  have h := LocalIdentitiesAux.star hV
  have l2 {f : Vec d → ℝ} (hf : HessianVariationAux.PG f) : MemLp f 2 (law a.param) :=
    (memLp_two_iff_integrable_sq hf.cont.aestronglyMeasurable).2 (hf.sq.integrable_law _)
  have hK := LocalIdentitiesAux.pg_kerK h a ξ η
  have hq := HessianVariationAux.PG.qs a ζ
  have h1 := (LocalIdentitiesAux.pg_norm_act_ys a U).sq.sq
  have h2 := LocalIdentitiesAux.pg_norm_act_dotY a (Tan.mk 0 U) ζ
  rw [Tan.mat_mk hU] at h2
  refine ⟨?_, l2 hK, ?_, l2 h2, (LocalIdentitiesAux.pg_kerD h a ξ η ζ).integrable_law _,
    (hK.mul hq).integrable_law _⟩
  · simpa only [← pow_mul] using h1.integrable_law a.param
  · convert l2 hq using 2 with x
    rw [HessianVariationAux.qs, HessianVariationAux.prec]; ring

/-! ## Proposition D.5: the radius and the threshold -/

/-- Proof of Proposition D.5: with `R = γ_⋆ / (256 β_⋆)` and `δ = c₀ α_⋆ γ_⋆² / β_⋆²`, where
`c₀ ≤ 2⁻²⁴`, one has `δ ≤ 1/32` and `8 δ / α_⋆ ≤ R² / 9`; since `γ_⋆ ≤ 1 ≤ β_⋆`, also
`R ≤ 1/256`. -/
theorem local_radius_bounds (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {c₀ R δ : ℝ}
    (hc : c₀ ≤ 2⁻¹ ^ 24) (hR : R = gammaStar V / (256 * betaRel V 1))
    (hδ : δ = c₀ * (alphaRel V 1 * gammaStar V ^ 2 / betaRel V 1 ^ 2)) :
    δ ≤ 1 / 32 ∧ 8 * δ / alphaRel V 1 ≤ R ^ 2 / 9 ∧
      gammaStar V ≤ 1 ∧ 1 ≤ betaRel V 1 ∧ R ≤ 1 / 256 := by
  obtain ⟨h1, -, h2, h3⟩ := radius_eq hV ho
  obtain ⟨-, hγ, hΛ⟩ := gammaStar_le_one hV ho
  have hα : 0 < alphaRel V 1 := (LocalConvergenceAux.normalized hV).pos
  have h4 : δ ≤ 2⁻¹ ^ 24 * localThreshold V := threshold_mono hV hc hδ.le
  rw [← hR] at h1 h3
  refine ⟨h4.trans h2, ?_, hγ, hΛ.trans (spectral_comparison hV ho).2.2.1, h1⟩
  rw [div_le_iff₀ hα]
  rw [div_pow] at h3
  linarith

end FisherRaoGVI
