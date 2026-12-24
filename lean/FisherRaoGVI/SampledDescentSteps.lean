module

public import FisherRaoGVI.Scalar
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Retraction
public import FisherRaoGVI.KL
public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.Sampling
public import FisherRaoGVI.SampledDescent
public import FisherRaoGVI.Stochastic
public import FisherRaoGVI.Complements
public import FisherRaoGVI.SamplingExamples
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic

/-! # The displays in the proof of Lemma C.2

Throughout, `M̂ = C^{1/2} Ĥ C^{1/2}` and `κ_P = β / α` in `P`-normalized coordinates. The two scalar
bounds in that proof are `Scalar.log_ratio_bound` and `Scalar.log_ratio_remainder`; the two second
moments are `sampledGrad_second_moment` and `sampledHess_second_moment`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ} {α β τ : ℝ}

open scoped Matrix.Norms.L2Operator in
/-- The matrix `W` in the proof of Lemma C.2: `Δt (I - M̂)` for the Riemannian update and
`log (1 + Δt) I - log (I + Δt M̂)` for the Bregman update. -/
noncomputable def updateW (u : Update) (τ : ℝ) (M' : Mat d) : Mat d :=
  match u with
  | .riemannian => τ • (1 - M')
  | .bregman => Real.log (1 + τ) • 1 - CFC.log (1 + τ • M')

namespace SampledDescentStepsAux

open SampledDescentAux (dg dg_sub dg_one dg_smul dg_isSymm)

open scoped Matrix.Norms.L2Operator in
theorem log_dg {U : Mat d} {w : Fin d → ℝ} (h : U * Uᵀ = 1) (hw : ∀ i, 0 < w i) :
    CFC.log (dg U w) = dg U fun i => Real.log (w i) := by
  have h1 : IsSelfAdjoint (dg U fun i => Real.log (w i)) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (dg_isSymm _ _).eq
  have h2 := CFC.log_exp _ h1
  rw [exp_diag h] at h2
  simpa only [Real.exp_log (hw _)] using h2

/-- The eigenvalue of `W` at the eigenvalue `x` of `M̂`. -/
noncomputable def eigW (u : Update) (τ x : ℝ) : ℝ :=
  match u with
  | .riemannian => τ * (1 - x)
  | .bregman => Real.log ((1 + τ) / (1 + τ * x))

theorem updateW_dg {U : Mat d} {μ : Fin d → ℝ} (h : U * Uᵀ = 1) (hτ : 0 < τ) (hμ : ∀ i, 0 ≤ μ i)
    (u : Update) : updateW u τ (dg U μ) = dg U fun i => eigW u τ (μ i) := by
  have hp (i) : 0 < 1 + τ * μ i := by have := hμ i; positivity
  cases u with
  | riemannian => rw [updateW, ← dg_one h, dg_sub, dg_smul]; rfl
  | bregman =>
    have e : 1 + τ • dg U μ = dg U fun i => 1 + τ * μ i := by
      rw [dg_smul, eq_comm, ← sub_eq_iff_eq_add, dg_sub, ← dg_one h]
      congr 2; ext i; ring
    rw [updateW, e, log_dg h hp, ← dg_one h, dg_smul, dg_sub]
    congr 2; ext i
    rw [eigW, Real.log_div (by positivity) (hp i).ne', mul_one]

theorem eigW_bound {κ x : ℝ} (hτ : 0 < τ) (h0 : 0 ≤ x) (h1 : x ≤ κ) (hκ : 1 ≤ κ) (u : Update) :
    |eigW u τ x| ≤ τ * |1 - x| := by
  cases u with
  | riemannian => rw [eigW, abs_mul, abs_of_pos hτ]
  | bregman => exact Scalar.log_ratio_bound hτ h0 h1 hκ

theorem kappa_mul_le_one (hα : 0 < α) (hαβ : α ≤ β) (hτ' : τ ≤ (β / α)⁻¹) : β / α * τ ≤ 1 := by
  have hκ : 0 < β / α := div_pos (hα.trans_le hαβ) hα
  calc β / α * τ ≤ β / α * (β / α)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hκ.ne'

/-- `M̂` diagonalized. -/
theorem diag_sampled (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hB : 0 < B) (ξ : Fin B → Vec d) :
    ∃ (U : Mat d) (μ : Fin d → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2 = dg U μ ∧ (∀ i, 0 ≤ μ i) ∧ ∀ i, μ i ≤ β / α :=
  SampledDescentAux.diag_M h.pos h.le ha hC (SampledDescentAux.hessHat_bd h hB a ξ)

theorem opNorm_dg_le {U : Mat d} {w : Fin d → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, |w i| ≤ c) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dg U w)‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  change ‖act (dg U w) v‖ ≤ _
  have h3 : (dg U w)ᵀ * dg U w ≤ (c ^ 2) • (1 : Mat d) := by
    rw [(dg_isSymm U w).eq, SampledDescentAux.dg_mul h2]
    refine (diag_le_smul_one_iff h1 h2).2 fun i => ?_
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
  have h4 := LocalSpectralAux.form_mono h3 v
  rw [LocalSpectralAux.act_smul_one, inner_smul_right, real_inner_self_eq_norm_sq,
    ← KLAux.norm_sq_act, ← mul_pow] at h4
  exact le_of_sq_le_sq h4 (by positivity)

open scoped Matrix.Norms.L2Operator in
theorem continuous_updateW {X : Type*} [TopologicalSpace X] {M' : X → Mat d} (hM : Continuous M')
    (h0 : ∀ x, 0 ≤ M' x) (hτ : 0 < τ) (u : Update) : Continuous fun x => updateW u τ (M' x) := by
  cases u with
  | riemannian => exact (continuous_const.sub hM).const_smul τ
  | bregman =>
    refine continuous_const.sub (CFC.continuousOn_log.comp_continuous
      (continuous_const.add (hM.const_smul τ)) fun x => ?_)
    have : (1 + τ • M' x).PosDef := Matrix.PosDef.one.add_posSemidef
      ((Matrix.nonneg_iff_posSemidef.1 (h0 x)).smul hτ.le)
    exact ⟨this.isHermitian, this.isUnit⟩

theorem updateW_loewner (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹) (hB : 0 < B) (u : Update)
    (ξ : Fin B → Vec d) :
    (updateW u τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2)).IsSymm ∧
      (-1 : ℝ) • (1 : Mat d) ≤ updateW u τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2) ∧
      updateW u τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2) ≤ (1 : ℝ) • (1 : Mat d) := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_sampled h ha hC hB ξ
  have hκ : 1 ≤ β / α := (one_le_div h.pos).2 h.le
  have hw (i) : |eigW u τ (μ i)| ≤ 1 := by
    refine (eigW_bound hτ (h4 i) (h5 i) hκ u).trans (le_trans ?_ (kappa_mul_le_one h.pos h.le hτ'))
    rw [mul_comm (β / α)]
    exact mul_le_mul_of_nonneg_left (SampledDescentAux.abs_one_sub_le (h4 i) (h5 i) hκ) hτ.le
  rw [h3, updateW_dg h1 hτ h4]
  exact ⟨dg_isSymm _ _, (smul_one_le_diag_iff h1 h2).2 fun i => (abs_le.1 (hw i)).1,
    (diag_le_smul_one_iff h1 h2).2 fun i => (abs_le.1 (hw i)).2⟩

/-- The inner product of the exact and the sampled Fisher–Rao gradients. -/
theorem metricInner_grad {a : Param d} (ha : a.2.PosDef) (g' : Vec d) (H' : Mat d) :
    metricInner a (gradOf a (score V a) (meanHess V a)) (gradOf a g' H') =
      inner ℝ (score V a) (act a.2 g') + ((1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) *
        (1 - CFC.sqrt a.2 * H' * CFC.sqrt a.2)).trace / 2 := by
  have h1 := slope_eq (V := V) ha (-act a.2 g') (CFC.sqrt a.2 * H' * CFC.sqrt a.2 - 1)
  have e : CFC.sqrt a.2 * (CFC.sqrt a.2 * H' * CFC.sqrt a.2 - 1) * CFC.sqrt a.2 =
      a.2 * H' * a.2 - a.2 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sqrt_mul_sqrt ha]
    conv_rhs => rw [← sqrt_mul_sqrt ha]
    simp only [Matrix.mul_assoc]
    rw [sqrt_mul_sqrt ha]
  rw [e] at h1
  rw [gradOf, gradOf, ← gradOf, ← h1, slope, inner_neg_right, neg_neg, ← neg_sub 1 (_ * _),
    ← neg_sub 1 (_ * H' * _), neg_mul_neg]

theorem frob_integrable (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B) :
    Integrable (fun ξ : Fin B → Vec d =>
      frobSq (1 - CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2)) (batch d B) := by
  have h1 := SampledDescentAux.hess_lin (B := B) h ha hB
    (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) (CFC.sqrt a.2)
  have h2 := SampledDescentAux.frob_int (B := B) h ha hB
  have key := fun ξ : Fin B → Vec d =>
    (SamplingExamplesAux.second_moment_split h ha 0 (hessHat V a ξ)).1
  simp only [key]
  exact ((integrable_const _).sub (h1.1.const_mul 2)).add h2.1

/-- `E √X ≤ √(E X)`. -/
theorem integral_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (h0 : ∀ ω, 0 ≤ X ω) (hX : Integrable X μ) :
    Integrable (fun ω => √(X ω)) μ ∧ ∫ ω, √(X ω) ∂μ ≤ √(∫ ω, X ω ∂μ) := by
  have hm : AEStronglyMeasurable (fun ω => √(X ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hX.1
  have hL : MemLp (fun ω => √(X ω)) 2 μ :=
    (memLp_two_iff_integrable_sq hm).2 (by simpa only [Real.sq_sqrt (h0 _)] using hX)
  refine ⟨hL.integrable (by norm_num), Real.le_sqrt_of_sq_le ?_⟩
  have h1 := variance_nonneg (fun ω => √(X ω)) μ
  rw [variance_eq_sub hL] at h1
  simp only [Pi.pow_apply, Real.sq_sqrt (h0 _)] at h1
  linarith

end SampledDescentStepsAux

open SampledDescentStepsAux

/-! ## The two updates through the retraction -/

/-- Proof of Lemma C.2: `0 ≼ M̂ ≼ κ_P I` for every realization of the batch. -/
theorem sampledM_bounds (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hB : 0 < B) (ξ : Fin B → Vec d) :
    0 ≤ CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2 ∧
      CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2 ≤ (β / α) • (1 : Mat d) := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_sampled h ha hC hB ξ
  rw [h3, ← zero_smul ℝ (1 : Mat d)]
  exact ⟨(smul_one_le_diag_iff h1 h2).2 h4, (diag_le_smul_one_iff h1 h2).2 h5⟩

/-- Proof of Lemma C.2: `a⁺ = Retr_a(Δt C ĝ, C^{1/2} W C^{1/2})` for both sampled updates.
The second argument of `retr` is the normalized tangent `W`. -/
theorem sampledStep_eq_retr (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hB : 0 < B) (u : Update) (e : Estimator)
    (ξ : Fin B → Vec d) :
    sampledStep u e V τ a ξ = retr a (τ • act a.2 (scoreHat e V a ξ))
      (updateW u τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2)) := by
  cases u with
  | riemannian => rfl
  | bregman =>
    obtain ⟨U, μ, h1, h2, h3, h4, -⟩ := diag_sampled h ha hC hB ξ
    refine Prod.ext rfl ?_
    have hr (i) : 0 < (1 + τ) / (1 + τ * μ i) := by have := h4 i; positivity
    rw [sampledStep, SampledDescentAux.breg_cov ha h1 h2 hτ h3 h4, h3, updateW_dg h1 hτ h4, retr,
      exp_diag h1]
    simp only [eigW, Real.exp_log (hr _)]

/-- Proof of Lemma C.2: `log ((1 + Δt) / (1 + Δt x)) = ∫ₓ¹ Δt / (1 + Δt s) ds` for `x ≥ 0`. -/
theorem log_ratio_eq_integral {x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    Real.log ((1 + τ) / (1 + τ * x)) = ∫ s in x..1, τ / (1 + τ * s) := by
  have hp : ∀ s ∈ Set.uIcc x 1, 0 < 1 + τ * s := fun s hs => by
    have : 0 ≤ s := (le_min hx zero_le_one).trans hs.1
    positivity
  have hd : ∀ s ∈ Set.uIcc x 1, HasDerivAt (fun s => Real.log (1 + τ * s)) (τ / (1 + τ * s)) s :=
    fun s hs => by simpa using (((hasDerivAt_id s).const_mul τ).const_add 1).log (hp s hs).ne'
  have hc : ContinuousOn (fun s => τ / (1 + τ * s)) (Set.uIcc x 1) :=
    continuousOn_const.div (by fun_prop) fun s hs => (hp s hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, mul_one,
    Real.log_div (by positivity) (by positivity)]

/-- Proof of Lemma C.2: `‖W‖_op ≤ κ_P Δt ≤ 1` for both updates. -/
theorem updateW_opNorm_le (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹) (hB : 0 < B) (u : Update)
    (ξ : Fin B → Vec d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (updateW u τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2))‖ ≤ β / α * τ ∧
      β / α * τ ≤ 1 := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_sampled h ha hC hB ξ
  have hκ : 1 ≤ β / α := (one_le_div h.pos).2 h.le
  refine ⟨?_, kappa_mul_le_one h.pos h.le hτ'⟩
  rw [h3, updateW_dg h1 hτ h4]
  refine opNorm_dg_le h1 h2 (by positivity) fun i => ?_
  refine (eigW_bound hτ (h4 i) (h5 i) hκ u).trans ?_
  rw [mul_comm (β / α)]
  exact mul_le_mul_of_nonneg_left (SampledDescentAux.abs_one_sub_le (h4 i) (h5 i) hκ) hτ.le

/-- Proof of Lemma C.2: `‖W‖_F ≤ Δt ‖I - M̂‖_F` for both updates. -/
theorem updateW_frob_le (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hB : 0 < B) (u : Update) (ξ : Fin B → Vec d) :
    √(frobSq (updateW u τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2))) ≤
      τ * √(frobSq (1 - CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2)) := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_sampled h ha hC hB ξ
  have hκ : 1 ≤ β / α := (one_le_div h.pos).2 h.le
  have e' : 1 - SampledDescentAux.dg U μ = SampledDescentAux.dg U fun i => 1 - μ i := by
    rw [← SampledDescentAux.dg_one h1, SampledDescentAux.dg_sub]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (frobSq_nonneg _), h3, updateW_dg h1 hτ h4, e', frobSq_diag h2,
    frobSq_diag h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← sq_abs, ← sq_abs (τ * _), abs_mul, abs_of_pos hτ]
  exact pow_le_pow_left₀ (abs_nonneg _) (eigW_bound hτ (h4 i) (h5 i) hκ u) 2

/-- Proof of Lemma C.2: `‖W - Δt (I - M̂)‖_F ≤ κ_P Δt² ‖I - M̂‖_F` for the Bregman update. -/
theorem updateW_remainder_le (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hB : 0 < B) (ξ : Fin B → Vec d) :
    √(frobSq (updateW .bregman τ (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2) -
        τ • (1 - CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2))) ≤
      β / α * τ ^ 2 * √(frobSq (1 - CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2)) := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_sampled h ha hC hB ξ
  have hκ : 1 ≤ β / α := (one_le_div h.pos).2 h.le
  have e' : 1 - SampledDescentAux.dg U μ = SampledDescentAux.dg U fun i => 1 - μ i := by
    rw [← SampledDescentAux.dg_one h1, SampledDescentAux.dg_sub]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (frobSq_nonneg _), h3, updateW_dg h1 hτ h4, e',
    SampledDescentAux.dg_smul, SampledDescentAux.dg_sub, frobSq_diag h2, frobSq_diag h2,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : 0 ≤ β / α * τ ^ 2 := by positivity
  rw [← mul_pow, ← sq_abs, ← sq_abs (_ * (1 - μ i)), abs_mul, abs_of_nonneg hs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Scalar.log_ratio_remainder hτ (h4 i) (h5 i) hκ) 2

/-- Proof of Lemma C.2: "This remainder is identically zero for the Riemannian update." -/
theorem updateW_remainder_riemannian (τ : ℝ) (M' : Mat d) :
    updateW .riemannian τ M' - τ • (1 - M') = 0 := sub_self _

/-! ## The descent estimate for one realization -/

/-- Proof of Lemma C.2, the descent estimate for every realization of the batch, for both updates:
`Δ(a⁺) - Δ(a) ≤ -Δt gᵀCĝ - ½ tr((I - M) W) + κ_P Δt² (ĝᵀCĝ + ½ ‖I - M̂‖²_F)`, and the right-hand
side equals `-Δt ⟨grad ℰ, ĝrad ℰ⟩_a + κ_P Δt² ‖ĝrad ℰ‖²_a - ½ tr((I - M) [W - Δt (I - M̂)])`. -/
theorem sampled_pathwise_descent (h : Normalized V α β) (opt : Param d) {a : Param d}
    (ha : a.2.PosDef) (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹)
    (hB : 0 < B) (u : Update) (e : Estimator) (ξ : Fin B → Vec d) :
    let M := CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2
    let M' := CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2
    let W := updateW u τ M'
    let g := score V a
    let g' := scoreHat e V a ξ
    let bound := -τ * inner ℝ g (act a.2 g') - ((1 - M) * W).trace / 2 +
      β / α * τ ^ 2 * (inner ℝ g' (act a.2 g') + frobSq (1 - M') / 2)
    gap V opt (sampledStep u e V τ a ξ) - gap V opt a ≤ bound ∧
      bound = -τ * metricInner a (gradOf a g (meanHess V a)) (gradOf a g' (hessHat V a ξ)) +
        β / α * τ ^ 2 * metricSq a (gradOf a g' (hessHat V a ξ)).1 (gradOf a g' (hessHat V a ξ)).2 -
        ((1 - M) * (W - τ • (1 - M'))).trace / 2 := by
  intro M M' W g g' bound
  obtain ⟨c, hc⟩ := objective_eq_energy h
  obtain ⟨w1, w2, w3⟩ := updateW_loewner h ha hC hτ hτ' hB u ξ
  have hκ : 1 ≤ β * α⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div h.pos).2 h.le
  constructor
  · have hfr : frobSq W ≤ τ ^ 2 * frobSq (1 - M') := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (updateW_frob_le h ha hC hτ hB u ξ) 2
      rwa [mul_pow, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt (frobSq_nonneg _)] at h1
    have key := retraction_upper h ha hC hκ (τ • act a.2 g') w1 w2 w3
    rw [← div_eq_mul_inv, SampledDescentAux.inner_step ha, slope, inner_smul_right] at key
    have e1 : ((M - 1) * W).trace = -((1 - M) * W).trace := by
      rw [← neg_sub, Matrix.neg_mul, Matrix.trace_neg]
    change _ ≤ energy V a + (-(τ * inner ℝ g (act a.2 g')) + ((M - 1) * W).trace / 2) +
      β / α * (τ ^ 2 * inner ℝ g' (act a.2 g') + frobSq W / 2) at key
    have h2 := mul_le_mul_of_nonneg_left hfr (div_pos (h.pos.trans_le h.le) h.pos).le
    rw [sampledStep_eq_retr h ha hC hτ hB, gap, gap, hc _ ha, hc _ (retr_posDef ha _ w1)]
    simp only [bound]
    rw [e1] at key
    linarith
  · have e1 : ((1 - M) * (W - τ • (1 - M'))).trace =
        ((1 - M) * W).trace - τ * ((1 - M) * (1 - M')).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [metricInner_grad ha, (SamplingExamplesAux.second_moment_split h ha _ _).2, e1]
    simp only [bound]
    ring

/-- Proof of Lemma C.2, the Riemannian update, where the trace remainder vanishes:
`Δ(a⁺) - Δ(a) ≤ -Δt ⟨grad ℰ, ĝrad ℰ⟩_a + κ_P Δt² ‖ĝrad ℰ‖²_a` for every realization. -/
theorem sampled_riem_pathwise_descent (h : Normalized V α β) (opt : Param d) {a : Param d}
    (ha : a.2.PosDef) (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹)
    (hB : 0 < B) (e : Estimator) (ξ : Fin B → Vec d) :
    gap V opt (sampledStep .riemannian e V τ a ξ) - gap V opt a ≤
      -τ * metricInner a (gradOf a (score V a) (meanHess V a))
          (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)) +
        β / α * τ ^ 2 * metricSq a (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)).1
          (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)).2 := by
  obtain ⟨h1, h2⟩ := sampled_pathwise_descent h opt ha hC hτ hτ' hB .riemannian e ξ
  refine (h1.trans_eq h2).trans_eq ?_
  rw [updateW_remainder_riemannian]
  simp

/-! ## The trace remainder of the Bregman update in expectation -/

/-- Proof of Lemma C.2: `√(x (x + y)) ≤ x + y / 2` for `x, y ≥ 0`. -/
theorem sqrt_mul_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * (x + y)) ≤ x + y / 2 :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg y]⟩

/-- Proof of Lemma C.2, the trace remainder of the Bregman update:
`-½ E[tr((I - M) [W - Δt (I - M̂)])] ≤ (κ_P Δt² / 2) ‖I - M‖_F √(‖I - M‖²_F + Ψ / B)`, which is at
most `(κ_P Δt² / 2) ‖I - M‖²_F + (κ_P Δt² / (4 B)) Ψ`. -/
theorem bregman_remainder_expectation (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hB : 0 < B) :
    let M := CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2
    let M' := fun ξ : Fin B → Vec d => CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2
    let R := fun ξ => ((1 - M) * (updateW .bregman τ (M' ξ) - τ • (1 - M' ξ))).trace
    Integrable R (batch d B) ∧
      -(1 / 2) * ∫ ξ, R ξ ∂batch d B ≤
        β / α * τ ^ 2 / 2 * √(frobSq (1 - M)) * √(frobSq (1 - M) + hessVar V a / B) ∧
      β / α * τ ^ 2 / 2 * √(frobSq (1 - M)) * √(frobSq (1 - M) + hessVar V a / B) ≤
        β / α * τ ^ 2 / 2 * frobSq (1 - M) + β / α * τ ^ 2 / (4 * B) * hessVar V a := by
  intro M M' R
  have hβ : 0 < β := h.pos.trans_le h.le
  have hs : 0 ≤ β / α * τ ^ 2 := by have := h.pos; positivity
  have hM : Continuous M' := (continuous_const.matrix_mul
    (SampledDescentAux.hessHat_continuous h a)).matrix_mul continuous_const
  have hRc : Continuous R := (continuous_const.matrix_mul ((continuous_updateW hM
    (fun ξ => (sampledM_bounds h ha hC hB ξ).1) hτ .bregman).sub
      ((continuous_const.sub hM).const_smul τ))).matrix_trace
  obtain ⟨hf, hf'⟩ := integral_sqrt_le (fun ξ => frobSq_nonneg (1 - M' ξ)) (frob_integrable h ha hB)
  have hle (ξ) : |R ξ| ≤ √(frobSq (1 - M)) * (β / α * τ ^ 2) * √(frobSq (1 - M' ξ)) := by
    have h1 := HessianVariationAux.abs_trace_le (Real.sq_sqrt (frobSq_nonneg (1 - M))).ge
      (Real.sq_sqrt (frobSq_nonneg (updateW .bregman τ (M' ξ) - τ • (1 - M' ξ)))).ge
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (updateW_remainder_le h ha hC hτ hB ξ)
      (Real.sqrt_nonneg _))
  have hi : Integrable R (batch d B) :=
    (hf.const_mul _).mono' hRc.aestronglyMeasurable (.of_forall hle)
  refine ⟨hi, ?_, ?_⟩
  · have h1 : -∫ ξ, R ξ ∂batch d B ≤
        √(frobSq (1 - M)) * (β / α * τ ^ 2) * ∫ ξ, √(frobSq (1 - M' ξ)) ∂batch d B := by
      rw [← integral_neg, ← integral_const_mul]
      exact integral_mono hi.neg (hf.const_mul _) fun ξ => (neg_le_abs _).trans (hle ξ)
    rw [sampledHess_second_moment (SampledDescentAux.uniform h) ha hB] at hf'
    have h2 := mul_le_mul_of_nonneg_left hf'
      (mul_nonneg (Real.sqrt_nonneg (frobSq (1 - M))) hs)
    linarith
  · have hy : 0 ≤ hessVar V a / B := div_nonneg (StochasticAux.hessVar_nonneg V a) B.cast_nonneg
    have h1 := mul_le_mul_of_nonneg_left (sqrt_mul_add_le (frobSq_nonneg (1 - M)) hy)
      (div_nonneg hs two_pos.le)
    rw [Real.sqrt_mul (frobSq_nonneg _), ← mul_assoc] at h1
    refine h1.trans_eq ?_
    field_simp
    ring

end FisherRaoGVI
