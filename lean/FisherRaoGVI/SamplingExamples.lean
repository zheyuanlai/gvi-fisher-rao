module

public import FisherRaoGVI.Basic
public import FisherRaoGVI.Affine
public import FisherRaoGVI.Taylor
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Stein
public import FisherRaoGVI.KL
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Remarks
public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.Sampling
public import FisherRaoGVI.SampledDescent
public import FisherRaoGVI.HessianVariance
public import FisherRaoGVI.Stochastic
public import FisherRaoGVI.Equivariance
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic

/-! # Section 5 and Appendix C: the Gaussian score, Gaussian targets, and equality in law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ}

/-- The Lebesgue density `ρ_a(x) = ((2π)ᵈ det C)^{-1/2} exp (-(x - m)ᵀ C⁻¹ (x - m) / 2)` of
`N(m, C)`. -/
def gaussDensity (a : Param d) (x : Vec d) : ℝ :=
  (√((2 * Real.pi) ^ d * a.2.det))⁻¹ *
    Real.exp (-inner ℝ (x - a.1) (act a.2⁻¹ (x - a.1)) / 2)

/-- The potential `(x - μ)ᵀ Q (x - μ) / 2` of the Gaussian target with mean `μ` and
precision `Q`. -/
def quadPotential (μ : Vec d) (Q : Mat d) (x : Vec d) : ℝ := inner ℝ (x - μ) (act Q (x - μ)) / 2

namespace SamplingExamplesAux

theorem quad_eq_pull (μ : Vec d) {Q : Mat d} (hQ : Q.PosDef) :
    quadPotential μ Q = pullV (stdV d) (CFC.sqrt Q) (-act (CFC.sqrt Q) μ) := by
  funext x
  rw [pullV, stdV, quadPotential, neg_add_eq_sub, ← AffineAux.act_sub, KLAux.norm_sq_act,
    OptimumAux.sqrt_transpose hQ, sqrt_mul_sqrt hQ]

theorem quad_deriv (μ : Vec d) {Q : Mat d} (hQ : Q.PosDef) (x : Vec d) :
    gradient (quadPotential μ Q) x = act Q (x - μ) ∧ hess (quadPotential μ Q) x = Q := by
  have h2 : ContDiff ℝ 2 (stdV d) := stdV_normalized.contDiff
  rw [quad_eq_pull μ hQ, gradient_pullV h2, hess_pullV h2, RemarksAux.gradient_stdV,
    RemarksAux.hess_stdV, neg_add_eq_sub, ← AffineAux.act_sub, ← AffineAux.act_mul,
    OptimumAux.sqrt_transpose hQ, Matrix.mul_one, sqrt_mul_sqrt hQ]
  exact ⟨rfl, rfl⟩

theorem quad_contDiff (μ : Vec d) {Q : Mat d} (hQ : Q.PosDef) :
    ContDiff ℝ 2 (quadPotential μ Q) := by
  rw [quad_eq_pull μ hQ]
  exact stdV_normalized.contDiff.comp (contDiff_const.add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) : Vec d →L[ℝ] Vec d).contDiff)

/-- Adding a constant changes neither the gradient nor the Hessian. -/
theorem deriv_add_const {f : Vec d → ℝ} {k : ℝ} (h : ∀ x, V x = f x + k) (x : Vec d) :
    gradient V x = gradient f x ∧ hess V x = hess f x := by
  have e : fderiv ℝ V = fderiv ℝ f := by
    funext y; rw [show V = fun x => f x + k from funext h, fderiv_add_const]
  exact ⟨by rw [gradient, gradient, e], by simp only [hess, e]⟩

theorem gradient_neg_add_const {f : Vec d → ℝ} {k : ℝ} (h : ∀ x, V x = -f x + k) (x : Vec d) :
    gradient V x = -gradient f x := by
  have e : fderiv ℝ V x = -fderiv ℝ f x := by
    rw [show V = fun x => -f x + k from funext h, fderiv_add_const, fderiv_fun_neg]
  rw [gradient, gradient, e, map_neg]

theorem Z0_eq (d : ℕ) : HessianVariationAux.Z0 d = √((2 * Real.pi) ^ d) := by
  rw [HessianVariationAux.Z0, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    finrank_euclideanSpace_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1 <;> ring

theorem log_gaussDensity {a : Param d} (ha : a.2.PosDef) (x : Vec d) :
    Real.log (gaussDensity a x) =
      -quadPotential a.1 a.2⁻¹ x + Real.log (√((2 * Real.pi) ^ d * a.2.det))⁻¹ := by
  have := ha.det_pos
  rw [gaussDensity, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, quadPotential]
  ring

theorem sqrt_inv_mul_inv {C : Mat d} (hC : C.PosDef) : C⁻¹ * CFC.sqrt C = (CFC.sqrt C)⁻¹ := by
  have h := (sqrt_posDef hC).det_pos.ne'.isUnit
  conv_lhs => rw [← sqrt_mul_sqrt hC]
  rw [sqrt_mul_sqrt hC, ← sqrt_mul_sqrt hC, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [sqrt_mul_sqrt hC, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- For a Gaussian target the whitened score is affine, so its variance is explicit. -/
theorem meanVar_gaussian (hV : UniformCurvature V) {μ : Vec d} {Q : Mat d}
    (hg : ∀ x, gradient V x = act Q (x - μ)) {a : Param d} (ha : a.2.PosDef) (δ : ℝ) :
    SamplingAux.meanVar V a δ = frobSq (CFC.sqrt a.2 * Q * CFC.sqrt a.2 - δ • 1) := by
  set D := CFC.sqrt a.2 * Q * CFC.sqrt a.2 - δ • 1 with hD
  set w := act (CFC.sqrt a.2) (act Q (a.1 - μ)) with hw
  have ht (i) (z : Vec d) : SamplingAux.term (SamplingAux.whiten V a) δ i z = w i + act D z i := by
    rw [SamplingAux.term, SamplingAux.gradient_whiten hV ha, hg, samplePt, add_sub_right_comm,
      AffineAux.act_add, AffineAux.act_add, ← hw, ← AffineAux.act_mul, ← AffineAux.act_mul, hD]
    simp [act]
    ring
  have h0 (i) : Integrable (fun z : Vec d => act D z i) (stdG d) := by
    simp only [AffineAux.act_apply]
    exact integrable_finsetSum _ fun j _ => (integrable_entry j).const_mul _
  have h1 (i) : ∫ z : Vec d, act D z i ∂stdG d = 0 := by
    simp only [AffineAux.act_apply]
    rw [integral_finsetSum _ fun j _ => (integrable_entry j).const_mul _]
    simp [integral_const_mul, integral_entry]
  have h2 (i) : ∫ z : Vec d, (w i + act D z i) ∂stdG d = w i := by
    rw [integral_add (integrable_const _) (h0 i), h1]
    simp
  have h3 := integral_norm_sq_affine (0 : Vec d) D
  simp only [SamplingAux.meanVar, ht, h2, add_sub_cancel_left]
  rw [← integral_finsetSum]
  · simpa [EuclideanSpace.real_norm_sq_eq] using h3
  · intro i _
    have h4 : MemLp (fun z : Vec d => act D z i) 2 (stdG d) := by
      simp only [AffineAux.act_apply]
      exact memLp_finsetSum _ fun j _ => (SamplingAux.memLp_entry j).const_mul _
    exact h4.integrable_sq

end SamplingExamplesAux

open SamplingExamplesAux

/-! ## The Gaussian score and the STL estimator -/

/-- `gaussDensity a` is the Lebesgue density of `ρ_a = N(m, C)`. -/
theorem law_eq_gaussDensity {a : Param d} (ha : a.2.PosDef) :
    law a = volume.withDensity fun x => ENNReal.ofReal (gaussDensity a x) := by
  have hZ := HessianVariationAux.Z0_pos (d := d)
  have hc : stdG d = volume.withDensity fun z =>
      ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - Real.log (HessianVariationAux.Z0 d))) := by
    rw [HessianVariationAux.stdG_density]
    congr 1; funext z
    rw [Real.exp_sub, Real.exp_log hZ, div_eq_mul_inv, mul_comm]
    congr 3; ring
  rw [KLAux.law_density hc ha]
  congr 1; funext x
  have hd := ha.det_pos
  rw [KLAux.logDens, Real.exp_sub, Real.exp_sub, Real.exp_log hZ, KLAux.norm_sq_act,
    KLAux.sqrt_inv_transpose_mul ha, gaussDensity, Z0_eq, Real.sqrt_mul (by positivity),
    ← Real.log_sqrt hd.le, Real.exp_log (Real.sqrt_pos.2 hd)]
  congr 1
  field_simp

/-- The Gaussian score is `∇ log ρ_a(x) = -C⁻¹ (x - m)`. -/
theorem gradient_log_gaussDensity {a : Param d} (ha : a.2.PosDef) (x : Vec d) :
    gradient (fun y => Real.log (gaussDensity a y)) x = -act a.2⁻¹ (x - a.1) := by
  rw [gradient_neg_add_const (log_gaussDensity ha), (quad_deriv a.1 ha.inv x).1]

/-- Section 5.1: `∇ log ρ_a(X) = -C^{-1/2} ξ` at the sample `X = m + C^{1/2} ξ`. -/
theorem gradient_log_gaussDensity_samplePt {a : Param d} (ha : a.2.PosDef) (z : Vec d) :
    gradient (fun y => Real.log (gaussDensity a y)) (samplePt a z) = -act (CFC.sqrt a.2)⁻¹ z := by
  rw [gradient_log_gaussDensity ha, samplePt, add_sub_cancel_left, ← AffineAux.act_mul,
    sqrt_inv_mul_inv ha]

/-- Section 5.1: the Gaussian score has zero expectation under `ρ_a`. -/
theorem gaussian_score_mean {a : Param d} (ha : a.2.PosDef) :
    Integrable (gradient fun y => Real.log (gaussDensity a y)) (law a) ∧
      ∫ x, gradient (fun y => Real.log (gaussDensity a y)) x ∂law a = 0 := by
  have hp : IsProbabilityMeasure (law a) := RemarksAux.isProb_law a
  have hi : Integrable (fun x : Vec d => x) (law a) :=
    (IsGaussian.memLp_id (multivariateGaussian a.1 a.2) 1 (by simp)).integrable le_rfl
  have e : (gradient fun y => Real.log (gaussDensity a y)) =
      fun x => (-Matrix.toEuclideanCLM (𝕜 := ℝ) a.2⁻¹ : Vec d →L[ℝ] Vec d) (x - a.1) :=
    funext fun x => gradient_log_gaussDensity ha x
  have hi' : Integrable (fun x => x - a.1) (law a) := hi.sub (integrable_const a.1)
  simp only [e]
  refine ⟨(-Matrix.toEuclideanCLM (𝕜 := ℝ) a.2⁻¹ : Vec d →L[ℝ] Vec d).integrable_comp hi', ?_⟩
  rw [ContinuousLinearMap.integral_comp_comm _ hi', integral_sub hi (integrable_const _),
    integral_const, probReal_univ, one_smul, law, integral_id_multivariateGaussian, sub_self,
    map_zero]

/-- Section 5.1: the STL estimator is the plain estimator minus the average of the Gaussian score
`∇ log ρ_a` at the samples. -/
theorem scoreHat_stl_eq {a : Param d} (ha : a.2.PosDef) (ξ : Fin B → Vec d) :
    scoreHat .stl V a ξ = scoreHat .plain V a ξ -
      (B : ℝ)⁻¹ • ∑ j, gradient (fun y => Real.log (gaussDensity a y)) (samplePt a (ξ j)) := by
  simp only [gradient_log_gaussDensity_samplePt ha, scoreHat, scoreTerm, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, smul_sub, smul_neg]
  abel

/-- Section 5.1: "the STL estimator subtracts the Gaussian score from the target score", where the
target density is `π = e^{-V} / ∫ e^{-V}`. -/
theorem scoreHat_stl_eq_log_ratio (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (ξ : Fin B → Vec d) :
    scoreHat .stl V a ξ = (B : ℝ)⁻¹ • ∑ j,
      (gradient (fun y => Real.log (Real.exp (-V y) / ∫ x, Real.exp (-V x))) (samplePt a (ξ j)) -
        gradient (fun y => Real.log (gaussDensity a y)) (samplePt a (ξ j))) := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have hZ : 0 < ∫ x, Real.exp (-V x) := integral_exp_pos (KLAux.integrable_exp_neg h)
  have e (x : Vec d) : gradient (fun y => Real.log (Real.exp (-V y) / ∫ x, Real.exp (-V x))) x =
      -gradient V x :=
    gradient_neg_add_const (k := -Real.log (∫ x, Real.exp (-V x))) (fun y => by
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, sub_eq_add_neg]) x
  simp only [e, gradient_log_gaussDensity_samplePt ha, scoreHat, scoreTerm, ← smul_neg,
    ← Finset.sum_neg_distrib, neg_sub_neg, neg_sub]

/-! ## Gaussian targets -/

/-- The Gaussian target with mean `μ` and precision `Q` has the potential `quadPotential μ Q`, which
satisfies Assumption 2.1. -/
theorem quadPotential_target (μ : Vec d) {Q : Mat d} (hQ : Q.PosDef) :
    UniformCurvature (quadPotential μ Q) ∧ target (quadPotential μ Q) = law (μ, Q⁻¹) := by
  have hR := (sqrt_posDef hQ).det_pos.ne'.isUnit
  constructor
  · obtain ⟨α, hα, h1⟩ := HessianVariationAux.exists_lower hQ
    obtain ⟨β, h2⟩ : ∃ β : ℝ, Q ≤ β • (1 : Mat d) := by
      obtain ⟨U, w, hU, hU', e⟩ := exists_diag (posDef_isSymm hQ)
      obtain ⟨β, hβ⟩ := Finite.exists_le w
      exact ⟨β, by rw [e]; exact (diag_le_smul_one_iff hU hU').2 hβ⟩
    refine ⟨quad_contDiff μ hQ, α, max α β, hα, le_max_left _ _, fun θ => ?_⟩
    rw [(quad_deriv μ hQ θ).2, inv_one]
    exact ⟨h1, h2.trans (StochasticAux.smul_mono_left zero_le_one (le_max_right _ _))⟩
  · have h1 := AffineAux.target_pull hR (stdV_normalized (d := d)).contDiff.continuous.measurable
      (-act (CFC.sqrt Q) μ)
    have h2 := law_pullA (b := -act (CFC.sqrt Q) μ) hR (a := (0, 1)) Matrix.PosDef.one
    rw [← quad_eq_pull μ hQ, RemarksAux.target_stdV, ← h2, ← AffineAux.coe_phi hR] at h1
    rw [(AffineAux.phi hR _).map_measurableEquiv_injective h1]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [pullA, zero_sub, neg_neg, ← AffineAux.act_mul, Matrix.nonsing_inv_mul _ hR,
        AffineAux.act_one]
    · simp only [pullA, Matrix.mul_one, Matrix.transpose_nonsing_inv, OptimumAux.sqrt_transpose hQ,
        ← Matrix.mul_inv_rev, sqrt_mul_sqrt hQ]

/-- For a Gaussian target `N(μ, Q⁻¹)`, whatever the additive constant in `V`:
`∇V(x) = Q (x - μ)` and `∇²V(x) = Q`. -/
theorem gaussian_target_deriv (hV : UniformCurvature V) {μ : Vec d} {Q : Mat d} (hQ : Q.PosDef)
    (hπ : target V = law (μ, Q⁻¹)) (x : Vec d) :
    gradient V x = act Q (x - μ) ∧ hess V x = Q := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have hZ : 0 < ∫ x, Real.exp (-V x) := integral_exp_pos (KLAux.integrable_exp_neg h)
  have hVc : Continuous V := hV.contDiff.continuous
  have hq : Continuous (quadPotential μ Q⁻¹⁻¹) := (quad_contDiff μ hQ.inv.inv).continuous
  have hD : gaussDensity (μ, Q⁻¹) = fun x => (√((2 * Real.pi) ^ d * Q⁻¹.det))⁻¹ *
      Real.exp (-quadPotential μ Q⁻¹⁻¹ x) := by
    funext x; rw [gaussDensity, quadPotential, neg_div]
  have hDc : Continuous (gaussDensity (μ, Q⁻¹)) := by rw [hD]; fun_prop
  rw [law_eq_gaussDensity (a := (μ, Q⁻¹)) hQ.inv, target, withDensity_eq_iff_of_sigmaFinite
    (by fun_prop) (by fun_prop)] at hπ
  replace hπ := (Continuous.ae_eq_iff_eq volume (ENNReal.continuous_ofReal.comp
    (by fun_prop : Continuous fun x => Real.exp (-V x) / ∫ x, Real.exp (-V x)))
    (ENNReal.continuous_ofReal.comp hDc)).1 hπ
  have h1 (x : Vec d) : V x = quadPotential μ Q x +
      (-Real.log (√((2 * Real.pi) ^ d * Q⁻¹.det))⁻¹ - Real.log (∫ x, Real.exp (-V x))) := by
    have hpos : 0 ≤ gaussDensity (μ, Q⁻¹) x := by rw [hD]; positivity
    have h2 := congrArg Real.log
      ((ENNReal.ofReal_eq_ofReal_iff (by positivity) hpos).1 (congrFun hπ x))
    rw [log_gaussDensity (a := (μ, Q⁻¹)) hQ.inv, Real.log_div (Real.exp_pos _).ne' hZ.ne',
      Real.log_exp, Matrix.nonsing_inv_nonsing_inv _ hQ.det_pos.ne'.isUnit] at h2
    linarith
  rw [(deriv_add_const h1 x).1, (deriv_add_const h1 x).2]
  exact quad_deriv μ hQ x

section GaussianTarget

variable {μ : Vec d} {Q : Mat d}

/-- Section 5.2: the Hessian variation vanishes for a Gaussian target. -/
theorem gaussian_hessVar (hV : UniformCurvature V) (hQ : Q.PosDef) (hπ : target V = law (μ, Q⁻¹))
    (a : Param d) : hessVar V a = 0 := by
  have hp : IsProbabilityMeasure (law a) := RemarksAux.isProb_law a
  have hH (x) := (gaussian_target_deriv hV hQ hπ x).2
  have hM : meanHess V a = Q := by ext i j; simp [meanHess, hH]
  simp [hessVar, hH, hM, frobSq]

/-- For a Gaussian target the two variances are exactly `‖M‖²_F / B` and `‖I - M‖²_F / B`, with
`M = C^{1/2} Q C^{1/2}`. -/
theorem gaussian_samplingVar (hV : UniformCurvature V) (hQ : Q.PosDef)
    (hπ : target V = law (μ, Q⁻¹)) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B) :
    samplingVar .plain V B a = frobSq (CFC.sqrt a.2 * Q * CFC.sqrt a.2) / B ∧
      samplingVar .stl V B a = frobSq (1 - CFC.sqrt a.2 * Q * CFC.sqrt a.2) / B := by
  have hg (x) := (gaussian_target_deriv hV hQ hπ x).1
  rw [SamplingAux.samplingVar_eq hV ha hB, SamplingAux.samplingVar_eq hV ha hB,
    gaussian_hessVar hV hQ hπ, meanVar_gaussian hV hg ha, meanVar_gaussian hV hg ha,
    ← SamplingAux.frobSq_neg (1 - _), neg_sub]
  simp [SamplingAux.coef, div_eq_inv_mul]

/-- Section 5.2: for the standard Gaussian target and `C = c I`, the plain and STL variances are
`c² d / B` and `(1 - c)² d / B`. -/
theorem samplingVar_stdV (m : Vec d) {c : ℝ} (hc : 0 < c) (hB : 0 < B) :
    samplingVar .plain (stdV d) B (m, c • 1) = c ^ 2 * d / B ∧
      samplingVar .stl (stdV d) B (m, c • 1) = (1 - c) ^ 2 * d / B := by
  have h := gaussian_samplingVar (V := stdV d) (μ := 0) (Q := 1) (B := B) (a := (m, c • 1))
    (StochasticAux.uniform_of_normalized stdV_normalized) Matrix.PosDef.one
    (by rw [RemarksAux.target_stdV, inv_one]) (Matrix.PosDef.one.smul hc) hB
  have e : CFC.sqrt (c • (1 : Mat d)) * 1 * CFC.sqrt (c • 1) = c • 1 := by
    rw [Matrix.mul_one, sqrt_mul_sqrt (Matrix.PosDef.one.smul hc)]
  simp only [e] at h
  rw [show (1 : Mat d) - c • 1 = (1 - c) • 1 by rw [sub_smul, one_smul],
    SampledDescentAux.frobSq_smul, SampledDescentAux.frobSq_smul,
    HessianVarianceAux.frobSq_one] at h
  exact h

/-- Section 5.2: away from equilibrium STL need not reduce the variance. -/
theorem samplingVar_plain_lt_stl [NeZero d] (m : Vec d) {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 2)
    (hB : 0 < B) :
    samplingVar .plain (stdV d) B (m, c • 1) < samplingVar .stl (stdV d) B (m, c • 1) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [(samplingVar_stdV m hc hB).1, (samplingVar_stdV m hc hB).2]
  gcongr
  linarith

/-- Section 5.2: the initialization of Algorithm 1 gives `C₀ = Q⁻¹`, every sampled Hessian equals
`Q`, and when `C = Q⁻¹` each STL mean sample equals `-Q (X - μ) + Q (X - m) = -Q (m - μ)`. -/
theorem gaussian_stl_samples (hV : UniformCurvature V) (hQ : Q.PosDef)
    (hπ : target V = law (μ, Q⁻¹)) :
    (∀ m₀, (hess V m₀)⁻¹ = Q⁻¹) ∧
      (0 < B → ∀ (a : Param d) (ξ : Fin B → Vec d), hessHat V a ξ = Q) ∧
      ∀ m z : Vec d, -scoreTerm .stl V (m, Q⁻¹) z =
          -act Q (samplePt (m, Q⁻¹) z - μ) + act Q (samplePt (m, Q⁻¹) z - m) ∧
        -scoreTerm .stl V (m, Q⁻¹) z = -act Q (m - μ) := by
  have h := gaussian_target_deriv hV hQ hπ
  refine ⟨fun m₀ => by rw [(h m₀).2], fun hB a ξ => ?_, fun m z => ?_⟩
  · have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    simp only [hessHat, (h _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ this]
  · have e : act (CFC.sqrt Q⁻¹)⁻¹ z = act Q (samplePt (m, Q⁻¹) z - m) := by
      rw [samplePt, add_sub_cancel_left, ← AffineAux.act_mul, ← sqrt_inv_mul_inv hQ.inv,
        Matrix.nonsing_inv_nonsing_inv _ hQ.det_pos.ne'.isUnit]
    have e' : -scoreTerm .stl V (m, Q⁻¹) z =
        -act Q (samplePt (m, Q⁻¹) z - μ) + act Q (samplePt (m, Q⁻¹) z - m) := by
      simp only [scoreTerm]
      rw [e, (h _).1]; abel
    refine ⟨e', e'.trans ?_⟩
    simp only [AffineAux.act_sub]; abel

/-- Section 5.2: both STL updates preserve `C = Q⁻¹` and contract the mean error by `1 - Δt`, for
every realization of the batch. -/
theorem gaussian_stl_step (hV : UniformCurvature V) (hQ : Q.PosDef) (hπ : target V = law (μ, Q⁻¹))
    {τ : ℝ} (hτ : 0 < τ) (hB : 0 < B) (u : Update) (m : Vec d) (ξ : Fin B → Vec d) :
    (sampledStep u .stl V τ (m, Q⁻¹) ξ).2 = Q⁻¹ ∧
      (sampledStep u .stl V τ (m, Q⁻¹) ξ).1 - μ = (1 - τ) • (m - μ) := by
  obtain ⟨-, h1, h2⟩ := gaussian_stl_samples (B := B) hV hQ hπ
  have hdet := hQ.det_pos.ne'.isUnit
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hs : scoreHat .stl V (m, Q⁻¹) ξ = -act Q (m - μ) := by
    have h3 (z) : scoreTerm .stl V (m, Q⁻¹) z = act Q (m - μ) := neg_injective (h2 m z).2
    simp only [scoreHat, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hB']
  have hm : m + τ • act Q⁻¹ (-act Q (m - μ)) - μ = (1 - τ) • (m - μ) := by
    rw [AffineAux.act_neg, ← AffineAux.act_mul, Matrix.nonsing_inv_mul _ hdet, AffineAux.act_one,
      sub_smul, one_smul, smul_neg]
    abel
  cases u with
  | riemannian =>
    rw [sampledStep, h1 hB, hs]
    refine ⟨?_, hm⟩
    have hR := (sqrt_posDef hQ.inv).det_pos.ne'.isUnit
    have e : CFC.sqrt Q⁻¹ * Q * CFC.sqrt Q⁻¹ = 1 := by
      have := sqrt_inv_mul_inv hQ.inv
      rw [Matrix.nonsing_inv_nonsing_inv _ hdet] at this
      rw [Matrix.mul_assoc, this, Matrix.mul_nonsing_inv _ hR]
    simp only [riemStep, e, sub_self, smul_zero, NormedSpace.exp_zero, Matrix.mul_one,
      sqrt_mul_sqrt hQ.inv]
  | bregman =>
    rw [sampledStep, h1 hB, hs]
    refine ⟨?_, hm⟩
    have h1τ : (0 : ℝ) < 1 + τ := by linarith
    simp only [bregStep]
    rw [Matrix.nonsing_inv_nonsing_inv _ hdet, show Q + τ • Q = (1 + τ) • Q by
      rw [add_smul, one_smul], KappaAux.smul_inv hQ h1τ, smul_smul, mul_inv_cancel₀ h1τ.ne',
      one_smul]

/-- Section 5.2: along Algorithm 1 with STL, `C_n = Q⁻¹` and
`m_{n+1} - μ = (1 - Δt) (m_n - μ)`, so `m_n - μ = (1 - Δt)ⁿ (m₀ - μ)`, independently of the
samples. -/
theorem gaussian_stl_iterates (hV : UniformCurvature V) (hQ : Q.PosDef)
    (hπ : target V = law (μ, Q⁻¹)) {τ : ℝ} (hτ : 0 < τ) (hB : 0 < B) (u : Update) (m₀ : Vec d)
    (ξ : ℕ → Fin B → Vec d) (n : ℕ) :
    let a := sampledIter u .stl V τ (m₀, (hess V m₀)⁻¹) ξ
    (a n).2 = Q⁻¹ ∧ (a (n + 1)).1 - μ = (1 - τ) • ((a n).1 - μ) ∧
      (a n).1 - μ = (1 - τ) ^ n • (m₀ - μ) := by
  intro a
  have h0 : a 0 = (m₀, Q⁻¹) := by
    simp only [a, sampledIter, (gaussian_target_deriv hV hQ hπ m₀).2]
  have hC : ∀ n, (a n).2 = Q⁻¹ ∧ (a n).1 - μ = (1 - τ) ^ n • (m₀ - μ) := fun n => by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h1 := gaussian_stl_step hV hQ hπ hτ hB u (a n).1 (ξ n)
      rw [← ih.1] at h1
      refine ⟨h1.1.trans ih.1, h1.2.trans ?_⟩
      rw [ih.2, smul_smul, pow_succ']
  have h1 := gaussian_stl_step hV hQ hπ hτ hB u (a n).1 (ξ n)
  rw [← (hC n).1] at h1
  exact ⟨(hC n).1, h1.2, (hC n).2⟩

/-- Section 5.2: "There is no variance": the STL variance vanishes along these iterates. -/
theorem gaussian_stl_samplingVar (hV : UniformCurvature V) (hQ : Q.PosDef)
    (hπ : target V = law (μ, Q⁻¹)) (hB : 0 < B) (m : Vec d) :
    samplingVar .stl V B (m, Q⁻¹) = 0 := by
  have hR := (sqrt_posDef hQ.inv).det_pos.ne'.isUnit
  have e : CFC.sqrt Q⁻¹ * Q * CFC.sqrt Q⁻¹ = 1 := by
    have := sqrt_inv_mul_inv hQ.inv
    rw [Matrix.nonsing_inv_nonsing_inv _ hQ.det_pos.ne'.isUnit] at this
    rw [Matrix.mul_assoc, this, Matrix.mul_nonsing_inv _ hR]
  rw [(gaussian_samplingVar hV hQ hπ (a := (m, Q⁻¹)) hQ.inv hB).2, e]
  simp [frobSq]

/-- After Theorem 5.3: for Gaussian targets `κ_aff = 1` and the STL residual in (5.4) vanishes. -/
theorem gaussian_residual [NeZero d] (hV : UniformCurvature V) (hQ : Q.PosDef)
    (hπ : target V = law (μ, Q⁻¹)) : kappaAff V = 1 ∧ residual .stl (kappaAff V) = 0 := by
  have hH (x) := (gaussian_target_deriv hV hQ hπ x).2
  have h1 : kappaRel V Q⁻¹ ≤ 1 := KappaAux.kappaRel_le_of_feasible hV (K := 1) (p := (1, Q))
    ⟨⟨le_rfl, le_rfl⟩, fun θ => by simp [hH]⟩
  have h2 : kappaAff V = 1 :=
    le_antisymm ((kappaAff_le hV hQ.inv).trans h1) (one_le_kappaAff hV)
  rw [h2]; simp [residual]

end GaussianTarget

/-! ## Proposition C.1 as an equality in law -/

/-- Matrices carry their Borel σ-algebra, so that the law of a trajectory is defined. -/
instance matMeasurableSpace : MeasurableSpace (Mat d) := borel (Mat d)

/-- The σ-algebra on matrices is the Borel one by definition. -/
instance matBorelSpace : BorelSpace (Mat d) := ⟨rfl⟩

namespace SamplingExamplesAux

theorem hess_inv_posDef (hV : UniformCurvature V) (x : Vec d) : (hess V x)⁻¹.PosDef := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul h.pos |>.add_posSemidef
    (Matrix.le_iff.1 (h.bounds x).1)
  rw [add_sub_cancel] at this
  exact this.inv

theorem measurable_traj (hV : UniformCurvature V) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (u : Update) (e : Estimator) :
    Measurable fun (x : ℕ → Fin B → Vec d) n => sampledIter u e V τ a₀ x n :=
  measurable_pi_iff.2 fun n => (EquivarianceAux.iter_continuous hV ha hτ u e n).measurable

theorem measurable_pullA (S : Mat d) (b : Vec d) : Measurable (pullA S b) := by
  have h1 : Continuous fun a : Param d => act S⁻¹ (a.1 - b) :=
    EquivarianceAux.continuous_act continuous_const (by fun_prop)
  have h2 : Continuous fun a : Param d => S⁻¹ * a.2 * S⁻¹ᵀ :=
    (continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const
  exact (h1.prodMk h2).measurable

/-- The law of a functional of the noise only depends on the law of one batch. -/
theorem map_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin B → Vec d} (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B)
    (hind : iIndepFun ξ μ) {X : Type*} [MeasurableSpace X] {F : (ℕ → Fin B → Vec d) → X}
    (hF : Measurable F) :
    μ.map (fun ω => F fun k => ξ k ω) = (Measure.infinitePi fun _ : ℕ => batch d B).map F := by
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hind
  simp only [hξ] at h
  rw [← h, Measure.map_map hF (measurable_pi_iff.2 hm)]
  rfl

theorem uniform_pullV (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) : UniformCurvature (pullV V S b) := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have hβ := h.pos.trans_le h.le
  have hG : (Sᵀ * S).PosDef := by
    have := KappaAux.posDef_conj (S := Sᵀ) (by rwa [Matrix.det_transpose]) Matrix.PosDef.one
    rwa [Matrix.mul_one, Matrix.transpose_transpose] at this
  obtain ⟨c, hc, h1⟩ := HessianVariationAux.exists_lower hG
  obtain ⟨C, h2⟩ : ∃ C : ℝ, Sᵀ * S ≤ C • (1 : Mat d) := by
    obtain ⟨U, w, hU, hU', e⟩ := exists_diag (posDef_isSymm hG)
    obtain ⟨C, hC⟩ := Finite.exists_le w
    exact ⟨C, by rw [e]; exact (diag_le_smul_one_iff hU hU').2 hC⟩
  refine ⟨hV.contDiff.comp (contDiff_const.add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d).contDiff), α * c, max (α * c) (β * C),
    mul_pos h.pos hc, le_max_left _ _, fun θ => ?_⟩
  have hc' (t : ℝ) : Sᵀ * (t • (1 : Mat d)) * S = t • (Sᵀ * S) := by simp
  have hs : star S = Sᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h3 := star_left_conjugate_le_conjugate (h.bounds (b + act S θ)).1 S
  have h4 := star_left_conjugate_le_conjugate (h.bounds (b + act S θ)).2 S
  rw [hs, hc'] at h3 h4
  rw [hess_pullV hV.contDiff, inv_one, mul_smul]
  refine ⟨(smul_le_smul_of_nonneg_left h1 h.pos.le).trans h3, h4.trans ?_⟩
  refine (smul_le_smul_of_nonneg_left h2 hβ.le).trans ?_
  rw [smul_smul]
  exact StochasticAux.smul_mono_left zero_le_one (le_max_right _ _)

end SamplingExamplesAux

open SamplingExamplesAux

/-- Proof of Proposition C.1: conditionally on the current iterate `a`, the transformed samples
`X̂ⱼ = S⁻¹ (Xⱼ - b)` are independent with law `N(m̂, Ĉ)`. -/
theorem transformed_samples_law {S : Mat d} (hS : IsUnit S.det) (b : Vec d) {a : Param d}
    (ha : a.2.PosDef) :
    (batch d B).map (fun ξ j => act S⁻¹ (samplePt a (ξ j) - b)) =
      Measure.pi fun _ : Fin B => law (pullA S b a) := by
  have h1 : (stdG d).map (fun z => act S⁻¹ (samplePt a z - b)) = law (pullA S b a) := by
    have h2 := law_pullA (b := b) hS ha
    rw [← AffineAux.coe_phi hS] at h2
    have h3 : law (pullA S b a) = (law a).map (AffineAux.phi hS b).symm := by
      rw [← h2, MeasurableEquiv.map_symm_map]
    rw [h3, SamplingAux.law_eq ha, Measure.map_map (AffineAux.phi hS b).symm.measurable
      (SamplingAux.samplePt_continuous a).measurable]
    rfl
  have hm : Measurable fun z => act S⁻¹ (samplePt a z - b) :=
    (EquivarianceAux.continuous_act continuous_const
      ((SamplingAux.samplePt_continuous a).sub continuous_const)).measurable
  have : IsProbabilityMeasure ((stdG d).map fun z => act S⁻¹ (samplePt a z - b)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [batch, Measure.pi_map_pi fun _ => hm.aemeasurable, h1]

/-- The noise producing `X̂ⱼ = S⁻¹ (Xⱼ - b)` in the transformed coordinates is an orthogonal
rotation of the original noise. -/
theorem transformed_samples_rotation {S : Mat d} (hS : IsUnit S.det) (b : Vec d) {a : Param d}
    (ha : a.2.PosDef) : ∃ O : Mat d, O * Oᵀ = 1 ∧
      ∀ z, samplePt (pullA S b a) (act O z) = act S⁻¹ (samplePt a z - b) := by
  refine ⟨_, EquivarianceAux.orth_mul_transpose hS ha, fun z => ?_⟩
  rw [← EquivarianceAux.samplePt_pull (b := b) hS ha z, add_sub_cancel_left, ← AffineAux.act_mul,
    Matrix.nonsing_inv_mul _ hS, AffineAux.act_one]

section Law

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {ξ : ℕ → Ω → Fin B → Vec d}
  {η : ℕ → Ω' → Fin B → Vec d}

/-- The trajectory is a measurable function of `ω`, so its law below is a probability measure. -/
theorem sampledIter_measurable (hV : UniformCurvature V) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (hm : ∀ n, Measurable (ξ n)) (u : Update) (e : Estimator) :
    Measurable fun ω n => sampledIter u e V τ a₀ (fun k => ξ k ω) n :=
  (measurable_traj hV ha hτ u e).comp (measurable_pi_iff.2 hm)

/-- Proposition C.1, sampled updates. The iterates for the transformed target from the transformed
initial point, driven by any independent Gaussian batches `η`, have the same law, as whole
trajectories `(a₀, a₁, …)`, as the transformed iterates driven by any independent batches `ξ`. -/
theorem sampledIter_law_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ) (hB : 0 < B)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ)
    (hm' : ∀ n, Measurable (η n)) (hη : ∀ n, μ'.map (η n) = batch d B) (hind' : iIndepFun η μ')
    (u : Update) (e : Estimator) :
    μ'.map (fun ω n => sampledIter u e (pullV V S b) τ (pullA S b a₀) (fun k => η k ω) n) =
      (μ.map fun ω n => sampledIter u e V τ a₀ (fun k => ξ k ω) n).map
        fun a n => pullA S b (a n) := by
  obtain ⟨ξ', h1, h2, h3, h4⟩ := sampledIter_pull hV hS b ha hτ hB hm hξ hind u e
  have hV' : UniformCurvature (pullV V S b) := uniform_pullV hV hS b
  have hF := measurable_traj (B := B) hV' ((pullA_posDef (b := b) hS).2 ha) hτ u e
  have hp : Measurable fun (a : ℕ → Param d) n => pullA S b (a n) :=
    measurable_pi_iff.2 fun n => (measurable_pullA S b).comp (measurable_pi_apply n)
  rw [Measure.map_map hp (sampledIter_measurable hV ha hτ hm u e)]
  have h5 : ((fun (a : ℕ → Param d) n => pullA S b (a n)) ∘
      fun ω n => sampledIter u e V τ a₀ (fun k => ξ k ω) n) =
      fun ω n => sampledIter u e (pullV V S b) τ (pullA S b a₀) (fun k => ξ' k ω) n := by
    funext ω n; exact (h4 ω n).symm
  rw [h5, map_noise hm' hη hind' hF, map_noise h1 h2 h3 hF]

/-- Proposition C.1 for Algorithm 1, including the initialization `C₀ = (∇²V(m₀))⁻¹`: Algorithm 1
for `V̂(z) = V(b + S z)` started at `m̂₀ = S⁻¹ (m₀ - b)` has the law of the transformed Algorithm 1
for `V` started at `m₀`. -/
theorem algorithm_law_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    (m₀ : Vec d) {τ : ℝ} (hτ : 0 < τ) (hB : 0 < B)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ)
    (hm' : ∀ n, Measurable (η n)) (hη : ∀ n, μ'.map (η n) = batch d B) (hind' : iIndepFun η μ')
    (u : Update) (e : Estimator) :
    μ'.map (fun ω n => sampledIter u e (pullV V S b) τ
        (act S⁻¹ (m₀ - b), (hess (pullV V S b) (act S⁻¹ (m₀ - b)))⁻¹) (fun k => η k ω) n) =
      (μ.map fun ω n => sampledIter u e V τ (m₀, (hess V m₀)⁻¹) (fun k => ξ k ω) n).map
        fun a n => pullA S b (a n) := by
  have h := sampledIter_law_pull hV hS b (a₀ := (m₀, (hess V m₀)⁻¹)) (hess_inv_posDef hV m₀) hτ hB
    hm hξ hind hm' hη hind' u e
  have e1 : pullA S b (m₀, (hess V m₀)⁻¹) =
      (act S⁻¹ (m₀ - b), (hess (pullV V S b) (act S⁻¹ (m₀ - b)))⁻¹) :=
    Prod.ext rfl (hess_inv_pull hS hV.contDiff m₀)
  rwa [e1] at h

/-- Proposition C.1: the joint laws of `(a₀, …, aₙ)`, for every `n`. -/
theorem algorithm_joint_law_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) (m₀ : Vec d) {τ : ℝ} (hτ : 0 < τ) (hB : 0 < B)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ)
    (hm' : ∀ n, Measurable (η n)) (hη : ∀ n, μ'.map (η n) = batch d B) (hind' : iIndepFun η μ')
    (u : Update) (e : Estimator) (n : ℕ) :
    μ'.map (fun ω (i : Fin (n + 1)) => sampledIter u e (pullV V S b) τ
        (act S⁻¹ (m₀ - b), (hess (pullV V S b) (act S⁻¹ (m₀ - b)))⁻¹) (fun k => η k ω) i) =
      μ.map fun ω (i : Fin (n + 1)) =>
        pullA S b (sampledIter u e V τ (m₀, (hess V m₀)⁻¹) (fun k => ξ k ω) i) := by
  have h := algorithm_law_pull hV hS b m₀ hτ hB hm hξ hind hm' hη hind' u e
  have hr : Measurable fun (a : ℕ → Param d) (i : Fin (n + 1)) => a i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hp : Measurable fun (a : ℕ → Param d) n => pullA S b (a n) :=
    measurable_pi_iff.2 fun n => (measurable_pullA S b).comp (measurable_pi_apply n)
  have h1 := sampledIter_measurable (a₀ := (m₀, (hess V m₀)⁻¹)) hV (hess_inv_posDef hV m₀) hτ hm u e
  have h2 := sampledIter_measurable (uniform_pullV hV hS b)
    (a₀ := (act S⁻¹ (m₀ - b), (hess (pullV V S b) (act S⁻¹ (m₀ - b)))⁻¹))
    (hess_inv_posDef (uniform_pullV hV hS b) (act S⁻¹ (m₀ - b))) hτ hm' u e
  have h3 := congrArg (Measure.map fun (a : ℕ → Param d) (i : Fin (n + 1)) => a i) h
  rw [Measure.map_map hp h1, Measure.map_map hr h2, Measure.map_map hr (hp.comp h1)] at h3
  exact h3

end Law

/-! ## The remaining identities in Section 5 and Appendix C -/

/-- Proof of Proposition C.1: `Ĉ⁻¹ (X̂ - m̂) = Sᵀ C⁻¹ (X - m)` for `X̂ = S⁻¹ (X - b)`. -/
theorem transformed_score {S : Mat d} (hS : IsUnit S.det) (b : Vec d) (a : Param d) (x : Vec d) :
    act (pullA S b a).2⁻¹ (act S⁻¹ (x - b) - (pullA S b a).1) = act Sᵀ (act a.2⁻¹ (x - a.1)) := by
  rw [AffineAux.pullA_inv hS, pullA, ← AffineAux.act_sub, sub_sub_sub_cancel_right,
    ← AffineAux.act_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one,
    AffineAux.act_mul]

/-- Section 5.1: `α_P P⁻¹ ≼ Ĥ ≼ β_P P⁻¹` for every `P ≻ 0` and every sample realization. -/
theorem hessHat_bounds_rel [NeZero d] (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef)
    (hB : 0 < B) (a : Param d) (ξ : Fin B → Vec d) :
    alphaRel V P • P⁻¹ ≤ hessHat V a ξ ∧ hessHat V a ξ ≤ betaRel V P • P⁻¹ :=
  hessHat_bounds (curvature_rel hV hP).1 hB a ξ

/-- Proof of Proposition 5.1, the mean component: `E‖C^{1/2} (ĝ - g)‖²` is at most
`(‖M‖²_F + Ψ) / B` for plain sampling and `(‖I - M‖²_F + Ψ) / B` for STL. -/
theorem mean_component_variance_le (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) :
    ∫ ξ : Fin B → Vec d, ‖act (CFC.sqrt a.2) (scoreHat .plain V a ξ - score V a)‖ ^ 2 ∂batch d B ≤
        (frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + hessVar V a) / B ∧
      ∫ ξ : Fin B → Vec d, ‖act (CFC.sqrt a.2) (scoreHat .stl V a ξ - score V a)‖ ^ 2 ∂batch d B ≤
        (frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + hessVar V a) / B := by
  obtain ⟨K, hK⟩ := SamplingAux.whiten_bound hV ha
  have key (e : Estimator) :
      ∫ ξ : Fin B → Vec d, ‖act (CFC.sqrt a.2) (scoreHat e V a ξ - score V a)‖ ^ 2 ∂batch d B ≤
        (frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - SamplingAux.coef e • 1) +
          hessVar V a) / B := by
    simp only [EuclideanSpace.real_norm_sq_eq, SamplingAux.act_scoreHat hV ha, neg_sq]
    rw [integral_finsetSum _ fun i _ => SamplingAux.integrable_mean hV ha _ i,
      Finset.sum_congr rfl fun i _ => SamplingAux.integral_avg_sq
        (SamplingAux.memLp_term (SamplingAux.whiten_contDiff hV a) hK _ i) hB,
      ← Finset.mul_sum, div_eq_inv_mul, add_comm (frobSq _)]
    exact mul_le_mul_of_nonneg_left (SamplingAux.meanVar_le hV ha _) (by positivity)
  have h1 := key .plain
  have h2 := key .stl
  simp only [SamplingAux.coef, zero_smul, sub_zero, one_smul] at h1 h2
  rw [← SamplingAux.frobSq_neg, neg_sub] at h2
  exact ⟨h1, h2⟩

/-- Proof of Proposition 5.1: `E[Zᵀ C^{1/2} ∇V(X)] = tr M`, by Gaussian integration by parts. -/
theorem integral_inner_score (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    ∫ z : Vec d, inner ℝ z (act (CFC.sqrt a.2) (gradient V (samplePt a z))) ∂stdG d =
      (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2).trace := by
  obtain ⟨K, hK⟩ := SamplingAux.whiten_bound hV ha
  have hU := SamplingAux.whiten_contDiff hV a
  have h1 (i : Fin d) : ∫ z : Vec d, SamplingAux.term (SamplingAux.whiten V a) 0 i z * z i ∂stdG d =
      ∫ z, hess (SamplingAux.whiten V a) z i i ∂stdG d := by
    obtain ⟨K', h⟩ := SamplingAux.fderiv_term_bound hU hK 0 i
    have hs := stein (SamplingAux.term_contDiff hU 0 i) h i
    simpa only [SamplingAux.fderiv_term hU, zero_mul, sub_zero] using hs
  have e (z : Vec d) : inner ℝ z (act (CFC.sqrt a.2) (gradient V (samplePt a z))) =
      ∑ i, SamplingAux.term (SamplingAux.whiten V a) 0 i z * z i := by
    rw [← SamplingAux.gradient_whiten hV ha, PiLp.inner_apply]
    simp [SamplingAux.term]
  have hi (i : Fin d) : Integrable (fun z : Vec d =>
      SamplingAux.term (SamplingAux.whiten V a) 0 i z * z i) (stdG d) :=
    (SamplingAux.memLp_term hU hK 0 i).integrable_mul (SamplingAux.memLp_entry i)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => hi i, Finset.sum_congr rfl fun i _ => h1 i, Matrix.trace]
  simp only [Matrix.diag, SamplingAux.meanHess_whiten hV ha]

namespace SamplingExamplesAux

theorem second_moment_split {α β : ℝ} (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (g' : Vec d) (H' : Mat d) :
    frobSq (1 - CFC.sqrt a.2 * H' * CFC.sqrt a.2) =
        frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) -
          2 * ((1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) *
            (CFC.sqrt a.2 * (H' - meanHess V a) * CFC.sqrt a.2)).trace +
          frobSq (CFC.sqrt a.2 * (H' - meanHess V a) * CFC.sqrt a.2) ∧
      metricSq a (gradOf a g' H').1 (gradOf a g' H').2 =
        inner ℝ g' (act a.2 g') + frobSq (1 - CFC.sqrt a.2 * H' * CFC.sqrt a.2) / 2 := by
  constructor
  · set R := CFC.sqrt a.2
    have hR : Rᵀ = R := (posDef_isSymm (sqrt_posDef ha)).eq
    have hAt : (1 - R * meanHess V a * R)ᵀ = 1 - R * meanHess V a * R := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_mul, hR, (meanHess_isSymm h a).eq, Matrix.mul_assoc]
    have e1 : 1 - R * H' * R =
        (1 - R * meanHess V a * R) + (-1 : ℝ) • (R * (H' - meanHess V a) * R) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, neg_one_smul]; abel
    rw [e1, SampledDescentAux.frobSq_add, SampledDescentAux.frobSq_smul, hAt, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  · have h1 := SampledDescentAux.metricSq_diff ha 0 g' a.2⁻¹ H'
    have h2 : gradOf a 0 a.2⁻¹ = 0 := by
      simp [gradOf, act, Matrix.mul_nonsing_inv _ ha.det_pos.ne'.isUnit]
    have hR := (sqrt_posDef ha).det_pos.ne'.isUnit
    have h3 : CFC.sqrt a.2 * a.2⁻¹ * CFC.sqrt a.2 = 1 := by
      rw [Matrix.mul_assoc, sqrt_inv_mul_inv ha, Matrix.mul_nonsing_inv _ hR]
    rw [h2, sub_zero, sub_zero, Matrix.mul_sub, Matrix.sub_mul, h3, ← SamplingAux.frobSq_neg,
      neg_sub] at h1
    exact h1

end SamplingExamplesAux

/-- Proof of Lemma C.2: `E‖ĝrad ℰ(a)‖²_a = ‖grad ℰ(a)‖²_a + 𝖵(a)`. -/
theorem sampledGrad_second_moment (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) (e : Estimator) :
    ∫ ξ : Fin B → Vec d, metricSq a (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)).1
        (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)).2 ∂batch d B =
      gradNormSq V a + samplingVar e V B a := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have h1 := SampledDescentAux.hess_lin (B := B) h ha hB
    (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) (CFC.sqrt a.2)
  have h2 := SampledDescentAux.score_lin (B := B) h ha hB e (score V a)
  have h3 := samplingVar_integrable (B := B) hV ha e
  have key (ξ : Fin B → Vec d) : metricSq a (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)).1
        (gradOf a (scoreHat e V a ξ) (hessHat V a ξ)).2 =
      gradNormSq V a + 2 * inner ℝ (score V a) (act a.2 (scoreHat e V a ξ - score V a)) -
        ((1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) *
          (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2)).trace +
        metricSq a
          (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).1
          (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).2 :=
        by
    have e6 := SampledDescentAux.quad_add (posDef_isSymm ha) (score V a)
      (scoreHat e V a ξ - score V a)
    rw [add_sub_cancel] at e6
    rw [(second_moment_split h ha _ _).2, (second_moment_split h ha 0 _).1,
      SampledDescentAux.metricSq_diff ha, e6, gradNormSq]
    ring
  simp only [key]
  have i1 : Integrable (fun ξ : Fin B → Vec d => gradNormSq V a +
      2 * inner ℝ (score V a) (act a.2 (scoreHat e V a ξ - score V a))) (batch d B) :=
    (integrable_const (gradNormSq V a)).add (h2.1.const_mul 2)
  have i2 := i1.sub h1.1
  simp only [Pi.sub_def] at i2
  rw [integral_add i2 h3, integral_sub i1 h1.1, integral_add (integrable_const _)
    (h2.1.const_mul 2), integral_const_mul, h2.2, h1.2, integral_const, probReal_univ, one_smul,
    mul_zero, add_zero, sub_zero, samplingVar]

/-- Proof of Lemma C.2: `E‖I - M̂‖²_F = ‖I - M‖²_F + Ψ(a) / B`. -/
theorem sampledHess_second_moment (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) :
    ∫ ξ : Fin B → Vec d, frobSq (1 - CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2) ∂batch d B =
      frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + hessVar V a / B := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have h1 := SampledDescentAux.hess_lin (B := B) h ha hB
    (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) (CFC.sqrt a.2)
  have h2 := SampledDescentAux.frob_int (B := B) h ha hB
  have key := fun ξ : Fin B → Vec d => (second_moment_split h ha 0 (hessHat V a ξ)).1
  simp only [key]
  have i1 := (integrable_const (μ := batch d B)
    (frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2))).sub (h1.1.const_mul 2)
  simp only [Pi.sub_def] at i1
  rw [integral_add i1 h2.1, integral_sub (integrable_const _) (h1.1.const_mul 2),
    integral_const_mul, h1.2, h2.2, integral_const, probReal_univ, one_smul, mul_zero, sub_zero]

/-! ## The conditional estimates in the proof of Theorem 5.3 -/

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → Fin B → Vec d}

/-- The σ-algebra `ℱₙ` generated by the Gaussian samples drawn before iteration `n`; the
initialization is deterministic. -/
abbrev past (ξ : ℕ → Ω → Fin B → Vec d) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (k : Fin n) => ξ k ω) inferInstance

namespace SamplingExamplesAux

/-- A finite noise sequence, continued by zeros. -/
def pad {n : ℕ} (x : Fin n → Fin B → Vec d) (k : ℕ) : Fin B → Vec d :=
  if h : k < n then x ⟨k, h⟩ else 0

theorem continuous_pad (n : ℕ) :
    Continuous (pad : (Fin n → Fin B → Vec d) → ℕ → Fin B → Vec d) :=
  continuous_pi fun k => by
    by_cases h : k < n
    · simpa only [pad, h, dif_pos] using continuous_apply (⟨k, h⟩ : Fin n)
    · simpa only [pad, h, dif_neg, not_false_eq_true] using continuous_const

theorem iter_pad (u : Update) (e : Estimator) (τ : ℝ) (a₀ : Param d) (x : ℕ → Fin B → Vec d)
    (n : ℕ) :
    sampledIter u e V τ a₀ (pad fun k : Fin n => x k) n = sampledIter u e V τ a₀ x n :=
  EquivarianceAux.sampledIter_congr u e τ a₀ fun k hk => by simp [pad, hk]

/-- Integrating out the fresh batch, conditionally on the past. -/
theorem condExp_step_le (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B)
    (hind : iIndepFun ξ μ) (hV : UniformCurvature V) (opt : Param d) {a₀ : Param d}
    (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ) (u : Update) (e : Estimator) (n : ℕ) {G : Param d → ℝ}
    (hG : ∀ x : ℕ → Fin B → Vec d,
      ∫ y, gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ x n) y) ∂batch d B ≤
        G (sampledIter u e V τ a₀ x n))
    (hi : Integrable (fun ω => gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) (n + 1))) μ) :
    μ[fun ω => gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) (n + 1)) | past ξ n] ≤ᵐ[μ]
      fun ω => G (sampledIter u e V τ a₀ (fun k => ξ k ω) n) := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  have hp := EquivarianceAux.iter_posDef (B := B) hV ha hτ u e
  set P : Ω → Fin n → Fin B → Vec d := fun ω k => ξ k ω with hP
  have hPm : Measurable P := measurable_pi_iff.2 fun k => hm k
  have hPi : IndepFun P (ξ n) μ := by
    have h1 := hind.indepFun_finset (Finset.range n) {n} (by simp) hm
    have h2 : Measurable fun (y : Finset.range n → Fin B → Vec d) (k : Fin n) =>
        y ⟨k, Finset.mem_range.2 k.2⟩ := measurable_pi_iff.2 fun k => measurable_pi_apply _
    have h3 : Measurable fun y : ({n} : Finset ℕ) → Fin B → Vec d =>
        y ⟨n, Finset.mem_singleton_self n⟩ := measurable_pi_apply _
    exact h1.comp h2 h3
  have hF : StronglyMeasurable fun p : (Fin n → Fin B → Vec d) × (Fin B → Vec d) =>
      gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ (pad p.1) n) p.2) := by
    refine StochasticAux.gap_measurable hV opt (EquivarianceAux.continuous_step hV.contDiff
      (EquivarianceAux.hessHat_nonneg h) hτ u e
        ((EquivarianceAux.iter_continuous hV ha hτ u e n).comp
          ((continuous_pad n).comp continuous_fst)) (fun p => hp _ n) continuous_snd) fun p => ?_
    have := hp (Function.update (pad p.1) n p.2) (n + 1)
    rwa [sampledIter, EquivarianceAux.sampledIter_congr u e τ a₀ (y := pad p.1)
      fun k hk => Function.update_of_ne hk.ne _ _, Function.update_self] at this
  have hc : (fun ω => gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) (n + 1))) = fun ω =>
      gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ (pad (P ω)) n) (ξ n ω)) := by
    funext ω
    rw [sampledIter, hP, iter_pad u e τ a₀ (fun k => ξ k ω) n]
  have hd : condDistrib (ξ n) P μ =ᵐ[μ.map P] Kernel.const _ (batch d B) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd P (hm n).aemeasurable ?_
    rw [hPi.map_prod_eq_prod_map_map hPm.aemeasurable (hm n).aemeasurable, hξ n,
      Measure.compProd_const]
  rw [hc] at hi ⊢
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hPm (hm n).aemeasurable hF hi,
    ae_of_ae_map hPm.aemeasurable hd] with ω h1 h2
  refine h1.trans_le ?_
  rw [h2, Kernel.const_apply, ← iter_pad u e τ a₀ (fun k => ξ k ω) n]
  exact hG _

end SamplingExamplesAux

omit [MeasurableSpace Ω] in
/-- `aₙ` is `ℱₙ`-measurable. -/
theorem sampledIter_adapted (hV : UniformCurvature V) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (u : Update) (e : Estimator) (n : ℕ) :
    Measurable[past ξ n] fun ω => sampledIter u e V τ a₀ (fun k => ξ k ω) n := by
  have h1 := ((EquivarianceAux.iter_continuous (B := B) hV ha hτ u e n).comp
    (continuous_pad n)).measurable
  have h2 := h1.comp (comap_measurable fun ω (k : Fin n) => ξ k ω)
  have h3 : (fun ω => sampledIter u e V τ a₀ (fun k => ξ k ω) n) =
      ((fun x => sampledIter u e V τ a₀ x n) ∘ pad) ∘ fun ω (k : Fin n) => ξ k ω :=
    funext fun ω => (iter_pad u e τ a₀ (fun k => ξ k ω) n).symm
  rw [h3]
  exact h2

/-- (5.5), (5.6) and the covariance bounds, in `P_aff`-normalized coordinates, where
`κ_aff = β / α`. -/
theorem conditional_descent [NeZero d] {α β : ℝ} (h : Normalized V α β) (hκ : kappaAff V = β / α)
    {opt : Param d} (ho : IsOptimal V opt) (hB : 4 * kappaAff V ≤ B)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ)
    (u : Update) (e : Estimator) (m₀ : Vec d) (n : ℕ) :
    let τ := (8 * kappaAff V)⁻¹
    let a := fun n ω => sampledIter u e V τ (m₀, (hess V m₀)⁻¹) (fun k => ξ k ω) n
    (∀ ω, (2 * β)⁻¹ • (1 : Mat d) ≤ (a n ω).2 ∧ (a n ω).2 ≤ α⁻¹ • (1 : Mat d)) ∧
      (∀ ω, (kappaAff V)⁻¹ * gap V opt (a n ω) ≤ gradNormSq V (a n ω)) ∧
      μ[fun ω => gap V opt (a (n + 1) ω) | past ξ n] ≤ᵐ[μ] fun ω =>
        gap V opt (a n ω) - 3 * τ / 4 * gradNormSq V (a n ω) +
          kappaAff V * τ ^ 2 * (samplingVar e V B (a n ω) + hessVar V (a n ω) / (4 * B)) := by
  intro τ a
  have hV := StochasticAux.uniform_of_normalized h
  have hκ1 := one_le_kappaAff hV
  have hBr : (0 : ℝ) < B := by linarith
  have hB0 : 0 < B := by exact_mod_cast hBr
  have hβ : 0 < β := h.pos.trans_le h.le
  have hτ : 0 < τ := by positivity
  have hτ' : τ ≤ (β / α)⁻¹ := by
    rw [← hκ]; exact inv_anti₀ (by linarith) (by linarith)
  have hκτ : kappaAff V * τ = 1 / 8 := by simp only [τ]; field_simp
  have h1 : pullV V 1 0 = V := by funext x; simp [pullV, AffineAux.act_one]
  have h2 (b : Param d) : pullA 1 0 b = b := by simp [pullA, AffineAux.act_one]
  have hband (x : ℕ → Fin B → Vec d) (n : ℕ) :
      StochasticAux.Band α β (sampledIter u e V τ (m₀, (hess V m₀)⁻¹) x n) := by
    have h3 := StochasticAux.band_init (S := 1) hV (by simp) (by rwa [h1]) m₀ (α := α) (β := β)
    have h4 := StochasticAux.iter_band (S := 1) (B := B) hV (by simp) (by rwa [h1]) hB0 hτ hτ'
      h3 u e x n
    rwa [h2] at h4
  refine ⟨fun ω => (hband _ n).2, fun ω => ?_, ?_⟩
  · obtain ⟨h0, h3, h4⟩ := hband (fun k => ξ k ω) n
    have hdom := gradient_domination h ho (l := (2 * β)⁻¹) (by positivity) le_rfl h3 h4
    rwa [inv_inv, show (2 * β)⁻¹ * (α + α) = (β / α)⁻¹ by have := h.pos; field_simp; ring,
      ← hκ] at hdom
  · refine condExp_step_le hm hξ hind hV opt (hess_inv_posDef hV m₀) hτ u e n
      (G := fun a => gap V opt a - 3 * τ / 4 * gradNormSq V a +
        kappaAff V * τ ^ 2 * (samplingVar e V B a + hessVar V a / (4 * B))) (fun x => ?_)
      (stochastic_convergence hV ho hB hm hξ hind u e m₀ (n + 1)).1
    obtain ⟨h0, -, h4⟩ := hband x n
    generalize sampledIter u e V τ (m₀, (hess V m₀)⁻¹) x n = b at h0 h4
    have hΨ : 0 ≤ kappaAff V * τ ^ 2 * (hessVar V b / (4 * B)) := by
      have := StochasticAux.hessVar_nonneg V b; positivity
    have hg1 := mul_nonneg hτ.le (StochasticAux.inner_act_nonneg h0 (score V b))
    have hg2 := mul_nonneg hτ.le
      (frobSq_nonneg (1 - CFC.sqrt b.2 * meanHess V b * CFC.sqrt b.2))
    cases u with
    | riemannian =>
      refine (sampled_riem_descent h opt h0 h4 hτ hτ' hB0 e).2.trans ?_
      rw [← hκ, hκτ, gradNormSq]
      linarith
    | bregman =>
      refine (sampled_breg_descent h opt h0 h4 hτ hτ' hB0 e).2.trans ?_
      rw [← hκ, hκτ, gradNormSq]
      linarith

/-- The one-step contraction in the proof of Theorem 5.3:
`E[Δ(aₙ₊₁) | ℱₙ] ≤ (1 - 1 / (16 κ²)) Δ(aₙ) + 7 d / (128 κ B) (1 + v_aff | v_aff)`. -/
theorem conditional_contraction [NeZero d] (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) (hB : 4 * kappaAff V ≤ B)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ)
    (u : Update) (e : Estimator) (m₀ : Vec d) (n : ℕ) :
    let a := fun n ω => sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹) (fun k => ξ k ω) n
    μ[fun ω => gap V opt (a (n + 1) ω) | past ξ n] ≤ᵐ[μ] fun ω =>
      (1 - 1 / (16 * kappaAff V ^ 2)) * gap V opt (a n ω) +
        7 * d / (128 * kappaAff V * B) *
          (match e with | .plain => 1 + vAff V | .stl => vAff V) := by
  intro a
  have hκ1 := one_le_kappaAff hV
  have hBr : (0 : ℝ) < B := by linarith
  have hB0 : 0 < B := by exact_mod_cast hBr
  obtain ⟨Q, hQ, hκ'⟩ := exists_kappaAff hV
  have hS : IsUnit (CFC.sqrt Q).det := (sqrt_posDef hQ).det_pos.ne'.isUnit
  have h := normalized_pull hV hQ 0
  have hτ : 0 < (8 * kappaAff V)⁻¹ := by positivity
  have hτ' : (8 * kappaAff V)⁻¹ ≤ (betaRel V Q / alphaRel V Q)⁻¹ := by
    rw [← kappaRel, hκ']; exact inv_anti₀ (by linarith) (by linarith)
  have hband := StochasticAux.iter_band (B := B) hV hS h hB0 hτ hτ'
    (StochasticAux.band_init hV hS h m₀) u e
  have key := condExp_step_le hm hξ hind hV opt (hess_inv_posDef hV m₀) hτ u e n
    (G := fun a => (1 - 1 / (16 * kappaAff V ^ 2)) * gap V opt a + 7 * d / (128 * kappaAff V * B) *
      StochasticAux.varFactor e (vAff V)) (fun x =>
        (StochasticAux.one_step (B := B) hV hS h hκ' ho hB (hband x n) u e).2.trans_eq (by ring))
    (stochastic_convergence hV ho hB hm hξ hind u e m₀ (n + 1)).1
  cases e <;> exact key

end Conditional
end FisherRaoGVI
