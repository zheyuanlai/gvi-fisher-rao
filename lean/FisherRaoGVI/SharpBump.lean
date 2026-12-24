module

public import FisherRaoGVI.LocalSpectral
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

/-! # Theorem 6.5: the one-dimensional curvature bump, used in `SharpRates` for small dimensions -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

namespace SharpBumpAux

open MeasureTheory ProbabilityTheory

/-- A double primitive whose first derivative has Gaussian mean zero. -/
theorem exists_double_primitive {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ v v' : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, HasDerivAt v (v' x) x) ∧ (∀ x, HasDerivAt v' (w x) x) ∧
      ∫ x, v' x ∂gaussianReal 0 1 = 0 := by
  have prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, f s) (f x) x :=
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have smooth {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ x, HasDerivAt F (f x) x) : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt,
      by rwa [show deriv F = f from funext fun x => (hF x).deriv]⟩
  set u : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, w s
  have hu (x) : HasDerivAt (fun y => u y - ∫ z, u z ∂gaussianReal 0 1) (w x) x :=
    (prim hw.continuous x).sub_const _
  have hu' := smooth hw hu
  refine ⟨_, _, smooth hu' (prim hu'.continuous), prim hu'.continuous, hu, ?_⟩
  by_cases h : Integrable u (gaussianReal 0 1)
  · rw [integral_sub h (integrable_const _)]; simp
  · simp only [integral_undef h, sub_zero]

theorem inner_vec {d : ℕ} (x y : Vec d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem act_apply {d : ℕ} (M : Mat d) (v : Vec d) (i) : act M v i = ∑ j, M i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]

/-- The separable potential `∑ v(θᵢ)`. -/
noncomputable def sep (d : ℕ) (v : ℝ → ℝ) (θ : Vec d) : ℝ := ∑ i, v (θ i)

variable {d : ℕ} {v v' w : ℝ → ℝ}

theorem sep_contDiff (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (sep d v) :=
  ContDiff.sum fun i _ => hv.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem sep_hasFDerivAt (hv : ∀ x, HasDerivAt v (v' x) x) (θ : Vec d) :
    HasFDerivAt (sep d v) (∑ i, v' (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)) θ :=
  HasFDerivAt.fun_sum fun i _ =>
    (hv (θ i)).comp_hasFDerivAt θ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem sep_gradient (hv : ∀ x, HasDerivAt v (v' x) x) (θ : Vec d) (i : Fin d) :
    gradient (sep d v) θ i = v' (θ i) := by
  have h : gradient (sep d v) θ i = fderiv ℝ (sep d v) θ (EuclideanSpace.single i 1) := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), EuclideanSpace.inner_single_right]
    simp [gradient]
  rw [h, (sep_hasFDerivAt hv θ).fderiv]
  simp

theorem sep_hess (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x) (θ : Vec d) :
    hess (sep d v) θ = Matrix.diagonal fun i => w (θ i) := by
  have h1 : fderiv ℝ (sep d v) =
      fun θ => ∑ i, v' (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ) :=
    funext fun θ => (sep_hasFDerivAt hv θ).fderiv
  have h2 : HasFDerivAt (fun θ : Vec d => ∑ i, v' (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ))
      (∑ i, (w (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)) θ :=
    HasFDerivAt.fun_sum fun i _ => ((hv' (θ i)).comp_hasFDerivAt θ
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const _
  ext i j
  rw [hess, Matrix.of_apply, h1, h2.fderiv, Matrix.diagonal_apply]
  simp

theorem smul_one_le_diagonal {u : Fin d → ℝ} {c : ℝ} :
    c • (1 : Mat d) ≤ Matrix.diagonal u ↔ ∀ i, c ≤ u i := by
  simpa using smul_one_le_diag_iff (U := (1 : Mat d)) (w := u) (c := c) (by simp) (by simp)

theorem diagonal_le_smul_one {u : Fin d → ℝ} {c : ℝ} :
    Matrix.diagonal u ≤ c • (1 : Mat d) ↔ ∀ i, u i ≤ c := by
  simpa using diag_le_smul_one_iff (U := (1 : Mat d)) (w := u) (c := c) (by simp) (by simp)

theorem integral_coord (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (i : Fin d) :
    ∫ θ : Vec d, f (θ i) ∂stdG d = ∫ x, f x ∂gaussianReal 0 1 := by
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG d) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  have he := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have := integral_map he.measurable.aemeasurable (by rwa [he.map_eq])
  rw [he.map_eq] at this
  rw [← hlp.integral_comp' fun θ : Vec d => f (θ i), this]
  rfl

theorem law_zero_one : law ((0, 1) : Param d) = stdG d := multivariateGaussian_zero_one

theorem sep_score (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x)
    (h0 : ∫ x, v' x ∂gaussianReal 0 1 = 0) : score (sep d v) (0, 1) = 0 := by
  rw [score, law_zero_one, neg_eq_zero]
  by_cases h : Integrable (gradient (sep d v)) (stdG d)
  · ext i
    have := (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).integral_comp_comm h
    refine this.symm.trans ?_
    simp only [PiLp.proj_apply, sep_gradient hv]
    rw [integral_coord v' (continuous_iff_continuousAt.2 fun x =>
      (hv' x).continuousAt).aestronglyMeasurable, h0]
    rfl
  · exact integral_undef h

theorem sep_meanHess (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x)
    (hw : Continuous w) (h1 : ∫ x, w x ∂gaussianReal 0 1 = 1) : meanHess (sep d v) (0, 1) = 1 := by
  ext i j
  simp only [meanHess, Matrix.of_apply, law_zero_one, sep_hess hv hv', Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs
  · rw [integral_coord w hw.aestronglyMeasurable, h1]
  · simp

/-- Vanishing score and unit mean Hessian identify `(0, I)` as the minimizer. -/
theorem isOptimal_zero_one {d : ℕ} {V : Vec d → ℝ} {α β : ℝ} (h : Normalized V α β) (hα : α ≤ 1)
    (hs : score V (0, 1) = 0) (hH : meanHess V (0, 1) = 1) : IsOptimal V (0, 1) := by
  obtain ⟨opt, ho⟩ := exists_optimal h
  have hα' : 1 ≤ α⁻¹ := (one_le_inv₀ h.pos).2 hα
  have hg : gradNormSq V (0, 1) = 0 := by
    simp [gradNormSq, hs, hH, CFC.sqrt_one, frobSq]
  have := gradient_domination h ho (a := (0, 1)) one_pos le_rfl (one_smul ℝ _).le (by
    have := Matrix.PosSemidef.one (n := Fin d) (R := ℝ) |>.smul (sub_nonneg.2 hα')
    rwa [sub_smul, one_smul] at this)
  rw [hg, one_mul, inv_inv] at this
  have hgap : gap V opt (0, 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right this (by linarith [h.pos])
  refine ⟨Matrix.PosDef.one, fun b hb => le_trans ?_ (ho.le b hb)⟩
  simpa [gap] using hgap

theorem le_of_smul {d : ℕ} [NeZero d] {Q : Mat d} (hQ : Q.PosDef) {a b : ℝ} (h : a • Q ≤ b • Q) :
    a ≤ b := by
  have h1 := (Matrix.le_iff.1 h).trace_nonneg
  rw [← sub_smul, Matrix.trace_smul, smul_eq_mul] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hQ.trace_pos)

/-- Any admissible pair of constants bounds the condition number. -/
theorem kappaRel_le {d : ℕ} [NeZero d] {U : Vec d → ℝ} (hU : UniformCurvature U) {P : Mat d}
    (hP : P.PosDef) {a b : ℝ} (ha : 0 < a) (h : CurvatureBounds U P a b) :
    kappaRel U P ≤ b / a := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hU hP
  have ha' : a ≤ alphaRel U P := le_csSup
    ⟨_, fun c hc => le_of_smul hP.inv ((hc 0).trans (h1 0).2)⟩ fun θ => (h θ).1
  have hb' : betaRel U P ≤ b := csInf_le
    ⟨_, fun c hc => le_of_smul hP.inv ((h1 0).1.trans (hc 0))⟩ fun θ => (h θ).2
  exact div_le_div₀ (h2.le.trans (h3.trans hb')) hb' ha ha'

/-- A fixed smooth bump: one on `[-1/2, 1/2]`, zero outside `[-1, 1]`. -/
noncomputable def φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `φ (b (t - b))`. -/
noncomputable def bump (b t : ℝ) : ℝ := φ (b * (t - b))

theorem bump_nonneg (b t : ℝ) : 0 ≤ bump b t := φ.nonneg
theorem bump_le_one (b t : ℝ) : bump b t ≤ 1 := φ.le_one

theorem bump_contDiff (b : ℝ) : ContDiff ℝ ∞ (bump b) :=
  φ.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem bump_eq_zero {b t : ℝ} (h : 1 ≤ |b * (t - b)|) : bump b t = 0 :=
  φ.zero_of_le_dist (by simpa [φ, Real.dist_eq] using h)

theorem bump_eq_one {b t : ℝ} (h : |b * (t - b)| ≤ 1 / 2) : bump b t = 1 :=
  φ.one_of_mem_closedBall (by simpa [φ, Real.dist_eq] using h)

theorem bump_integrable (b : ℝ) : Integrable (bump b) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (bump_contDiff b).continuous.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (bump_nonneg b x)]; exact bump_le_one b x)

/-- The Gaussian mean of the bump. -/
noncomputable def mass (b : ℝ) : ℝ := ∫ t, bump b t ∂gaussianReal 0 1

theorem mass_le_one (b : ℝ) : mass b ≤ 1 := by
  simpa [mass] using integral_mono (bump_integrable b) (integrable_const (1 : ℝ)) (bump_le_one b)

/-- The numerical constant `e⁻¹ (2π)^{-1/2}`. -/
noncomputable def c₀ : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-1)

theorem c₀_pos : 0 < c₀ := by unfold c₀; positivity

theorem mass_lower {b : ℝ} (hb : 1 ≤ b) : c₀ * Real.exp (-(b ^ 2 / 2)) / b ≤ mass b := by
  have hb0 : 0 < b := by linarith
  have hms : MeasurableSet (Set.Icc (b - 1 / (2 * b)) (b + 1 / (2 * b))) := measurableSet_Icc
  have hx {x : ℝ} (hx : x ∈ Set.Icc (b - 1 / (2 * b)) (b + 1 / (2 * b))) :
      |b * (x - b)| ≤ 1 / 2 := by
    have e : b * (1 / (2 * b)) = 1 / 2 := by field_simp
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  have h1 : (gaussianReal 0 1).real (Set.Icc (b - 1 / (2 * b)) (b + 1 / (2 * b))) ≤ mass b := by
    rw [← integral_indicator_one hms]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hms) (bump_integrable b) fun x => ?_
    by_cases h : x ∈ Set.Icc (b - 1 / (2 * b)) (b + 1 / (2 * b))
    · rw [Set.indicator_of_mem h, bump_eq_one (hx h)]; rfl
    · rw [Set.indicator_of_notMem h]; exact bump_nonneg b x
  refine le_trans ?_ h1
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg hms fun x _ => gaussianPDFReal_nonneg _ _ _)]
  have h2 := setIntegral_ge_of_const_le (μ := volume) (f := gaussianPDFReal 0 1)
    (c := c₀ * Real.exp (-(b ^ 2 / 2))) hms (by simp) (fun x h => ?_)
    (integrable_gaussianPDFReal 0 1).integrableOn
  · refine le_trans (le_of_eq ?_) h2
    have h3 : 0 < 1 / (2 * b) := by positivity
    have h4 : b + 1 / (2 * b) - (b - 1 / (2 * b)) = b⁻¹ := by field_simp; ring
    rw [Real.volume_real_Icc_of_le (by linarith), h4, smul_eq_mul, div_eq_inv_mul]
  · rw [gaussianPDFReal, c₀, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    have h3 := abs_le.1 (hx h)
    have h4 : (b * (x - b)) ^ 2 ≤ 1 / 4 := by nlinarith
    have h5 : (x - b) ^ 2 ≤ (b * (x - b)) ^ 2 := by
      rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb)
    nlinarith

theorem mass_pos {b : ℝ} (hb : 1 ≤ b) : 0 < mass b :=
  lt_of_lt_of_le (by have := c₀_pos; positivity) (mass_lower hb)

/-- The curvature profile. -/
noncomputable def cur (b t : ℝ) : ℝ := (b ^ 2)⁻¹ + (1 - (b ^ 2)⁻¹) * (bump b t / mass b)

theorem cur_contDiff (b : ℝ) : ContDiff ℝ ∞ (cur b) :=
  contDiff_const.add (contDiff_const.mul ((bump_contDiff b).div_const _))

theorem inv_sq_le {b : ℝ} (hb : 2 ≤ b) : (b ^ 2)⁻¹ ≤ 1 / 4 := by
  rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem cur_bounds {b : ℝ} (hb : 2 ≤ b) (t : ℝ) :
    (b ^ 2)⁻¹ ≤ cur b t ∧ cur b t ≤ (b ^ 2)⁻¹ + (1 - (b ^ 2)⁻¹) * (1 / mass b) := by
  have h1 := mass_pos (by linarith : 1 ≤ b)
  have h2 : 0 ≤ 1 - (b ^ 2)⁻¹ := by linarith [inv_sq_le hb]
  have h3 : 0 ≤ bump b t / mass b := div_nonneg (bump_nonneg _ _) h1.le
  have h4 : bump b t / mass b ≤ 1 / mass b := by gcongr; exact bump_le_one _ _
  exact ⟨le_add_of_nonneg_right (mul_nonneg h2 h3), by unfold cur; gcongr⟩

theorem cur_mean {b : ℝ} (hb : 1 ≤ b) : ∫ t, cur b t ∂gaussianReal 0 1 = 1 := by
  unfold cur
  rw [integral_add (integrable_const _) (((bump_integrable b).div_const _).const_mul _),
    integral_const_mul, integral_div, ← mass, div_self (mass_pos hb).ne']
  simp

/-- The tangent vector `(x, 1)` in dimension one. -/
noncomputable def tv (x : ℝ) : Tan 1 := Tan.mk (EuclideanSpace.single 0 x) 1

theorem tv_norm (x : ℝ) : ‖tv x‖ ^ 2 = x ^ 2 + 1 / 2 := by
  rw [Tan.norm_sq, tv, Tan.vec_mk, Tan.mat_mk Matrix.transpose_one]
  simp [frobSq]

theorem tv_quadratic {v v' w : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (w x) x) (hV : UniformCurvature (sep 1 v))
    (ho : IsOptimal (sep 1 v) (0, 1)) (x : ℝ) :
    inner ℝ (Lstar (sep 1 v) (tv x)) (tv x) =
      (∫ z : Vec 1, (2 * x + z 0) ^ 2 * w (z 0) ∂stdG 1) / 4 + 1 / 4 := by
  rw [Lstar_quadratic hV ho, tv, Tan.vec_mk, Tan.mat_mk Matrix.transpose_one]
  congr 2
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp [inner_vec, act_apply, sep_hess hv hv']
    ring
  · simp [frobSq]

theorem integral_sq (b : ℝ) : Integrable (fun z : Vec 1 => (z 0 - b) ^ 2) (stdG 1) ∧
    ∫ z : Vec 1, (z 0 - b) ^ 2 ∂stdG 1 = 1 + b ^ 2 := by
  have h1 := integrable_entry_mul (d := 1) 0 0
  have h2 := (integrable_entry (d := 1) 0).const_mul (2 * b)
  have e : (fun z : Vec 1 => (z 0 - b) ^ 2) = fun z => z 0 * z 0 - 2 * b * z 0 + b ^ 2 := by
    ext z; ring
  have h3 : Integrable (fun z : Vec 1 => z 0 * z 0 - 2 * b * z 0) (stdG 1) := h1.sub h2
  rw [e]
  refine ⟨h3.add (integrable_const _), ?_⟩
  rw [integral_add h3 (integrable_const _), integral_sub h1 h2, integral_const_mul,
    integral_entry, integral_entry_mul]
  simp

/-- `E (T - b)² v''(T) ≤ 3`. -/
theorem moment_upper {b : ℝ} (hb : 2 ≤ b) :
    ∫ z : Vec 1, (2 * (-b / 2) + z 0) ^ 2 * cur b (z 0) ∂stdG 1 ≤ 3 := by
  have hm := mass_pos (by linarith : 1 ≤ b)
  have hi := inv_sq_le hb
  have hb2 : 0 < b ^ 2 := by positivity
  obtain ⟨i1, e1⟩ := integral_sq b
  have hc := (bump_contDiff b).continuous.aestronglyMeasurable (μ := gaussianReal 0 1)
  have i2 : Integrable (fun z : Vec 1 => bump b (z 0) / mass b) (stdG 1) := by
    refine Integrable.div_const ((integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun x => by
      rw [Real.norm_of_nonneg (bump_nonneg b _)]; exact bump_le_one b _)) _
    have := (bump_contDiff b).continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have e2 : ∫ z : Vec 1, bump b (z 0) / mass b ∂stdG 1 = 1 := by
    rw [integral_div, integral_coord _ hc, ← mass, div_self hm.ne']
  have key (t : ℝ) : (2 * (-b / 2) + t) ^ 2 * cur b t ≤
      (b ^ 2)⁻¹ * (t - b) ^ 2 + (b ^ 2)⁻¹ * (bump b t / mass b) := by
    have h0 : 0 ≤ bump b t / mass b := div_nonneg (bump_nonneg _ _) hm.le
    have h1 : (t - b) ^ 2 * (bump b t / mass b) ≤ (b ^ 2)⁻¹ * (bump b t / mass b) := by
      by_cases h : 1 ≤ |b * (t - b)|
      · simp [bump_eq_zero h]
      · refine mul_le_mul_of_nonneg_right ?_ h0
        have h2 : (b * (t - b)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (not_le.1 h).le
        rw [← one_div, le_div_iff₀ hb2]
        linarith [mul_pow b (t - b) 2]
    have h3 : 0 ≤ (b ^ 2)⁻¹ * ((t - b) ^ 2 * (bump b t / mass b)) := by positivity
    have h4 : (2 * (-b / 2) + t) ^ 2 * cur b t = (b ^ 2)⁻¹ * (t - b) ^ 2 +
        (1 - (b ^ 2)⁻¹) * ((t - b) ^ 2 * (bump b t / mass b)) := by unfold cur; ring
    rw [h4]
    linarith
  refine (integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (sq_nonneg _)
    (le_trans (by positivity) (cur_bounds hb _).1)) ((i1.const_mul _).add (i2.const_mul _))
    (.of_forall fun z => key (z 0))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, e2,
    mul_add, inv_mul_cancel₀ hb2.ne']
  linarith

/-- `E T² v''(T) ≥ 3 b² / 16`. -/
theorem moment_lower {b : ℝ} (hb : 2 ≤ b) :
    3 * b ^ 2 / 16 ≤ ∫ z : Vec 1, (2 * 0 + z 0) ^ 2 * cur b (z 0) ∂stdG 1 := by
  have hm := mass_pos (by linarith : 1 ≤ b)
  have hi := inv_sq_le hb
  have hb0 : 0 < b := by linarith
  obtain ⟨i1, -⟩ := integral_sq 0
  have hc := (bump_contDiff b).continuous.aestronglyMeasurable (μ := gaussianReal 0 1)
  have e2 : ∫ z : Vec 1, 3 * b ^ 2 / 16 * (bump b (z 0) / mass b) ∂stdG 1 = 3 * b ^ 2 / 16 := by
    rw [integral_const_mul, integral_div, integral_coord _ hc, ← mass, div_self hm.ne', mul_one]
  have key (t : ℝ) : 3 * b ^ 2 / 16 * (bump b t / mass b) ≤ (2 * 0 + t) ^ 2 * cur b t := by
    have h0 : 0 ≤ bump b t / mass b := div_nonneg (bump_nonneg _ _) hm.le
    have h1 : b ^ 2 / 4 * (bump b t / mass b) ≤ t ^ 2 * (bump b t / mass b) := by
      by_cases h : 1 ≤ |b * (t - b)|
      · simp [bump_eq_zero h]
      · refine mul_le_mul_of_nonneg_right ?_ h0
        have h2 := (abs_lt.1 (not_le.1 h)).1
        have h3 : b / 2 ≤ t := by nlinarith
        nlinarith
    have h4 : (2 * 0 + t) ^ 2 * cur b t = (b ^ 2)⁻¹ * t ^ 2 +
        (1 - (b ^ 2)⁻¹) * (t ^ 2 * (bump b t / mass b)) := by unfold cur; ring
    have h5 : 0 ≤ (b ^ 2)⁻¹ * t ^ 2 := by positivity
    have h6 : 3 / 4 * (b ^ 2 / 4 * (bump b t / mass b)) ≤
        (1 - (b ^ 2)⁻¹) * (t ^ 2 * (bump b t / mass b)) :=
      mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    rw [h4]
    linarith
  rw [← e2]
  refine integral_mono_of_nonneg (.of_forall fun z => ?_) ?_ (.of_forall fun z => key (z 0))
  · have := bump_nonneg b (z 0)
    simp only [Pi.zero_apply]
    positivity
  · refine (i1.mul_const ((b ^ 2)⁻¹ + (1 - (b ^ 2)⁻¹) * (1 / mass b))).mono' ?_
      (.of_forall fun z => ?_)
    · have := (cur_contDiff b).continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · obtain ⟨h1, h2⟩ := cur_bounds hb (z 0)
      have h3 : 0 ≤ cur b (z 0) := le_trans (by positivity) h1
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [mul_zero, zero_add, sub_zero]
      gcongr

/-- The example in terms of `b`. -/
theorem core {b : ℝ} (hb : 2 ≤ b) : ∃ V : Vec 1 → ℝ, ContDiff ℝ ∞ V ∧
    UniformCurvature V ∧ IsOptimal V (0, 1) ∧ kappaRel V 1 ≤ b ^ 2 / mass b ∧
      gammaStar V ≤ 16 / b ^ 2 ∧ b ^ 2 / 16 ≤ lambdaStar V := by
  have hb1 : 1 ≤ b := by linarith
  have hm := mass_pos hb1
  have hi := inv_sq_le hb
  have hb2 : 0 < b ^ 2 := by positivity
  have hα : 0 < (b ^ 2)⁻¹ := inv_pos.2 hb2
  have hwc := cur_contDiff b
  obtain ⟨v, v', hv, hv1, hv2, h0⟩ := exists_double_primitive hwc
  have hN : Normalized (sep 1 v) (b ^ 2)⁻¹ ((b ^ 2)⁻¹ + (1 - (b ^ 2)⁻¹) * (1 / mass b)) := by
    refine ⟨by exact_mod_cast contDiff_infty.1 (sep_contDiff hv) 2, hα,
      (cur_bounds hb 0).1.trans (cur_bounds hb 0).2, fun θ => ?_⟩
    rw [sep_hess hv1 hv2, smul_one_le_diagonal, diagonal_le_smul_one]
    exact ⟨fun i => (cur_bounds hb _).1, fun i => (cur_bounds hb _).2⟩
  have hB : CurvatureBounds (sep 1 v) 1 (b ^ 2)⁻¹ ((b ^ 2)⁻¹ + (1 - (b ^ 2)⁻¹) * (1 / mass b)) :=
    fun θ => by simpa only [inv_one] using hN.bounds θ
  have hU : UniformCurvature (sep 1 v) := ⟨hN.contDiff, _, _, hN.pos, hN.le, hB⟩
  have ho : IsOptimal (sep 1 v) (0, 1) := isOptimal_zero_one hN (by linarith)
    (sep_score hv1 hv2 h0) (sep_meanHess hv1 hv2 hwc.continuous (cur_mean hb1))
  refine ⟨sep 1 v, sep_contDiff hv, hU, ho,
    (kappaRel_le hU Matrix.PosDef.one hα hB).trans ?_, ?_, ?_⟩
  · have h1 : 1 ≤ 1 / mass b := (one_le_div hm).2 (mass_le_one b)
    rw [div_inv_eq_mul, add_mul, inv_mul_cancel₀ hb2.ne']
    have h2 : (1 - (b ^ 2)⁻¹) * (1 / mass b) * b ^ 2 = b ^ 2 / mass b - 1 / mass b := by
      field_simp
    linarith
  · have h1 := (Lstar_rayleigh hU ho (tv (-b / 2))).1
    rw [tv_quadratic hv1 hv2 hU ho, tv_norm] at h1
    have h2 := moment_upper hb
    have h3 := (gammaStar_le_one hU ho).1
    rw [le_div_iff₀ hb2]
    nlinarith
  · have h1 := (Lstar_rayleigh hU ho (tv 0)).2
    rw [tv_quadratic hv1 hv2 hU ho, tv_norm] at h1
    have h2 := moment_lower hb
    linarith

end SharpBumpAux

end FisherRaoGVI
