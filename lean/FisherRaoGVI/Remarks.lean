module

public import FisherRaoGVI.Flow
public import FisherRaoGVI.Optimum
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-! # Remarks 2.2 and 3.2 -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ}

/-- The potential of the standard Gaussian target. -/
noncomputable def stdV (d : ℕ) : Vec d → ℝ := fun θ => ‖θ‖ ^ 2 / 2

namespace RemarksAux

open MeasureTheory ProbabilityTheory InformationTheory

theorem fderiv_stdV : fderiv ℝ (stdV d) = innerSL ℝ (E := Vec d) := by
  funext x
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
  rw [show stdV d = fun θ => 1 / 2 * ‖θ‖ ^ 2 by funext θ; simp only [stdV]; ring, h]
  ext y
  simp

theorem hess_stdV (θ : Vec d) : hess (stdV d) θ = 1 := by
  ext i j
  rw [hess, fderiv_stdV, Matrix.of_apply, ContinuousLinearMap.fderiv, innerSL_apply_apply,
    EuclideanSpace.inner_single_left]
  simp [Matrix.one_apply]

theorem gradient_stdV (θ : Vec d) : gradient (stdV d) θ = θ := by
  rw [gradient, fderiv_stdV]
  exact (InnerProductSpace.toDual ℝ (Vec d)).symm_apply_apply θ

theorem isProb_law (a : Param d) : IsProbabilityMeasure (law a) := by unfold law; infer_instance

theorem integrable_exp_quad :
    Integrable (fun v : Vec d => Real.exp (-stdV d v)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0).re
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [show (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-stdV d v : ℝ) : ℂ) by
    rw [stdV]; push_cast; ring, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- The target of `stdV` is the standard Gaussian. -/
theorem target_stdV (d : ℕ) : target (stdV d) = law (0, 1) := by
  have hi := integrable_exp_quad (d := d)
  rw [law, multivariateGaussian_zero_one, target]
  set Z : ℝ := ∫ v : Vec d, Real.exp (-stdV d v) with hZ
  have hZpos : 0 < Z := integral_exp_pos hi
  have : IsFiniteMeasure (volume.withDensity fun z : Vec d =>
      ENNReal.ofReal (Real.exp (-stdV d z) / Z)) :=
    isFiniteMeasure_withDensity_ofReal (hi.div_const _).2
  symm
  apply Measure.ext_of_charFun
  ext t
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num)
  have hV : ∀ v : Vec d, ((Real.exp (-stdV d v) : ℝ) : ℂ) =
      Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := fun v => by
    rw [stdV]; push_cast; congr 1; ring
  have hZ' : (Z : ℂ) = ∫ v : Vec d, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := by
    rw [hZ, ← integral_complex_ofReal]; simp_rw [hV]
  rw [← h0, ← hZ'] at h1
  have hm : Measurable (stdV d) := by unfold stdV; fun_prop
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h2 : ∀ x : Vec d, (ENNReal.ofReal (Real.exp (-stdV d x) / Z)).toReal •
      Complex.exp (inner ℝ x t * Complex.I) =
      (Z : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * inner ℝ t x) := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), Complex.exp_add, real_inner_comm, Complex.real_smul,
      Complex.ofReal_div, hV, mul_comm Complex.I]
    ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
  congr 1
  rw [Complex.I_sq]; ring

end RemarksAux

open RemarksAux in
theorem stdV_normalized : Normalized (stdV d) 1 1 where
  contDiff := (contDiff_norm_sq ℝ).div_const 2
  pos := one_pos
  le := le_rfl
  bounds θ := by simp [hess_stdV]

open RemarksAux in
theorem stdV_score_meanHess (a : Param d) :
    score (stdV d) a = -a.1 ∧ meanHess (stdV d) a = 1 := by
  have := isProb_law a
  constructor
  · simp only [score, gradient_stdV]
    rw [law, ProbabilityTheory.integral_id_multivariateGaussian]
  · ext i j
    simp [meanHess, hess_stdV]

/-- The objective for the standard Gaussian target. -/
theorem stdV_objective {a : Param d} (ha : a.2.PosDef) :
    objective (stdV d) a = (‖a.1‖ ^ 2 + a.2.trace - d - Real.log a.2.det) / 2 := by
  rw [objective, RemarksAux.target_stdV, klDiv_law Matrix.PosDef.one ha]
  simp [act]

theorem stdV_optimal : IsOptimal (stdV d) (0, 1) where
  posDef := Matrix.PosDef.one
  le b _ := by
    rw [stdV_objective (a := (0, 1)) Matrix.PosDef.one]
    simp [objective]

/-! ## Remark 2.2: the objective need not be geodesically convex

Coordinates `x = (m, c)` on `ℝ × (0, ∞)`, indexed by `Fin 2`. -/

namespace GeodesicConvexity

/-- The objective `(m² + c - 1 - log c) / 2`. -/
noncomputable def obj (x : Fin 2 → ℝ) : ℝ := (x 0 ^ 2 + x 1 - 1 - Real.log (x 1)) / 2

/-- The metric `dm²/c + dc²/(2c²)`. -/
noncomputable def metric (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / x 1, 0; 0, 1 / (2 * x 1 ^ 2)]

/-- The partial derivative `∂ᵢ f`. -/
noncomputable def partialD (f : (Fin 2 → ℝ) → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x i s)) (x i)

/-- The Christoffel symbol `Γᵏᵢⱼ` of the Levi-Civita connection of `metric`. -/
noncomputable def christoffel (k i j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  ∑ l, (metric x)⁻¹ k l / 2 * (partialD (fun y => metric y j l) i x
    + partialD (fun y => metric y i l) j x - partialD (fun y => metric y i j) l x)

/-- The matrix `∂ᵢ∂ⱼℰ - Γᵏᵢⱼ ∂ₖℰ` of the Riemannian Hessian. -/
noncomputable def riemHess (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => partialD (partialD obj j) i x - ∑ k, christoffel k i j x * partialD obj k x

end GeodesicConvexity

namespace RemarksAux

open GeodesicConvexity

/-! ### Calculus in the coordinates `![m, c]` -/

theorem update_zero (m c s : ℝ) : Function.update ![m, c] 0 s = ![s, c] := by
  ext i; fin_cases i <;> simp

theorem update_one (m c s : ℝ) : Function.update ![m, c] 1 s = ![m, s] := by
  ext i; fin_cases i <;> simp

theorem partialD_zero (f : (Fin 2 → ℝ) → ℝ) (m c : ℝ) :
    partialD f 0 ![m, c] = deriv (fun s => f ![s, c]) m := by simp [partialD, update_zero]

theorem partialD_one (f : (Fin 2 → ℝ) → ℝ) (m c : ℝ) :
    partialD f 1 ![m, c] = deriv (fun s => f ![m, s]) c := by simp [partialD, update_one]

theorem deriv_inv_sq {c : ℝ} (hc : 0 < c) : deriv (fun s : ℝ => 1 / (2 * s ^ 2)) c = -1 / c ^ 3 := by
  have h := (((hasDerivAt_pow 2 c).const_mul 2).fun_inv (by positivity)).deriv
  simp only [one_div]
  rw [h]
  field_simp
  norm_num

theorem deriv_one_div {c : ℝ} : deriv (fun s : ℝ => 1 / s) c = -1 / c ^ 2 := by
  simp only [one_div, deriv_inv, neg_div]

theorem metric_inv (m c : ℝ) (hc : 0 < c) : (metric ![m, c])⁻¹ = !![c, 0; 0, 2 * c ^ 2] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

theorem partialD_obj_zero (m c : ℝ) : partialD obj 0 ![m, c] = m := by
  rw [partialD_zero]
  have h := (((((hasDerivAt_pow 2 m).add_const c).sub_const 1).sub_const (Real.log c)).div_const 2).deriv
  simp only [obj, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine h.trans ?_
  norm_num

theorem partialD_obj_one (m : ℝ) {c : ℝ} (hc : 0 < c) :
    partialD obj 1 ![m, c] = (1 - 1 / c) / 2 := by
  rw [partialD_one]
  have h := ((((hasDerivAt_id c).const_add (m ^ 2)).sub_const 1).sub
    (Real.hasDerivAt_log hc.ne')).div_const 2 |>.deriv
  simp only [obj, Matrix.cons_val_zero, Matrix.cons_val_one, one_div]
  exact h

end RemarksAux

namespace GeodesicConvexity

open RemarksAux

theorem obj_eq (m c : ℝ) (hc : 0 < c) :
    objective (stdV 1) (WithLp.toLp 2 fun _ => m, c • (1 : Mat 1)) = obj ![m, c] := by
  rw [stdV_objective (Matrix.PosDef.one.smul hc)]
  simp [obj, EuclideanSpace.norm_sq_eq, Matrix.trace]

theorem christoffel_eq (m c : ℝ) (hc : 0 < c) :
    christoffel 0 0 1 ![m, c] = -1 / (2 * c) ∧ christoffel 0 1 0 ![m, c] = -1 / (2 * c) ∧
      christoffel 1 0 0 ![m, c] = 1 ∧ christoffel 1 1 1 ![m, c] = -1 / c ∧
      christoffel 0 0 0 ![m, c] = 0 ∧ christoffel 0 1 1 ![m, c] = 0 ∧
      christoffel 1 0 1 ![m, c] = 0 ∧ christoffel 1 1 0 ![m, c] = 0 := by
  have h1 := deriv_inv_sq hc
  have h2 := deriv_one_div (c := c)
  simp only [christoffel, Fin.sum_univ_two, metric_inv m c hc, partialD_zero, partialD_one]
  simp only [metric, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, deriv_const, h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem riemHess_eq (m c : ℝ) (hc : 0 < c) :
    riemHess ![m, c] = (1 / (2 * c)) • !![c + 1, m; m, 1] := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := christoffel_eq m c hc
  have h00 : partialD (partialD obj 0) 0 ![m, c] = 1 := by
    rw [partialD_zero]; simp only [partialD_obj_zero]; exact deriv_id m
  have h10 : partialD (partialD obj 0) 1 ![m, c] = 0 := by
    rw [partialD_one]; simp only [partialD_obj_zero]; exact deriv_const c m
  have h01 : partialD (partialD obj 1) 0 ![m, c] = 0 := by
    rw [partialD_zero]; simp only [partialD_obj_one _ hc]; exact deriv_const m _
  have h11 : partialD (partialD obj 1) 1 ![m, c] = 1 / (2 * c ^ 2) := by
    rw [partialD_one]
    have he : (fun s => partialD obj 1 ![m, s]) =ᶠ[nhds c] fun s => (1 - s⁻¹) / 2 := by
      filter_upwards [lt_mem_nhds hc] with s hs
      rw [partialD_obj_one m hs, one_div]
    rw [he.deriv_eq, (((hasDerivAt_inv hc.ne').const_sub 1).div_const 2).deriv]
    field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [riemHess, Fin.sum_univ_two, g1, g2, g3, g4, g5, g6, g7, g8, h00, h01, h10, h11,
      partialD_obj_zero, partialD_obj_one _ hc] <;> field_simp <;> ring

/-- Remark 2.2: the Riemannian Hessian is indefinite whenever `m² > c + 1`. -/
theorem riemHess_indefinite (m c : ℝ) (hc : 0 < c) (h : c + 1 < m ^ 2) :
    (∃ v, v ⬝ᵥ riemHess ![m, c] *ᵥ v < 0) ∧ ∃ v, 0 < v ⬝ᵥ riemHess ![m, c] *ᵥ v := by
  have hq (x y : ℝ) : ![x, y] ⬝ᵥ riemHess ![m, c] *ᵥ ![x, y] =
      1 / (2 * c) * ((c + 1) * x ^ 2 + 2 * m * x * y + y ^ 2) := by
    rw [riemHess_eq m c hc]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨⟨![1, -m], ?_⟩, ![0, 1], ?_⟩ <;> rw [hq]
  · exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
  · exact mul_pos (by positivity) (by norm_num)

end GeodesicConvexity

/-! ## Remark 3.2: covariance recovery from a small initial covariance -/

variable {V : Vec d → ℝ} {α β : ℝ}

namespace RemarksAux

theorem inv_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d))⁻¹ = c⁻¹ • (1 : Mat d) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_mul, one_smul]

/-- The reciprocal of the logistic profile. -/
theorem logistic_inv {b l t : ℝ} (hl : 0 < l) :
    (Real.exp (-t) * l⁻¹ + b * (1 - Real.exp (-t)))⁻¹ =
      l * Real.exp t / (1 + b * l * (Real.exp t - 1)) := by
  have := Real.exp_pos t
  rw [Real.exp_neg, ← inv_div]
  congr 1
  field_simp

theorem logistic_den {b l t : ℝ} (hb : 0 < b) (hl : 0 < l) (ht : 0 ≤ t) :
    0 < 1 + b * l * (Real.exp t - 1) := by
  have := sub_nonneg.2 (Real.one_le_exp ht)
  positivity

/-- The explicit precision along the flow of the standard Gaussian target. -/
theorem gaussian_precision {a : ℝ → Param d} (hf : IsFlow (stdV d) a) {t : ℝ} (ht : 0 ≤ t) :
    (a t).2⁻¹ = Real.exp (-t) • (a 0).2⁻¹ + (1 - Real.exp (-t)) • (1 : Mat d) := by
  have h := flow_precision_bounds stdV_normalized hf ht
  rw [one_mul] at h
  exact le_antisymm h.2 h.1

end RemarksAux

theorem flow_cov_lower (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a) {l : ℝ}
    (hl : 0 < l) (h0 : l • (1 : Mat d) ≤ (a 0).2) {t : ℝ} (ht : 0 ≤ t) :
    (l * Real.exp t / (1 + β * l * (Real.exp t - 1))) • (1 : Mat d) ≤ (a t).2 := by
  have hβ : 0 < β := h.pos.trans_le h.le
  have hs : 0 < Real.exp (-t) * l⁻¹ + β * (1 - Real.exp (-t)) := by
    have : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    have := Real.exp_pos (-t)
    positivity
  have h1 : (a 0).2⁻¹ ≤ l⁻¹ • (1 : Mat d) := by
    rw [← RemarksAux.inv_smul_one hl]
    exact inv_anti (Matrix.PosDef.one.smul hl) h0
  have h2 : (a t).2⁻¹ ≤ (Real.exp (-t) * l⁻¹ + β * (1 - Real.exp (-t))) • (1 : Mat d) := by
    refine (flow_precision_bounds h hf ht).2.trans ?_
    rw [add_smul, mul_smul (Real.exp (-t))]
    exact add_le_add_left (smul_le_smul_of_nonneg_left h1 (Real.exp_pos _).le) _
  have h3 := inv_anti (hf.posDef t ht).inv h2
  rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hf.posDef t ht).isUnit),
    RemarksAux.inv_smul_one hs, RemarksAux.logistic_inv hl] at h3

theorem flow_cov_recovery (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a) {l : ℝ}
    (hl : 0 < l) (h0 : l • (1 : Mat d) ≤ (a 0).2) {t : ℝ}
    (ht : max 0 (Real.log (1 / (β * l))) ≤ t) : (2 * β)⁻¹ • (1 : Mat d) ≤ (a t).2 := by
  have hβ : 0 < β := h.pos.trans_le h.le
  have ht0 := (le_max_left _ _).trans ht
  refine le_trans ?_ (flow_cov_lower h hf hl h0 ht0)
  refine smul_le_smul_of_nonneg_right ?_ zero_le_one
  have h1 := (Real.log_le_iff_le_exp (by positivity)).1 ((le_max_right _ _).trans ht)
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : 0 < β * l := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (RemarksAux.logistic_den hβ hl ht0)]
  linarith

/-- For a Gaussian target the covariance is explicit: each eigenvalue `l` of `C₀` evolves as
`l eᵗ / (1 + l (eᵗ - 1))`, with the same eigenvector. -/
theorem gaussian_flow_eigenvalue {a : ℝ → Param d} (hf : IsFlow (stdV d) a) {l : ℝ} (hl : 0 < l)
    {v : Vec d} (hv : act (a 0).2 v = l • v) {t : ℝ} (ht : 0 ≤ t) :
    act (a t).2 v = (l * Real.exp t / (1 + l * (Real.exp t - 1))) • v := by
  have hu (s : ℝ) (hs : 0 ≤ s) : IsUnit (a s).2.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hf.posDef s hs).isUnit
  have hinv (M : Mat d) (hM : IsUnit M.det) (w : Vec d) : act M⁻¹ (act M w) = w := by
    have : act (M⁻¹ * M) w = w := by rw [Matrix.nonsing_inv_mul _ hM]; simp [act]
    simpa [act] using this
  have hsm (M : Mat d) (c : ℝ) (w : Vec d) : act M (c • w) = c • act M w := by simp [act]
  have h0 : act (a 0).2⁻¹ v = l⁻¹ • v := by
    have := hinv _ (hu 0 le_rfl) v
    rwa [hv, hsm, ← eq_inv_smul_iff₀ hl.ne'] at this
  have h1 : act (a t).2⁻¹ v = (Real.exp (-t) * l⁻¹ + 1 * (1 - Real.exp (-t))) • v := by
    rw [RemarksAux.gaussian_precision hf ht, add_smul, mul_smul, ← h0]
    simp [act]
  have hs : (Real.exp (-t) * l⁻¹ + 1 * (1 - Real.exp (-t))) ≠ 0 := by
    intro h
    have := RemarksAux.logistic_inv (b := 1) (t := t) hl
    rw [h, inv_zero] at this
    have h2 := RemarksAux.logistic_den one_pos hl ht
    have h3 := Real.exp_pos t
    have : 0 < l * Real.exp t / (1 + 1 * l * (Real.exp t - 1)) := by positivity
    linarith
  have h2 := hinv _ ((Matrix.isUnit_nonsing_inv_det_iff).2 (hu t ht)) v
  rw [Matrix.nonsing_inv_nonsing_inv _ (hu t ht), h1, hsm, ← eq_inv_smul_iff₀ hs,
    RemarksAux.logistic_inv hl, one_mul] at h2
  exact h2

/-- An eigenvalue starting at `l < 1/2` is below `1/2` exactly before time `log ((1 - l) / l)`. -/
theorem gaussian_recovery_time {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    l * Real.exp t / (1 + l * (Real.exp t - 1)) < 1 / 2 ↔ t < Real.log ((1 - l) / l) := by
  have h := RemarksAux.logistic_den one_pos hl ht
  rw [one_mul] at h
  rw [div_lt_div_iff₀ h two_pos, Real.lt_log_iff_exp_lt (div_pos (by linarith) hl),
    lt_div_iff₀ hl]
  constructor <;> intro <;> linarith

/-- `log ((1 - l) / l) = log (1 / l) + o(1)` as `l ↓ 0`. -/
theorem gaussian_recovery_asymptotic :
    Filter.Tendsto (fun l : ℝ => Real.log ((1 - l) / l) - Real.log (1 / l))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Filter.Tendsto (fun l : ℝ => Real.log (1 - l)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : ContinuousAt (fun l : ℝ => Real.log (1 - l)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with l hl
  rw [Real.log_div (sub_pos.2 hl.2).ne' hl.1.ne', one_div, Real.log_inv]
  ring

/-- The same delay in the objective, in dimension one. -/
theorem gaussian_gap_delay {a : ℝ → Param 1} (hf : IsFlow (stdV 1) a) {c₀ : ℝ} (hc : 0 < c₀)
    (hc' : c₀ < 1) (h0 : a 0 = (0, c₀ • (1 : Mat 1))) {t : ℝ} (ht : 0 ≤ t) :
    (Real.log (1 / c₀) - t - 1) / 2 ≤ gap (stdV 1) (0, 1) (a t) := by
  have h1 := gaussian_flow_eigenvalue hf hc (v := EuclideanSpace.single 0 1)
    (by rw [h0]; simp [act]) ht
  have h2 : (a t).2 0 0 = c₀ * Real.exp t / (1 + c₀ * (Real.exp t - 1)) := by
    simpa [act] using congrArg (fun w : Vec 1 => w 0) h1
  have hden : 1 ≤ 1 + c₀ * (Real.exp t - 1) := by
    have := sub_nonneg.2 (Real.one_le_exp ht)
    have : 0 ≤ c₀ * (Real.exp t - 1) := by positivity
    linarith
  have hnum : 0 < c₀ * Real.exp t := by positivity
  have h3 : 0 < (a t).2 0 0 := by rw [h2]; exact div_pos hnum (by linarith)
  have h4 : Real.log ((a t).2 0 0) ≤ Real.log c₀ + t := by
    rw [← Real.log_exp t, ← Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    exact Real.log_le_log h3 (h2 ▸ div_le_self hnum.le hden)
  have h5 : objective (stdV 1) (0, 1) = 0 := by
    rw [stdV_objective (a := (0, 1)) Matrix.PosDef.one]; simp
  rw [gap, h5, stdV_objective (hf.posDef t ht), Matrix.det_fin_one, Matrix.trace_fin_one,
    one_div, Real.log_inv]
  have := sq_nonneg ‖(a t).1‖
  push_cast
  linarith

theorem gaussian_time_lower {a : ℝ → Param 1} (hf : IsFlow (stdV 1) a) {c₀ ε : ℝ} (hc : 0 < c₀)
    (hc' : c₀ < 1) (h0 : a 0 = (0, c₀ • (1 : Mat 1))) {t : ℝ} (ht : 0 ≤ t)
    (hε : gap (stdV 1) (0, 1) (a t) ≤ ε) : Real.log (1 / c₀) - 1 - 2 * ε ≤ t := by
  linarith [gaussian_gap_delay hf hc hc' h0 ht]

end FisherRaoGVI
