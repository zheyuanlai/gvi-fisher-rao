module

public import FisherRaoGVI.Taylor
public import FisherRaoGVI.Stein
public import FisherRaoGVI.Spectral
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Kullback–Leibler divergence of Gaussians and equation (2.2) -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

namespace KLAux

theorem integrable_exp_quad {b : ℝ} (hb : 0 < b) (w : Vec d) :
    Integrable (fun v : Vec d => Real.exp (-b * ‖v‖ ^ 2 + inner ℝ w v)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    1 w).re
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [one_mul]
  rw [show (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + ((inner ℝ w v : ℝ) : ℂ)) =
    ((-b * ‖v‖ ^ 2 + inner ℝ w v : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- The standard Gaussian has a Lebesgue density proportional to `exp (-‖z‖² / 2)`. -/
theorem stdG_density (d : ℕ) : ∃ c : ℝ, stdG d =
    volume.withDensity fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c)) := by
  have hi : Integrable (fun v : Vec d => Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
    simpa using integrable_exp_quad (d := d) (b := 1 / 2) (by norm_num) 0
  set Z : ℝ := ∫ v : Vec d, Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) with hZ
  have hZpos : 0 < Z := integral_exp_pos hi
  have hexp : ∀ z : Vec d, Real.exp (-‖z‖ ^ 2 / 2 - Real.log Z) =
      Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := fun z => by
    rw [Real.exp_sub, Real.exp_log hZpos, div_eq_inv_mul]; congr 2; ring
  refine ⟨Real.log Z, ?_⟩
  simp_rw [hexp]
  have : IsFiniteMeasure (volume.withDensity fun z : Vec d =>
      ENNReal.ofReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) :=
    isFiniteMeasure_withDensity_ofReal (hi.const_mul _).2
  apply Measure.ext_of_charFun
  ext t
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num)
  have hZ' : (Z : ℂ) = ∫ v : Vec d, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := by
    rw [hZ, ← integral_complex_ofReal]; congr 1; ext v; push_cast; rfl
  rw [← h0, ← hZ'] at h1
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h2 : ∀ x : Vec d, (ENNReal.ofReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))).toReal •
      Complex.exp (inner ℝ x t * Complex.I) =
      (Z : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * inner ℝ t x) := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), Complex.exp_add, real_inner_comm, Complex.real_smul,
      mul_comm Complex.I]
    push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
  congr 1
  rw [Complex.I_sq]; ring

theorem act_mul (A B : Mat d) (v : Vec d) : act A (act B v) = act (A * B) v := by
  simp [act]

theorem act_one (v : Vec d) : act 1 v = v := by simp [act]

theorem act_measurable (A : Mat d) : Measurable (act A) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable

/-- Lebesgue measure under an affine map. -/
theorem volume_affine (m : Vec d) {R : Mat d} (hR : R.det ≠ 0) :
    (volume : Measure (Vec d)) =
      ENNReal.ofReal |R.det| • volume.map (fun z : Vec d => m + act R z) := by
  have hdet : LinearMap.det (Matrix.toEuclideanLin R) = R.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have h1 : volume.map (fun z : Vec d => act R z) = ENNReal.ofReal |R.det⁻¹| • volume := by
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec d))
      (f := Matrix.toEuclideanLin R) (by rwa [hdet])
    rw [hdet] at this
    exact this
  have h2 : volume.map (fun z : Vec d => m + act R z) = ENNReal.ofReal |R.det⁻¹| • volume := by
    rw [show (fun z : Vec d => m + act R z) = (fun x => m + x) ∘ (fun z => act R z) from rfl,
      ← Measure.map_map (measurable_const_add m) (act_measurable R), h1,
      Measure.map_smul, map_add_left_eq_self]
  rw [h2, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hR]
  simp

theorem det_sqrt {C : Mat d} (hC : C.PosDef) :
    0 < (CFC.sqrt C).det ∧ C.det = (CFC.sqrt C).det ^ 2 :=
  ⟨(sqrt_posDef hC).det_pos, by rw [sq, ← Matrix.det_mul, sqrt_mul_sqrt hC]⟩

theorem sqrt_inv_mul {C : Mat d} (hC : C.PosDef) : (CFC.sqrt C)⁻¹ * CFC.sqrt C = 1 :=
  Matrix.nonsing_inv_mul _ (det_sqrt hC).1.ne'.isUnit

/-- Log density of `N(m, C)`, up to the additive normalizing constant of the standard Gaussian. -/
noncomputable def logDens (c : ℝ) (a : Param d) (x : Vec d) : ℝ :=
  -‖act (CFC.sqrt a.2)⁻¹ (x - a.1)‖ ^ 2 / 2 - c - Real.log a.2.det / 2

theorem logDens_measurable (c : ℝ) (a : Param d) : Measurable (logDens c a) := by
  have := (act_measurable (CFC.sqrt a.2)⁻¹).comp (measurable_id.sub_const a.1)
  unfold logDens
  exact (((this.norm.pow_const 2).neg.div_const 2).sub_const c).sub_const _

theorem logDens_affine (c : ℝ) {a : Param d} (ha : a.2.PosDef) (z : Vec d) :
    logDens c a (a.1 + act (CFC.sqrt a.2) z) =
      -‖z‖ ^ 2 / 2 - c - Real.log (CFC.sqrt a.2).det := by
  rw [logDens, add_sub_cancel_left, act_mul, sqrt_inv_mul ha, act_one, (det_sqrt ha).2, Real.log_pow]
  push_cast; ring

theorem law_eq_map (a : Param d) :
    law a = (stdG d).map fun z => a.1 + act (CFC.sqrt a.2) z := rfl

theorem affine_measurable (m : Vec d) (R : Mat d) : Measurable fun z => m + act R z :=
  (act_measurable R).const_add m

theorem law_density {c : ℝ} (hc : stdG d =
      volume.withDensity fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c)))
    {a : Param d} (ha : a.2.PosDef) :
    law a = volume.withDensity fun x => ENNReal.ofReal (Real.exp (logDens c a x)) := by
  have hT := affine_measurable a.1 (CFC.sqrt a.2)
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (logDens c a x)) :=
    (logDens_measurable c a).exp.ennreal_ofReal
  obtain ⟨hR, -⟩ := det_sqrt ha
  ext s hs
  rw [law_eq_map, Measure.map_apply hT hs, hc, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  conv_rhs => rw [volume_affine a.1 hR.ne']
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map hs hm hT, smul_eq_mul]
  refine Eq.trans ?_ (lintegral_const_mul _ (hm.comp hT))
  congr 1
  ext z
  rw [logDens_affine c ha, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hR, Real.exp_sub _ (Real.log _),
    Real.exp_log hR, mul_div_cancel₀ _ hR.ne']

/-- Divergence of two probability measures given by Lebesgue log densities. -/
theorem klDiv_density {μ ν : Measure (Vec d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : Vec d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = volume.withDensity fun x => ENNReal.ofReal (Real.exp (f x)))
    (hν : ν = volume.withDensity fun x => ENNReal.ofReal (Real.exp (g x)))
    (hi : Integrable (fun x => f x - g x) μ) :
    klDiv μ ν ≠ ⊤ ∧ (klDiv μ ν).toReal = ∫ x, (f x - g x) ∂μ := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (f x - g x)) :=
    (hf.sub hg).exp.ennreal_ofReal
  have h : μ = ν.withDensity fun x => ENNReal.ofReal (Real.exp (f x - g x)) := by
    rw [hν, ← withDensity_mul _ hg.exp.ennreal_ofReal hm, hμ]
    congr 1
    ext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_sub_cancel]
  have hac : μ ≪ ν := h ▸ withDensity_absolutelyContinuous _ _
  have hllr : llr μ ν =ᵐ[μ] fun x => f x - g x := by
    have h1 := Measure.rnDeriv_withDensity ν hm
    rw [← h] at h1
    filter_upwards [hac.ae_le h1] with x hx
    rw [llr_def]
    simp only [hx]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact ⟨klDiv_ne_top hac (hi.congr hllr.symm), by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr]⟩

instance (a : Param d) : IsProbabilityMeasure (law a) := by unfold law; infer_instance

theorem integrable_norm_sq_affine (u : Vec d) (D : Mat d) :
    Integrable (fun z : Vec d => ‖u + act D z‖ ^ 2) (stdG d) := by
  refine ((integrable_const (2 * ‖u‖ ^ 2)).add
    (integrable_norm_sq.const_mul (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ^ 2))).mono'
    ((affine_measurable u D).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have h1 : ‖act D z‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ * ‖z‖ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) D).le_opNorm z
  have h2 := norm_add_le u (act D z)
  have h3 : ‖act D z‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]; gcongr
  have h4 : ‖u + act D z‖ ^ 2 ≤ (‖u‖ + ‖act D z‖) ^ 2 := by gcongr
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u‖ - ‖act D z‖)]

theorem norm_sq_act (A : Mat d) (v : Vec d) :
    ‖act A v‖ ^ 2 = inner ℝ v (act (Aᵀ * A) v) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [act, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]

theorem sqrt_inv_transpose_mul {C : Mat d} (hC : C.PosDef) :
    ((CFC.sqrt C)⁻¹)ᵀ * (CFC.sqrt C)⁻¹ = C⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, posDef_isSymm (sqrt_posDef hC), ← Matrix.mul_inv_rev,
    sqrt_mul_sqrt hC]

/-- Integral of a Gaussian log density under another Gaussian. -/
theorem integral_logDens (c : ℝ) {a b : Param d} (ha : a.2.PosDef) (hb : b.2.PosDef) :
    Integrable (logDens c a) (law b) ∧ ∫ x, logDens c a x ∂law b =
      -(inner ℝ (b.1 - a.1) (act a.2⁻¹ (b.1 - a.1)) + (a.2⁻¹ * b.2).trace) / 2 - c
        - Real.log a.2.det / 2 := by
  have hT := affine_measurable b.1 (CFC.sqrt b.2)
  have hL := logDens_measurable c a
  set u := act (CFC.sqrt a.2)⁻¹ (b.1 - a.1) with hu
  set D := (CFC.sqrt a.2)⁻¹ * CFC.sqrt b.2 with hD
  have hcomp : (fun z => logDens c a (b.1 + act (CFC.sqrt b.2) z)) =
      fun z => (-1 / 2) * ‖u + act D z‖ ^ 2 - (c + Real.log a.2.det / 2) := by
    ext z
    have : act (CFC.sqrt a.2)⁻¹ (b.1 + act (CFC.sqrt b.2) z - a.1) = u + act D z := by
      rw [hu, hD, ← act_mul, add_sub_right_comm]
      exact map_add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2)⁻¹) _ _
    rw [logDens, this]; ring
  have hi := (integrable_norm_sq_affine u D).const_mul (-1 / 2)
  have hfrob : frobSq D = (a.2⁻¹ * b.2).trace := by
    rw [frobSq_eq_trace, hD, Matrix.transpose_mul, posDef_isSymm (sqrt_posDef hb), Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, sqrt_inv_transpose_mul ha, Matrix.mul_assoc,
      sqrt_mul_sqrt hb]
  constructor
  · rw [law_eq_map, integrable_map_measure hL.aestronglyMeasurable hT.aemeasurable]
    change Integrable (fun z => logDens c a (b.1 + act (CFC.sqrt b.2) z)) _
    rw [hcomp]
    exact hi.sub (integrable_const _)
  · rw [law_eq_map, integral_map hT.aemeasurable hL.aestronglyMeasurable, hcomp,
      integral_sub hi (integrable_const _), integral_const_mul, integral_norm_sq_affine,
      hfrob, hu, norm_sq_act, sqrt_inv_transpose_mul ha]
    simp only [integral_const, probReal_univ, one_smul]
    ring

theorem abs_potential_le (h : Normalized V α β) (x : Vec d) :
    |V x| ≤ (|V 0| + ‖gradient V 0‖ + β / 2) * (1 + ‖x‖ ^ 2) := by
  have h1 := h.taylor_lower 0 x
  have h2 := h.taylor_upper 0 x
  rw [sub_zero] at h1 h2
  have h3 := abs_le.1 (abs_real_inner_le_norm (gradient V 0) x)
  have h4 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (gradient V 0))
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have h6 : 0 ≤ α / 2 * ‖x‖ ^ 2 := by positivity
  have h7 : 0 ≤ β / 2 * ‖x‖ ^ 2 := by positivity
  have h8 : 0 ≤ |V 0| * ‖x‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [neg_abs_le (V 0), le_abs_self (V 0)]

theorem integrable_potential (h : Normalized V α β) (a : Param d) : Integrable V (law a) := by
  have hT := affine_measurable a.1 (CFC.sqrt a.2)
  have hV := h.contDiff.continuous
  rw [law_eq_map, integrable_map_measure hV.aestronglyMeasurable hT.aemeasurable]
  exact (((integrable_const (1 : ℝ)).add (integrable_norm_sq_affine a.1 (CFC.sqrt a.2))).const_mul
    (|V 0| + ‖gradient V 0‖ + β / 2)).mono' (hV.measurable.comp hT).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => abs_potential_le h _)

theorem integrable_exp_neg (h : Normalized V α β) : Integrable fun x => Real.exp (-V x) := by
  refine ((integrable_exp_quad (d := d) (half_pos h.pos) (-gradient V 0)).const_mul
    (Real.exp (-V 0))).mono' h.contDiff.continuous.neg.rexp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  have h1 := h.taylor_lower 0 x
  rw [sub_zero] at h1
  rw [inner_neg_left]
  gcongr
  linarith

/-- The target as a Lebesgue log density; it is a probability measure. -/
theorem target_density (h : Normalized V α β) :
    IsProbabilityMeasure (target V) ∧ target V = volume.withDensity fun x =>
      ENNReal.ofReal (Real.exp (-V x - Real.log (∫ x, Real.exp (-V x)))) := by
  have hi := integrable_exp_neg h
  have hZ : 0 < ∫ x, Real.exp (-V x) := integral_exp_pos hi
  constructor
  · constructor
    rw [target, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (Filter.Eventually.of_forall fun x => by positivity), integral_div, div_self hZ.ne',
      ENNReal.ofReal_one]
  · rw [target]
    simp_rw [Real.exp_sub, Real.exp_log hZ]

/-- The objective is finite and explicit. -/
theorem objective_aux (h : Normalized V α β) {c : ℝ} (hc : stdG d =
      volume.withDensity fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c)))
    {a : Param d} (ha : a.2.PosDef) :
    klDiv (law a) (target V) ≠ ⊤ ∧ (klDiv (law a) (target V)).toReal =
      energy V a + (-d / 2 - c + Real.log (∫ x, Real.exp (-V x))) := by
  obtain ⟨hp, ht⟩ := target_density h
  obtain ⟨hi, he⟩ := integral_logDens c ha ha
  have hV := integrable_potential h a
  have hn : Integrable (fun x => -V x) (law a) := hV.neg
  have hV' : Integrable (fun x => -V x - Real.log (∫ x, Real.exp (-V x))) (law a) :=
    hn.sub (integrable_const _)
  obtain ⟨h1, h2⟩ := klDiv_density (logDens_measurable c a)
    (h.contDiff.continuous.measurable.neg.sub_const _) (law_density hc ha) ht (hi.sub hV')
  refine ⟨h1, h2.trans ?_⟩
  simp only [Pi.neg_apply]
  rw [integral_sub hi hV', he, integral_sub hn (integrable_const _), integral_neg, energy,
    Matrix.nonsing_inv_mul _ ha.det_pos.ne'.isUnit, sub_self]
  simp [act]
  ring

end KLAux

/-- Equation (2.2): the KL objective is `E_{ρ_a}[V] - ½ log det C` up to a constant. -/
theorem objective_eq_energy (h : Normalized V α β) :
    ∃ c : ℝ, ∀ a : Param d, a.2.PosDef → objective V a = energy V a + c := by
  obtain ⟨c, hc⟩ := KLAux.stdG_density d
  exact ⟨_, fun a ha => (KLAux.objective_aux h hc ha).2⟩

/-- The divergence in the objective is finite, so `objective` is the actual KL divergence. -/
theorem objective_ne_top (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) :
    klDiv (law a) (target V) ≠ ⊤ := by
  obtain ⟨c, hc⟩ := KLAux.stdG_density d
  exact (KLAux.objective_aux h hc ha).1

/-- Closed form of the KL divergence between two nondegenerate Gaussians. -/
theorem klDiv_law {a b : Param d} (ha : a.2.PosDef) (hb : b.2.PosDef) :
    (klDiv (law b) (law a)).toReal =
      (inner ℝ (b.1 - a.1) (act a.2⁻¹ (b.1 - a.1)) + (a.2⁻¹ * b.2).trace - d
        - Real.log (b.2.det / a.2.det)) / 2 := by
  obtain ⟨c, hc⟩ := KLAux.stdG_density d
  obtain ⟨hi, he⟩ := KLAux.integral_logDens c ha hb
  obtain ⟨hi', he'⟩ := KLAux.integral_logDens c hb hb
  rw [(KLAux.klDiv_density (KLAux.logDens_measurable c b) (KLAux.logDens_measurable c a)
    (KLAux.law_density hc hb) (KLAux.law_density hc ha) (hi'.sub hi)).2, integral_sub hi' hi, he, he',
    Matrix.nonsing_inv_mul _ hb.det_pos.ne'.isUnit, sub_self,
    Real.log_div hb.det_pos.ne' ha.det_pos.ne']
  simp [act]
  ring

end FisherRaoGVI
