module

public import FisherRaoGVI.Taylor
public import FisherRaoGVI.Stein
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Covariance
public import FisherRaoGVI.Spectral
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-! # Proposition 2.3: affine equivariance -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d : ℕ}

/-- `V̂(z) = V(b + S z)`. -/
def pullV (V : Vec d → ℝ) (S : Mat d) (b : Vec d) : Vec d → ℝ := fun z => V (b + act S z)

/-- `(m̂, Ĉ) = (S⁻¹(m - b), S⁻¹ C S⁻ᵀ)`. -/
def pullA (S : Mat d) (b : Vec d) (a : Param d) : Param d :=
  (act S⁻¹ (a.1 - b), S⁻¹ * a.2 * S⁻¹ᵀ)

namespace AffineAux

theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by
  simp [act]
theorem act_one (v : Vec d) : act (1 : Mat d) v = v := by simp [act]
theorem act_add (A : Mat d) (v w : Vec d) : act A (v + w) = act A v + act A w := by simp [act]
theorem act_sub (A : Mat d) (v w : Vec d) : act A (v - w) = act A v - act A w := by simp [act]
theorem act_smul (A : Mat d) (c : ℝ) (v : Vec d) : act A (c • v) = c • act A v := by simp [act]
theorem act_neg (A : Mat d) (v : Vec d) : act A (-v) = -act A v := by simp [act]
theorem act_apply (A : Mat d) (v : Vec d) (i : Fin d) : act A v i = ∑ j, A i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]
theorem inner_act (A : Mat d) (u v : Vec d) : inner ℝ u (act A v) = inner ℝ (act Aᵀ u) v := by
  rw [real_inner_comm v]
  simp only [act, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

variable {S : Mat d}
theorem inv_mul (hS : IsUnit S.det) : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS
theorem mul_inv (hS : IsUnit S.det) : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
theorem invT_mul (hS : IsUnit S.det) : S⁻¹ᵀ * Sᵀ = 1 := by
  rw [← Matrix.transpose_mul, mul_inv hS, Matrix.transpose_one]
theorem mul_invT (hS : IsUnit S.det) : Sᵀ * S⁻¹ᵀ = 1 := by
  rw [← Matrix.transpose_mul, inv_mul hS, Matrix.transpose_one]
theorem isUnit_inv (hS : IsUnit S.det) : IsUnit S⁻¹ :=
  (Matrix.isUnit_nonsing_inv_iff).2 ((Matrix.isUnit_iff_isUnit_det _).2 hS)

theorem act_inv_act (hS : IsUnit S.det) (v : Vec d) : act S⁻¹ (act S v) = v := by
  rw [← act_mul, inv_mul hS, act_one]
theorem act_act_inv (hS : IsUnit S.det) (v : Vec d) : act S (act S⁻¹ v) = v := by
  rw [← act_mul, mul_inv hS, act_one]

/-- `S⁻¹ (S X)`-type cancellations for associated products. -/
theorem inv_mul_cancel_left (hS : IsUnit S.det) (X : Mat d) : S⁻¹ * (S * X) = X := by
  rw [← mul_assoc, inv_mul hS, one_mul]
theorem mul_inv_cancel_left (hS : IsUnit S.det) (X : Mat d) : S * (S⁻¹ * X) = X := by
  rw [← mul_assoc, mul_inv hS, one_mul]
theorem mul_inv_cancel_right (hS : IsUnit S.det) (X : Mat d) : X * S * S⁻¹ = X := by
  rw [mul_assoc, mul_inv hS, mul_one]
theorem invT_mul_cancel_left (hS : IsUnit S.det) (X : Mat d) : S⁻¹ᵀ * (Sᵀ * X) = X := by
  rw [← mul_assoc, invT_mul hS, one_mul]
theorem mul_invT_cancel_left (hS : IsUnit S.det) (X : Mat d) : Sᵀ * (S⁻¹ᵀ * X) = X := by
  rw [← mul_assoc, mul_invT hS, one_mul]

theorem normalized {V : Vec d → ℝ} (h : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := h.bounds
  exact ⟨α, β, h.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩

theorem frobSq_conj {C U : Mat d} (hC : C.PosDef) (hU : U.IsSymm) :
    frobSq ((CFC.sqrt C)⁻¹ * U * (CFC.sqrt C)⁻¹) = (C⁻¹ * U * (C⁻¹ * U)).trace := by
  have hR := posDef_isSymm (sqrt_posDef hC)
  have hRi : ((CFC.sqrt C)⁻¹)ᵀ = (CFC.sqrt C)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR.eq]
  have hCi : C⁻¹ = (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ := by
    rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hC]
  rw [frobSq_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul, hRi, hU.eq, hCi]
  generalize (CFC.sqrt C)⁻¹ = R
  rw [show R * (U * R) * (R * U * R) = R * (U * R * (R * U * R)) by simp only [mul_assoc],
    Matrix.trace_mul_comm]
  rw [show U * R * (R * U * R) * R = U * (R * R * U * (R * R)) by simp only [mul_assoc],
    Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem frobSq_one_sub {C H : Mat d} (hC : C.PosDef) (hH : H.IsSymm) :
    frobSq (1 - CFC.sqrt C * H * CFC.sqrt C) = ((1 - C * H) * (1 - C * H)).trace := by
  have hR := posDef_isSymm (sqrt_posDef hC)
  have hRR := sqrt_mul_sqrt hC
  rw [frobSq_eq_trace]
  generalize CFC.sqrt C = R at *
  subst hRR
  have h1 : (R * H * R).trace = (R * R * H).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc]
  have h2 : (R * H * R * (R * H * R)).trace = (R * R * H * (R * R * H)).trace := by
    rw [Matrix.trace_mul_comm (R * H * R) (R * H * R),
      show R * H * R * (R * H * R) = (R * H * R * R * H) * R by simp only [mul_assoc],
      Matrix.trace_mul_comm]
    simp only [mul_assoc]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one, hR.eq, hH.eq,
    ← mul_assoc] at h1 h2 ⊢
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.trace_sub, ← mul_assoc] at h1 h2 ⊢
  linarith

theorem sqrt_exp_sqrt {C H : Mat d} (hC : C.PosDef) (τ : ℝ) :
    CFC.sqrt C * NormedSpace.exp (τ • (1 - CFC.sqrt C * H * CFC.sqrt C)) * CFC.sqrt C =
      NormedSpace.exp (τ • (1 - C * H)) * C := by
  have hu : IsUnit (CFC.sqrt C) := (sqrt_posDef hC).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hRR := sqrt_mul_sqrt hC
  generalize CFC.sqrt C = R at *
  subst hRR
  have : R * (τ • (1 - R * H * R)) * R⁻¹ = τ • (1 - R * R * H) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, Matrix.mul_nonsing_inv _ hd,
      show R * (R * H * R) * R⁻¹ = R * R * H * (R * R⁻¹) by simp only [mul_assoc],
      Matrix.mul_nonsing_inv _ hd, mul_one]
  rw [← this, Matrix.exp_conj _ _ hu, mul_assoc (R * _), ← mul_assoc (R⁻¹),
    Matrix.nonsing_inv_mul _ hd, one_mul]

end AffineAux

variable {V : Vec d → ℝ} {S : Mat d} {b : Vec d}

namespace AffineAux

theorem pullA_inv (hS : IsUnit S.det) (a : Param d) :
    (pullA S b a).2⁻¹ = Sᵀ * a.2⁻¹ * S := by
  rw [pullA, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hS,
    Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose]),
    mul_assoc]

theorem smul_conj (c : ℝ) (A : Mat d) : c • (S⁻¹ * A * S⁻¹ᵀ) = S⁻¹ * (c • A) * S⁻¹ᵀ := by
  simp only [mul_smul_comm, smul_mul_assoc]

theorem conj_le_iff (hS : IsUnit S.det) {A B : Mat d} :
    S⁻¹ * A * S⁻¹ᵀ ≤ S⁻¹ * B * S⁻¹ᵀ ↔ A ≤ B := by
  constructor <;> intro h
  · have := conj_le Sᵀ h
    simpa only [Matrix.transpose_transpose, mul_assoc, invT_mul hS, mul_one,
      mul_inv_cancel_left hS] using this
  · simpa only [Matrix.transpose_transpose] using conj_le S⁻¹ᵀ h

/-- `z ↦ b + S z` as a measurable equivalence. -/
def phi (hS : IsUnit S.det) (b : Vec d) : Vec d ≃ᵐ Vec d :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun z => b + act S z
      invFun := fun y => act S⁻¹ (y - b)
      left_inv := fun z => by simp only [add_sub_cancel_left, act_inv_act hS]
      right_inv := fun y => by simp only [act_act_inv hS, add_sub_cancel]
      continuous_toFun := by unfold act; fun_prop
      continuous_invFun := by unfold act; fun_prop }

theorem phi_apply (hS : IsUnit S.det) (b z : Vec d) : phi hS b z = b + act S z := rfl

theorem coe_phi (hS : IsUnit S.det) (b : Vec d) : ⇑(phi hS b) = fun z => b + act S z := rfl

theorem map_phi_volume (hS : IsUnit S.det) (b : Vec d) :
    (volume : Measure (Vec d)).map (phi hS b) = ENNReal.ofReal |S.det⁻¹| • volume := by
  have hdet : LinearMap.det (S.toLpLin 2 2) ≠ 0 := by
    rw [LinearMap.det_toLpLin]; exact hS.ne_zero
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec d)) hdet
  rw [LinearMap.det_toLpLin] at h1
  have h2 : ⇑(phi hS b) = (fun y => b + y) ∘ ⇑(S.toLpLin 2 2) := rfl
  rw [h2, ← Measure.map_map (by fun_prop)
    (LinearMap.continuous_of_finiteDimensional _).measurable, h1, Measure.map_smul,
    map_add_left_eq_self]

theorem hasFDerivAt_affine (S : Mat d) (b z : Vec d) :
    HasFDerivAt (fun z => b + act S z) (Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d) z :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d).hasFDerivAt.const_add b

theorem fderiv_pullV {V : Vec d → ℝ} (hV : ContDiff ℝ 2 V) (S : Mat d) (b z : Vec d) :
    fderiv ℝ (pullV V S b) z =
      (fderiv ℝ V (b + act S z)).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d) :=
  ((hV.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_affine S b z)).fderiv

theorem fderiv_fderiv_pullV {V : Vec d → ℝ} (hV : ContDiff ℝ 2 V) (S : Mat d) (b z u v : Vec d) :
    fderiv ℝ (fderiv ℝ (pullV V S b)) z u v =
      fderiv ℝ (fderiv ℝ V) (b + act S z) (act S u) (act S v) := by
  have h1 : fderiv ℝ (pullV V S b) = fun z => (fderiv ℝ V (b + act S z)).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d) := funext (fderiv_pullV hV S b)
  have h2 : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 := ((h2 (b + act S z)).hasFDerivAt.comp z (hasFDerivAt_affine S b z)).clm_comp
    (hasFDerivAt_const (Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d) z)
  rw [h1]
  erw [h3.fderiv]
  simp [act]

theorem fderiv_fderiv_eq_sum (V : Vec d → ℝ) (θ u v : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ u v = ∑ i, ∑ j, u i * hess V θ i j * v j := by
  have hu : ∀ w : Vec d, w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := fun w => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu u, hu v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, hess, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have hac : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
    refine ⟨fun h => ?_, fun h => h.map e.measurable⟩
    simpa only [MeasurableEquiv.map_symm_map] using h.map e.symm.measurable
  by_cases h : μ ≪ ν
  swap
  · rw [klDiv_of_not_ac h, klDiv_of_not_ac (mt hac.1 h)]
  have hl : (llr (μ.map e) (ν.map e)) ∘ e =ᵐ[μ] llr μ ν := by
    filter_upwards [h.ae_le (e.measurableEmbedding.rnDeriv_map μ ν)] with x hx
    simp only [Function.comp, llr, hx]
  have hi : Integrable (llr (μ.map e) (ν.map e)) (μ.map e) ↔ Integrable (llr μ ν) μ := by
    rw [integrable_map_equiv]; exact integrable_congr hl
  by_cases h' : Integrable (llr μ ν) μ
  swap
  · rw [klDiv_of_not_integrable h', klDiv_of_not_integrable (mt hi.1 h')]
  rw [klDiv_of_ac_of_integrable h h', klDiv_of_ac_of_integrable (hac.2 h) (hi.2 h'),
    integral_map_equiv]
  have h3 := integral_congr_ae hl
  simp only [Function.comp] at h3
  rw [h3]
  simp only [measureReal_def, e.map_apply, Set.preimage_univ]

theorem target_pull (hS : IsUnit S.det) {V : Vec d → ℝ} (hV : Measurable V) (b : Vec d) :
    (target (pullV V S b)).map (phi hS b) = target V := by
  have hc : (0 : ℝ) < |S.det⁻¹| := abs_pos.2 (inv_ne_zero hS.ne_zero)
  have hZ : ∫ x, Real.exp (-pullV V S b x) = |S.det⁻¹| * ∫ x, Real.exp (-V x) := by
    have := integral_map_equiv (μ := (volume : Measure (Vec d))) (phi hS b)
      (fun y => Real.exp (-V y))
    rw [map_phi_volume, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul] at this
    exact this.symm
  ext s hs
  have hm : Measurable fun θ => ENNReal.ofReal
      (Real.exp (-V θ) / (|S.det⁻¹| * ∫ x, Real.exp (-V x))) := by fun_prop
  rw [(phi hS b).map_apply, target, target, withDensity_apply _ ((phi hS b).measurable hs),
    withDensity_apply _ hs, hZ]
  have := setLIntegral_map (μ := (volume : Measure (Vec d))) hs hm (phi hS b).measurable
  refine this.symm.trans ?_
  rw [map_phi_volume, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun θ => ?_
  rw [← ENNReal.ofReal_mul hc.le, ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']

/-- A fixed two-sided multiplication passes through a one-sided derivative. -/
theorem hasDerivWithinAt_conj (A B : Mat d) {c : ℝ → Mat d} {c' : Mat d} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt c c' s t) :
    HasDerivWithinAt (fun x => A * c x * B) (A * c' * B) s t := by
  open scoped Matrix.Norms.Elementwise in
  let L : Mat d →L[ℝ] Mat d :=
    { toFun := fun X => A * X * B
      map_add' := fun X Y => by simp only [mul_add, add_mul]
      map_smul' := fun r X => by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      cont := by fun_prop }
  open scoped Matrix.Norms.Elementwise in
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

end AffineAux

theorem pullA_posDef (hS : IsUnit S.det) {a : Param d} :
    (pullA S b a).2.PosDef ↔ a.2.PosDef := by
  have h := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := a.2) (AffineAux.isUnit_inv hS)
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- `a ↦ â` is onto, with inverse `(m, C) ↦ (b + S m, S C Sᵀ)`. -/
theorem pullA_surjective (hS : IsUnit S.det) : Function.Surjective (pullA S b) := by
  intro a
  refine ⟨(b + act S a.1, S * a.2 * Sᵀ), Prod.ext ?_ ?_⟩
  · simp only [pullA, add_sub_cancel_left, AffineAux.act_inv_act hS]
  · simp only [pullA, mul_assoc, AffineAux.mul_invT hS, AffineAux.inv_mul_cancel_left hS, mul_one]

theorem hess_pullV (hV : ContDiff ℝ 2 V) (z : Vec d) :
    hess (pullV V S b) z = Sᵀ * hess V (b + act S z) * S := by
  ext i j
  have hs : ∀ (k l : Fin d), act S (EuclideanSpace.single k 1) l = S l k := fun k l => by
    simp [act]
  rw [hess, Matrix.of_apply, AffineAux.fderiv_fderiv_pullV hV, AffineAux.fderiv_fderiv_eq_sum]
  simp only [hs, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem gradient_pullV (hV : ContDiff ℝ 2 V) (z : Vec d) :
    gradient (pullV V S b) z = act Sᵀ (gradient V (b + act S z)) := by
  refine ext_inner_right ℝ fun v => ?_
  have h := AffineAux.inner_act S (gradient V (b + act S z)) v
  rw [← h]
  simp only [gradient, InnerProductSpace.toDual_symm_apply, AffineAux.fderiv_pullV hV]
  rfl

theorem law_pullA (hS : IsUnit S.det) {a : Param d} (ha : a.2.PosDef) :
    (law (pullA S b a)).map (fun z => b + act S z) = law a := by
  have hR := posDef_isSymm (sqrt_posDef ha)
  have h1 : pullA S b a = (act S⁻¹ (a.1 - b), S⁻¹ * CFC.sqrt a.2 * (S⁻¹ * CFC.sqrt a.2)ᵀ) := by
    refine Prod.ext rfl ?_
    simp only [pullA, Matrix.transpose_mul, hR.eq]
    rw [mul_assoc S⁻¹ (CFC.sqrt a.2), ← mul_assoc (CFC.sqrt a.2), sqrt_mul_sqrt ha, mul_assoc]
  have h2 : a = (a.1, CFC.sqrt a.2 * (CFC.sqrt a.2)ᵀ) := by
    rw [hR.eq, sqrt_mul_sqrt ha]
  conv_rhs => rw [h2, law_factor]
  rw [h1, law_factor, Measure.map_map (by unfold act; fun_prop) (by unfold act; fun_prop)]
  congr 1
  funext z
  simp only [Function.comp, AffineAux.act_add, AffineAux.act_act_inv hS, ← AffineAux.act_mul,
    AffineAux.mul_inv_cancel_left hS]
  abel

/-- The objective is invariant. -/
theorem objective_pull (hS : IsUnit S.det) (hV : ContDiff ℝ 2 V) {a : Param d} (ha : a.2.PosDef) :
    objective (pullV V S b) (pullA S b a) = objective V a := by
  have : IsProbabilityMeasure (law (pullA S b a)) := by unfold law; infer_instance
  have : SigmaFinite (target (pullV V S b)) := by unfold target; infer_instance
  rw [objective, objective, ← AffineAux.klDiv_map_equiv (AffineAux.phi hS b),
    AffineAux.target_pull hS hV.continuous.measurable, AffineAux.coe_phi, law_pullA hS ha]

theorem score_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    score (pullV V S b) (pullA S b a) = act Sᵀ (score V a) := by
  let L : Vec d ≃L[ℝ] Vec d := ContinuousLinearEquiv.equivOfInverse
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Sᵀ) (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ᵀ)
    (fun v => by
      change act S⁻¹ᵀ (act Sᵀ v) = v
      rw [← AffineAux.act_mul, AffineAux.invT_mul hS, AffineAux.act_one])
    (fun v => by
      change act Sᵀ (act S⁻¹ᵀ v) = v
      rw [← AffineAux.act_mul, AffineAux.mul_invT hS, AffineAux.act_one])
  rw [score, score, AffineAux.act_neg, ← law_pullA (b := b) hS ha, ← AffineAux.coe_phi hS,
    integral_map_equiv]
  simp only [gradient_pullV hV.contDiff, AffineAux.phi_apply]
  exact congrArg _ (L.integral_comp_comm _)

theorem meanHess_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) :
    meanHess (pullV V S b) (pullA S b a) = Sᵀ * meanHess V a * S := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  have hint : ∀ k l, Integrable (fun θ => hess V θ k l) (law a) := fun k l =>
    Integrable.of_bound (h.hess_entry_continuous k l).aestronglyMeasurable β
      (.of_forall fun θ => h.hess_entry_bound θ k l)
  ext i j
  have h1 : meanHess (pullV V S b) (pullA S b a) i j =
      ∫ θ, (Sᵀ * hess V θ * S) i j ∂law a := by
    rw [← law_pullA (b := b) hS ha, ← AffineAux.coe_phi hS, integral_map_equiv]
    simp only [meanHess, Matrix.of_apply, hess_pullV hV.contDiff, AffineAux.phi_apply]
  rw [h1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, meanHess, Matrix.of_apply]
  rw [integral_finsetSum _ fun l _ =>
    (integrable_finsetSum _ fun k _ => (hint k l).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_finsetSum _ fun k _ => (hint k l).const_mul _]
  simp only [integral_const_mul]

/-- The Fisher–Rao metric is invariant. -/
theorem metricSq_pull (hS : IsUnit S.det) {a : Param d} (ha : a.2.PosDef) (u : Vec d) {U : Mat d}
    (hU : U.IsSymm) :
    metricSq (pullA S b a) (act S⁻¹ u) (S⁻¹ * U * S⁻¹ᵀ) = metricSq a u U := by
  have ha' := (pullA_posDef (b := b) hS).2 ha
  have hU' : (S⁻¹ * U * S⁻¹ᵀ).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, mul_assoc]
  have hinv := AffineAux.pullA_inv (b := b) hS a
  rw [metricSq, metricSq, AffineAux.frobSq_conj ha' hU', AffineAux.frobSq_conj ha hU, hinv]
  congr 1
  · rw [← AffineAux.act_mul, AffineAux.mul_inv_cancel_right hS, AffineAux.act_mul,
      AffineAux.inner_act Sᵀ, Matrix.transpose_transpose, AffineAux.act_act_inv hS]
  · congr 1
    simp only [mul_assoc, AffineAux.mul_inv_cancel_left hS,
      AffineAux.invT_mul_cancel_left hS]
    rw [Matrix.trace_mul_comm]
    simp only [mul_assoc, AffineAux.invT_mul hS, mul_one]

theorem gradNormSq_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) : gradNormSq (pullV V S b) (pullA S b a) = gradNormSq V a := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have ha' := (pullA_posDef (b := b) hS).2 ha
  have hH := meanHess_isSymm h a
  have hH' : (Sᵀ * meanHess V a * S).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, mul_assoc]
  rw [gradNormSq, gradNormSq, score_pull hS hV ha, meanHess_pull hS hV ha,
    AffineAux.frobSq_one_sub ha' hH', AffineAux.frobSq_one_sub ha hH]
  congr 1
  · rw [← AffineAux.inner_act, ← AffineAux.act_mul, ← AffineAux.act_mul]
    simp only [pullA, mul_assoc, AffineAux.mul_inv_cancel_left hS, AffineAux.invT_mul hS, mul_one]
  · congr 1
    rw [show 1 - (pullA S b a).2 * (Sᵀ * meanHess V a * S) = S⁻¹ * (1 - a.2 * meanHess V a) * S by
      simp only [pullA, mul_sub, sub_mul, mul_one, mul_assoc, AffineAux.invT_mul_cancel_left hS,
        AffineAux.inv_mul hS]]
    simp only [mul_assoc, AffineAux.mul_inv_cancel_left hS]
    rw [Matrix.trace_mul_comm]
    simp only [mul_assoc, AffineAux.mul_inv hS, mul_one]

theorem riemStep_pull (hS : IsUnit S.det) {a : Param d} (ha : a.2.PosDef) (τ : ℝ) (g : Vec d)
    {H : Mat d} (hH : H.IsSymm) :
    riemStep τ (act Sᵀ g) (Sᵀ * H * S) (pullA S b a) = pullA S b (riemStep τ g H a) := by
  have ha' := (pullA_posDef (b := b) hS).2 ha
  refine Prod.ext ?_ ?_
  · simp only [riemStep, pullA, AffineAux.act_add, AffineAux.act_sub, AffineAux.act_smul,
      ← AffineAux.act_mul, mul_assoc, AffineAux.invT_mul hS, mul_one]
    abel
  · simp only [riemStep]
    rw [AffineAux.sqrt_exp_sqrt ha', pullA, pullA, AffineAux.sqrt_exp_sqrt ha,
      show τ • (1 - S⁻¹ * a.2 * S⁻¹ᵀ * (Sᵀ * H * S)) = S⁻¹ * (τ • (1 - a.2 * H)) * S by
        simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, mul_assoc,
          AffineAux.invT_mul_cancel_left hS, AffineAux.inv_mul hS],
      Matrix.exp_conj' _ _ ((Matrix.isUnit_iff_isUnit_det _).2 hS)]
    simp only [mul_assoc, AffineAux.mul_inv_cancel_left hS]

theorem bregStep_pull (hS : IsUnit S.det) {a : Param d} (ha : a.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (g : Vec d) {H : Mat d} (hH : 0 ≤ H) :
    bregStep τ (act Sᵀ g) (Sᵀ * H * S) (pullA S b a) = pullA S b (bregStep τ g H a) := by
  refine Prod.ext ?_ ?_
  · simp only [bregStep, pullA, AffineAux.act_add, AffineAux.act_sub, AffineAux.act_smul,
      ← AffineAux.act_mul, mul_assoc, AffineAux.invT_mul hS, mul_one]
    abel
  · simp only [bregStep]
    rw [AffineAux.pullA_inv hS,
      show Sᵀ * a.2⁻¹ * S + τ • (Sᵀ * H * S) = Sᵀ * (a.2⁻¹ + τ • H) * S by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc],
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
    simp only [pullA, mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem isOptimal_pull (hS : IsUnit S.det) (hV : ContDiff ℝ 2 V) {a : Param d}
    (ha : IsOptimal V a) : IsOptimal (pullV V S b) (pullA S b a) := by
  refine ⟨(pullA_posDef hS).2 ha.posDef, fun c hc => ?_⟩
  obtain ⟨c, rfl⟩ := pullA_surjective (b := b) hS c
  have hc' := (pullA_posDef hS).1 hc
  rw [objective_pull hS hV ha.posDef, objective_pull hS hV hc']
  exact ha.le c hc'

theorem gap_pull (hS : IsUnit S.det) (hV : ContDiff ℝ 2 V) {opt a : Param d} (ho : opt.2.PosDef)
    (ha : a.2.PosDef) : gap (pullV V S b) (pullA S b opt) (pullA S b a) = gap V opt a := by
  rw [gap, gap, objective_pull hS hV ho, objective_pull hS hV ha]

/-- Every Riemannian iterate stays in `𝒜`, and the iteration commutes with affine maps. -/
theorem riemUpdate_iterate_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) (τ : ℝ) (n : ℕ) :
    ((riemUpdate V τ)^[n] a).2.PosDef ∧
      (riemUpdate (pullV V S b) τ)^[n] (pullA S b a) = pullA S b ((riemUpdate V τ)^[n] a) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  induction n with
  | zero => exact ⟨ha, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h2]
    generalize (riemUpdate V τ)^[n] a = c at h1
    have hs := meanHess_isSymm h c
    exact ⟨riemStep_posDef h1 hs, by
      rw [riemUpdate, riemUpdate, score_pull hS hV h1, meanHess_pull hS hV h1,
        riemStep_pull hS h1 τ _ hs]⟩

/-- Every Bregman iterate stays in `𝒜`, and the iteration commutes with affine maps. -/
theorem bregUpdate_iterate_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ((bregUpdate V τ)^[n] a).2.PosDef ∧
      (bregUpdate (pullV V S b) τ)^[n] (pullA S b a) = pullA S b ((bregUpdate V τ)^[n] a) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  induction n with
  | zero => exact ⟨ha, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h2]
    generalize (bregUpdate V τ)^[n] a = c at h1
    have hs : 0 ≤ meanHess V c :=
      (smul_nonneg h.pos.le zero_le_one).trans (meanHess_bounds h c).1
    exact ⟨(bregStep_inv h1 hs hτ).1, by
      rw [bregUpdate, bregUpdate, score_pull hS hV h1, meanHess_pull hS hV h1,
        bregStep_pull hS h1 hτ _ hs]⟩

theorem lambdaMinRel_pull (hS : IsUnit S.det) (Cstar C : Mat d) :
    lambdaMinRel (S⁻¹ * Cstar * S⁻¹ᵀ) (S⁻¹ * C * S⁻¹ᵀ) = lambdaMinRel Cstar C := by
  simp only [lambdaMinRel, AffineAux.smul_conj, AffineAux.conj_le_iff hS]

theorem lambdaMaxRel_pull (hS : IsUnit S.det) (Cstar C : Mat d) :
    lambdaMaxRel (S⁻¹ * Cstar * S⁻¹ᵀ) (S⁻¹ * C * S⁻¹ᵀ) = lambdaMaxRel Cstar C := by
  simp only [lambdaMaxRel, AffineAux.smul_conj, AffineAux.conj_le_iff hS]

/-- The inverse-Hessian initialization transforms as a covariance. -/
theorem hess_inv_pull (hS : IsUnit S.det) (hV : ContDiff ℝ 2 V) (x : Vec d) :
    S⁻¹ * (hess V x)⁻¹ * S⁻¹ᵀ = (hess (pullV V S b) (act S⁻¹ (x - b)))⁻¹ := by
  rw [hess_pullV hV, AffineAux.act_act_inv hS, add_sub_cancel, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, mul_assoc]

/-- The flow commutes with affine maps. -/
theorem isFlow_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : ℝ → Param d}
    (h : IsFlow V a) : IsFlow (pullV V S b) fun t => pullA S b (a t) := by
  refine ⟨fun t ht => (pullA_posDef hS).2 (h.posDef t ht), fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ : Vec d →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivWithinAt
      t ((h.mean t ht).sub_const b)
    refine h1.congr_deriv ?_
    rw [score_pull hS hV (h.posDef t ht)]
    change act S⁻¹ (act _ _) = _
    simp only [pullA, ← AffineAux.act_mul, mul_assoc, AffineAux.invT_mul hS, mul_one]
  · have h1 := AffineAux.hasDerivWithinAt_conj S⁻¹ S⁻¹ᵀ (h.cov t ht)
    have h2 : (pullA S b (a t)).2 - (pullA S b (a t)).2 *
        meanHess (pullV V S b) (pullA S b (a t)) * (pullA S b (a t)).2 =
        S⁻¹ * ((a t).2 - (a t).2 * meanHess V (a t) * (a t).2) * S⁻¹ᵀ := by
      rw [meanHess_pull hS hV (h.posDef t ht)]
      simp only [pullA, mul_sub, sub_mul, mul_assoc, AffineAux.invT_mul_cancel_left hS,
        AffineAux.mul_inv_cancel_left hS]
    rw [h2]
    exact h1

end FisherRaoGVI
