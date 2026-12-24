module

public import FisherRaoGVI.LocalSpectral
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

/-! # Lemma D.4: variation of the objective Hessian -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- The objective as a function of the displacement `ξ = a - a⋆`. -/
noncomputable def objT (V : Vec d → ℝ) (ξ : Tan d) : ℝ := objective V ξ.param


namespace HessianVariationAux

open Filter
open scoped Topology

/-! ### Matrix–vector algebra -/

theorem act_apply (M : Mat d) (v : Vec d) (i : Fin d) : act M v i = ∑ j, M i j * v j := rfl
theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by simp [act]
theorem act_one (v : Vec d) : act (1 : Mat d) v = v := by simp [act]
theorem act_add (A : Mat d) (v w : Vec d) : act A (v + w) = act A v + act A w := by simp [act]
theorem act_sub (A : Mat d) (v w : Vec d) : act A (v - w) = act A v - act A w := by simp [act]
theorem act_neg (A : Mat d) (v : Vec d) : act A (-v) = -act A v := by simp [act]
theorem act_smul (A : Mat d) (c : ℝ) (v : Vec d) : act A (c • v) = c • act A v := by simp [act]
theorem add_act (A B : Mat d) (v : Vec d) : act (A + B) v = act A v + act B v := by simp [act]
theorem neg_act (A : Mat d) (v : Vec d) : act (-A) v = -act A v := by simp [act]
theorem smul_act (c : ℝ) (A : Mat d) (v : Vec d) : act (c • A) v = c • act A v := by simp [act]
theorem act_continuous (A : Mat d) : Continuous (act A) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
theorem inner_act (A : Mat d) (u v : Vec d) : inner ℝ u (act A v) = inner ℝ (act Aᵀ u) v := by
  rw [real_inner_comm v]
  simp only [act, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

theorem inner_eq_sum (u v : Vec d) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_act_sum (A : Mat d) (u v : Vec d) :
    inner ℝ u (act A v) = ∑ i, ∑ j, u i * A i j * v j := by
  simp only [inner_eq_sum, act_apply, Finset.mul_sum, mul_assoc]

theorem trace_mul_sum (A B : Mat d) : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
  simp [Matrix.trace, Matrix.mul_apply]

/-! ### The exponential family of Gaussian densities -/

/-- The sufficient statistic `(x, -x xᵀ)`. -/
noncomputable def gens (x : Vec d) : Tan d := Tan.mk x (-Matrix.vecMulVec x.ofLp x.ofLp)

theorem gens_mat (x : Vec d) : (gens x).mat = -Matrix.vecMulVec x.ofLp x.ofLp :=
  Tan.mat_mk (by rw [Matrix.transpose_neg, Matrix.transpose_vecMulVec])

theorem inner_gens (x : Vec d) (ζ : Tan d) :
    inner ℝ (gens x) ζ = inner ℝ x ζ.vec - inner ℝ x (act ζ.mat x) / 2 := by
  rw [Tan.inner_def, gens_mat, gens, Tan.vec_mk, inner_act_sum, trace_mul_sum, Finset.sum_comm]
  simp only [Matrix.neg_apply, Matrix.vecMulVec_apply]
  have : ∑ y, ∑ x_1, -(x.ofLp x_1 * x.ofLp y) * ζ.mat y x_1 =
      -∑ i, ∑ j, x i * ζ.mat i j * x j := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

theorem norm_gens_le (x : Vec d) : ‖gens x‖ ≤ (1 + ‖x‖) ^ 2 := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h : frobSq (gens x).mat = ‖x‖ ^ 4 := by
    rw [gens_mat, show ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_mul_sum]
    simp [frobSq, Matrix.vecMulVec_apply, mul_pow]
  rw [Tan.norm_sq, h]
  have := norm_nonneg x
  change ‖x‖ ^ 2 + _ ≤ _
  nlinarith [pow_nonneg this 3, pow_nonneg this 4, pow_nonneg this 2]

/-- `Tan.mk` as a linear map. -/
noncomputable def mkLin (d : ℕ) : Param d →ₗ[ℝ] Tan d where
  toFun a := Tan.mk a.1 a.2
  map_add' a b := Tan.ext rfl (by
    change (2⁻¹ : ℝ) • (a.2 + b.2 + (a.2 + b.2)ᵀ) = (2⁻¹ : ℝ) • (a.2 + a.2ᵀ) + (2⁻¹ : ℝ) • (b.2 + b.2ᵀ)
    rw [Matrix.transpose_add]; module)
  map_smul' c a := Tan.ext rfl (by
    change (2⁻¹ : ℝ) • (c • a.2 + (c • a.2)ᵀ) = c • (2⁻¹ : ℝ) • (a.2 + a.2ᵀ)
    rw [Matrix.transpose_smul]; module)

theorem mk_continuous : Continuous fun a : Param d => Tan.mk a.1 a.2 :=
  LinearMap.continuous_of_finiteDimensional (mkLin d)

theorem gens_continuous : Continuous (gens : Vec d → Tan d) := by
  refine mk_continuous.comp (continuous_id.prodMk ?_)
  exact continuous_matrix fun i j => by
    simp only [Matrix.neg_apply, Matrix.vecMulVec_apply]; fun_prop

theorem exists_lower {C : Mat d} (h : C.PosDef) : ∃ c : ℝ, 0 < c ∧ c • (1 : Mat d) ≤ C := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag (posDef_isSymm h)
  have h0 (i : Fin d) : 0 < w i := by
    have h3 : Function.Injective U.mulVec := Function.LeftInverse.injective (g := Uᵀ.mulVec)
      fun v => by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have h4 := h.conjTranspose_mul_mul_same h3
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, show Uᵀ * (U * Matrix.diagonal w * Uᵀ) * U =
      (Uᵀ * U) * Matrix.diagonal w * (Uᵀ * U) by simp only [Matrix.mul_assoc], h2, Matrix.one_mul,
      Matrix.mul_one, Matrix.posDef_diagonal_iff] at h4
    exact h4 i
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · exact ⟨1, one_pos, (smul_one_le_diag_iff h1 h2).2 fun i => (hd.false i).elim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min w
    exact ⟨w i, h0 i, (smul_one_le_diag_iff h1 h2).2 hi⟩

/-- Continuous functions of polynomial growth. -/
structure PG (f : Vec d → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ (A : ℝ) (n : ℕ), 0 ≤ A ∧ ∀ x, |f x| ≤ A * (1 + ‖x‖) ^ n

/-- The unnormalized Gaussian density with natural parameter `ζ = (C⁻¹ m, C⁻¹)`. -/
noncomputable def expo (ζ : Tan d) (x : Vec d) : ℝ := Real.exp (inner ℝ (gens x) ζ)

theorem expo_pos (ζ : Tan d) (x : Vec d) : 0 < expo ζ x := Real.exp_pos _

theorem expo_continuous (ζ : Tan d) : Continuous (expo ζ) :=
  (gens_continuous.inner continuous_const).rexp

theorem expo_dom {ζ₀ : Tan d} (h : ζ₀.mat.PosDef) :
    ∃ c δ K : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ζ ∈ Metric.ball ζ₀ δ, ∀ x : Vec d,
      expo ζ x ≤ Real.exp (K - c * ‖x‖ ^ 2) := by
  obtain ⟨p, hp, h1⟩ := exists_lower h
  rw [smul_one_le_iff (posDef_isSymm h)] at h1
  refine ⟨p / 8, p / 16, ‖ζ₀.vec‖ ^ 2 / p + p / 8, by positivity, by positivity, fun ζ hζ x => ?_⟩
  refine Real.exp_le_exp.2 ?_
  have h2 : inner ℝ (gens x) ζ = inner ℝ (gens x) ζ₀ + inner ℝ (gens x) (ζ - ζ₀) := by
    rw [← inner_add_right]; congr 1; abel
  have h3 : inner ℝ (gens x) (ζ - ζ₀) ≤ (1 + ‖x‖) ^ 2 * (p / 16) :=
    (real_inner_le_norm _ _).trans (mul_le_mul (norm_gens_le x)
      (mem_ball_iff_norm.1 hζ).le (norm_nonneg _) (by positivity))
  have h4 := real_inner_le_norm x ζ₀.vec
  have h5 : ‖x‖ * ‖ζ₀.vec‖ ≤ ‖ζ₀.vec‖ ^ 2 / p + p / 4 * ‖x‖ ^ 2 := by
    have : ‖ζ₀.vec‖ ^ 2 / p + p / 4 * ‖x‖ ^ 2 - ‖x‖ * ‖ζ₀.vec‖ =
      (‖ζ₀.vec‖ - p / 2 * ‖x‖) ^ 2 / p := by field_simp; ring
    have h6 : 0 ≤ (‖ζ₀.vec‖ - p / 2 * ‖x‖) ^ 2 / p := by positivity
    linarith
  rw [h2, inner_gens]
  nlinarith [h1 x, mul_nonneg hp.le (sq_nonneg (‖x‖ - 1))]

theorem integrable_poly_exp {c : ℝ} (hc : 0 < c) (K : ℝ) (n : ℕ) :
    Integrable fun x : Vec d => (1 + ‖x‖) ^ n * Real.exp (K - c * ‖x‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec d) (b := ((c / 2 : ℝ) : ℂ))
    (by simpa using hc) 0 0).re
  have h' : Integrable fun x : Vec d => Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
    refine h.congr (.of_forall fun x => ?_)
    simp only [zero_mul, add_zero]
    rw [show (-((c / 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-(c / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    exact Complex.ofReal_re _
  refine (h'.const_mul (n.factorial * Real.exp (1 + 1 / (2 * c) + K))).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h1
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm, ← Real.exp_add, mul_comm (_ : ℝ) (n.factorial : ℝ), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 : c / 2 * ‖x‖ ^ 2 + 1 / (2 * c) - ‖x‖ = (c * ‖x‖ - 1) ^ 2 / (2 * c) := by
    field_simp; ring
  have h3 : 0 ≤ (c * ‖x‖ - 1) ^ 2 / (2 * c) := by positivity
  linarith

theorem PG.integrable {f : Vec d → ℝ} (hf : PG f) {ζ : Tan d} (h : ζ.mat.PosDef) :
    Integrable fun x => f x * expo ζ x := by
  obtain ⟨A, n, hA, hb⟩ := hf.bound
  obtain ⟨c, δ, K, hc, hδ, he⟩ := expo_dom h
  refine ((integrable_poly_exp hc K n).const_mul A).mono'
    (hf.cont.mul (expo_continuous ζ)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (expo_pos ζ x).le, ← mul_assoc]
  exact mul_le_mul (hb x) (he ζ (Metric.mem_ball_self hδ) x) (expo_pos ζ x).le (by positivity)

/-- Differentiation under the integral sign, for a weight and a natural parameter depending on `e`. -/
theorem dui {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Vec d → ℝ}
    {F' : E → Vec d → E →L[ℝ] ℝ} {ζ : E → Tan d} {ζ' : E → E →L[ℝ] Tan d} {e₀ : E} {A : ℝ} {n : ℕ}
    (hP : (ζ e₀).mat.PosDef) (hA : 0 ≤ A)
    (hζ : ∀ᶠ e in 𝓝 e₀, HasFDerivAt ζ (ζ' e) e ∧ ‖ζ' e‖ ≤ A)
    (hF : ∀ᶠ e in 𝓝 e₀, ∀ x, HasFDerivAt (fun e => F e x) (F' e x) e ∧
      |F e x| ≤ A * (1 + ‖x‖) ^ n ∧ ‖F' e x‖ ≤ A * (1 + ‖x‖) ^ n)
    (hm : ∀ᶠ e in 𝓝 e₀, AEStronglyMeasurable (F e))
    (hm' : AEStronglyMeasurable (F' e₀)) :
    Integrable (fun x => expo (ζ e₀) x • (F' e₀ x + F e₀ x • (innerSL ℝ (gens x)).comp (ζ' e₀))) ∧
    HasFDerivAt (fun e => ∫ x, F e x * expo (ζ e) x)
      (∫ x, expo (ζ e₀) x • (F' e₀ x + F e₀ x • (innerSL ℝ (gens x)).comp (ζ' e₀))) e₀ := by
  obtain ⟨c, δ, K, hc, hδ, he⟩ := expo_dom hP
  have hball : ∀ᶠ e in 𝓝 e₀, ζ e ∈ Metric.ball (ζ e₀) δ :=
    hζ.self_of_nhds.1.continuousAt (Metric.ball_mem_nhds _ hδ)
  have hs := (hζ.and hF).and hball
  have h0 := hs.self_of_nhds
  have hb := (integrable_poly_exp (d := d) hc K (n + 2)).const_mul (A + A ^ 2)
  have hms : AEStronglyMeasurable
      (fun x => expo (ζ e₀) x • (F' e₀ x + F e₀ x • (innerSL ℝ (gens x)).comp (ζ' e₀))) := by
    refine (expo_continuous _).aestronglyMeasurable.smul (hm'.add (hm.self_of_nhds.smul ?_))
    exact (Continuous.clm_comp (by have := gens_continuous (d := d); fun_prop)
      continuous_const).aestronglyMeasurable
  have hbd : ∀ x : Vec d, ∀ e, ((HasFDerivAt ζ (ζ' e) e ∧ ‖ζ' e‖ ≤ A) ∧
      ∀ x, HasFDerivAt (fun e => F e x) (F' e x) e ∧
        |F e x| ≤ A * (1 + ‖x‖) ^ n ∧ ‖F' e x‖ ≤ A * (1 + ‖x‖) ^ n) ∧
          ζ e ∈ Metric.ball (ζ e₀) δ →
      ‖expo (ζ e) x • (F' e x + F e x • (innerSL ℝ (gens x)).comp (ζ' e))‖ ≤
        (A + A ^ 2) * ((1 + ‖x‖) ^ (n + 2) * Real.exp (K - c * ‖x‖ ^ 2)) := fun x e hx => by
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hx
    obtain ⟨-, h4, h5⟩ := h2 x
    have h6 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [norm_smul, Real.norm_of_nonneg (expo_pos _ x).le, mul_comm, ← mul_assoc]
    refine mul_le_mul ?_ (he _ h3 x) (expo_pos _ x).le (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul]
    refine add_le_add (h5.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h6 (by omega)) hA
    · calc |F e x| * ‖(innerSL ℝ (gens x)).comp (ζ' e)‖
          ≤ (A * (1 + ‖x‖) ^ n) * ((1 + ‖x‖) ^ 2 * A) := by
            refine mul_le_mul h4 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
              (by positivity)
            rw [innerSL_apply_norm]
            exact mul_le_mul (norm_gens_le x) h1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine ⟨hb.mono' hms (.of_forall fun x => hbd x e₀ h0),
    hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun e x => expo (ζ e) x • (F' e x + F e x • (innerSL ℝ (gens x)).comp (ζ' e)))
    hs ?_ ?_ hms (.of_forall hbd) hb ?_⟩
  · filter_upwards [hm] with e h using h.mul (expo_continuous _).aestronglyMeasurable
  · refine ((integrable_poly_exp hc K n).const_mul A).mono'
      (hm.self_of_nhds.mul (expo_continuous _).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (expo_pos _ x).le, ← mul_assoc]
    exact mul_le_mul (h0.1.2 x).2.1 (he _ h0.2 x) (expo_pos _ x).le (by positivity)
  · refine .of_forall fun x e hx => ?_
    obtain ⟨⟨⟨h1, -⟩, h2⟩, -⟩ := hx
    have h3 : HasFDerivAt (fun e => expo (ζ e) x)
        (expo (ζ e) x • (innerSL ℝ (gens x)).comp (ζ' e)) e :=
      ((innerSL ℝ (gens x)).hasFDerivAt.comp e h1).exp
    refine ((h2 x).1.mul h3).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-! ### Natural parameters and the Gaussian law -/

/-- The precision `P = C⁻¹`. -/
noncomputable def prec (ξ : Tan d) : Mat d := ξ.param.2⁻¹

/-- The whitened displacement `y = P (x - m)`. -/
noncomputable def ys (ξ : Tan d) (x : Vec d) : Vec d := act (prec ξ) (x - ξ.vec)

/-- The natural parameter `(P m, P)` of `N(m, C)`. -/
noncomputable def nat (ξ : Tan d) : Tan d := Tan.mk (act (prec ξ) ξ.vec) (prec ξ)

theorem param_symm (ξ : Tan d) : ξ.param.2ᵀ = ξ.param.2 := by
  change (1 + ξ.mat)ᵀ = 1 + ξ.mat
  rw [Matrix.transpose_add, Matrix.transpose_one, ξ.mat_transpose]

theorem prec_symm (ξ : Tan d) : (prec ξ)ᵀ = prec ξ := by
  rw [prec, Matrix.transpose_nonsing_inv, param_symm]

theorem nat_mat (ξ : Tan d) : (nat ξ).mat = prec ξ := Tan.mat_mk (prec_symm ξ)
theorem nat_vec (ξ : Tan d) : (nat ξ).vec = act (prec ξ) ξ.vec := rfl

theorem inner_symm {M : Mat d} (hM : Mᵀ = M) (u v : Vec d) :
    inner ℝ u (act M v) = inner ℝ v (act M u) := by
  rw [inner_act, hM, real_inner_comm]

theorem inner_gens_nat (ξ : Tan d) (x : Vec d) : inner ℝ (gens x) (nat ξ) =
    inner ℝ ξ.vec (act (prec ξ) ξ.vec) / 2 - inner ℝ (x - ξ.vec) (ys ξ x) / 2 := by
  rw [inner_gens, nat_mat, nat_vec, ys]
  simp only [act_sub, inner_sub_left, inner_sub_right]
  rw [inner_symm (prec_symm ξ) ξ.vec x]; ring

/-- The normalizing constant of the standard Gaussian. -/
noncomputable def Z0 (d : ℕ) : ℝ := ∫ v : Vec d, Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)

theorem integrable_gauss : Integrable fun v : Vec d => Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have := integrable_poly_exp (d := d) (c := 1 / 2) (by norm_num) 0 0
  simpa using this

theorem Z0_pos : 0 < Z0 d := integral_exp_pos integrable_gauss

theorem stdG_density : stdG d =
    volume.withDensity fun z => ENNReal.ofReal ((Z0 d)⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
  have hi := integrable_gauss (d := d)
  have hZpos := Z0_pos (d := d)
  have : IsFiniteMeasure (volume.withDensity fun z : Vec d =>
      ENNReal.ofReal ((Z0 d)⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) :=
    isFiniteMeasure_withDensity_ofReal (hi.const_mul _).2
  apply Measure.ext_of_charFun
  ext t
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num)
  have hZ' : (Z0 d : ℂ) = ∫ v : Vec d, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := by
    rw [Z0, ← integral_complex_ofReal]; congr 1; ext v; push_cast; rfl
  rw [← h0, ← hZ'] at h1
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h2 : ∀ x : Vec d, (ENNReal.ofReal ((Z0 d)⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))).toReal •
      Complex.exp (inner ℝ x t * Complex.I) =
      (Z0 d : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * inner ℝ t x) := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), Complex.exp_add, real_inner_comm, Complex.real_smul,
      mul_comm Complex.I]
    push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
  congr 1
  rw [Complex.I_sq]; ring

theorem sqrt_facts {C : Mat d} (hC : C.PosDef) : ∃ R : Mat d, R = CFC.sqrt C ∧ Rᵀ = R ∧ R * R = C ∧
    0 < R.det ∧ R * C⁻¹ * R = 1 := by
  have h1 := sqrt_mul_sqrt hC
  have h2 := (sqrt_posDef hC).det_pos
  refine ⟨_, rfl, posDef_isSymm (sqrt_posDef hC), h1, h2, ?_⟩
  generalize CFC.sqrt C = R at *
  subst h1
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2.ne'.isUnit,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ h2.ne'.isUnit]

/-- Integrals against the Gaussian law, written with the exponential density. -/
theorem integral_expo {ξ : Tan d} (hξ : ξ.param.2.PosDef) (g : Vec d → ℝ) :
    ∫ x, g x * expo (nat ξ) x = (√ξ.param.2.det * Real.exp (inner ℝ ξ.vec (act (prec ξ) ξ.vec) / 2)
      * Z0 d) * ∫ x, g x ∂law ξ.param := by
  obtain ⟨R, hR, hRs, hRR, hdet, hRP⟩ := sqrt_facts hξ
  set T : Vec d → Vec d := fun z => ξ.vec + act R z with hT
  have hTc : Continuous T := continuous_const.add (act_continuous R)
  have hTi : Function.Injective T := fun a b hab => by
    have h1 : act R a = act R b := add_left_cancel hab
    have h2 := congrArg (act R⁻¹) h1
    rwa [← act_mul, ← act_mul, Matrix.nonsing_inv_mul _ hdet.ne'.isUnit, act_one, act_one] at h2
  have hTe : MeasurableEmbedding T := hTc.measurableEmbedding hTi
  have hlaw : law ξ.param = (stdG d).map T := by rw [hT, hR]; rfl
  have hvol : volume.map T = ENNReal.ofReal |R.det⁻¹| • volume := by
    have hd : LinearMap.det (Matrix.toEuclideanLin R) = R.det := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    have h1 : volume.map (fun z : Vec d => act R z) = ENNReal.ofReal |R.det⁻¹| • volume := by
      have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec d))
        (f := Matrix.toEuclideanLin R) (by rw [hd]; exact hdet.ne')
      rw [hd] at this
      exact this
    rw [show T = (fun x => ξ.vec + x) ∘ (fun z => act R z) from rfl,
      ← Measure.map_map (measurable_const_add _) (act_continuous R).measurable, h1,
      Measure.map_smul, map_add_left_eq_self]
  have h1 : ∫ z, g (T z) * expo (nat ξ) (T z) = R.det⁻¹ * ∫ x, g x * expo (nat ξ) x := by
    rw [← hTe.integral_map (fun x => g x * expo (nat ξ) x), hvol, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hdet), smul_eq_mul]
  have h2 (z : Vec d) : expo (nat ξ) (T z) =
      Real.exp (inner ℝ ξ.vec (act (prec ξ) ξ.vec) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    rw [expo, inner_gens_nat, ← Real.exp_add]
    congr 1
    have h : inner ℝ (act R z) (act (prec ξ) (act R z)) = ‖z‖ ^ 2 := by
      rw [real_inner_comm, inner_symm hRs, ← act_mul, ← act_mul, prec, hRP, act_one,
        real_inner_self_eq_norm_sq]
    rw [ys, hT, add_sub_cancel_left, h]
    ring
  have h3 : ∫ x, g x ∂law ξ.param = (Z0 d)⁻¹ * ∫ z, g (T z) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    rw [hlaw, hTe.integral_map, stdG_density,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have := Z0_pos (d := d)
    simp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have h4 : ξ.param.2.det = R.det ^ 2 := by rw [← hRR, Matrix.det_mul, sq]
  simp_rw [h2] at h1
  have h5 : ∫ z, g (T z) * (Real.exp (inner ℝ ξ.vec (act (prec ξ) ξ.vec) / 2)
      * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) = Real.exp (inner ℝ ξ.vec (act (prec ξ) ξ.vec) / 2) *
      ∫ z, g (T z) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  rw [h5] at h1
  rw [h4, Real.sqrt_sq hdet.le, h3]
  have := (Z0_pos (d := d)).ne'
  field_simp at h1 ⊢
  linarith

/-! ### Calculus of polynomially growing functions -/

namespace PG

variable {f g : Vec d → ℝ}

theorem of_le (hc : Continuous f) {A : ℝ} {n : ℕ} (hb : ∀ x, |f x| ≤ A * (1 + ‖x‖) ^ n) : PG f :=
  ⟨hc, max A 0, n, le_max_right _ _, fun x => (hb x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

theorem const (c : ℝ) : PG fun _ : Vec d => c :=
  of_le (A := |c|) (n := 0) continuous_const fun x => by simp

theorem mul (hf : PG f) (hg : PG g) : PG fun x => f x * g x := by
  obtain ⟨A, n, hA, h1⟩ := hf.bound
  obtain ⟨B, m, hB, h2⟩ := hg.bound
  refine of_le (A := A * B) (n := n + m) (hf.cont.mul hg.cont) fun x => ?_
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 x) (h2 x) (abs_nonneg _) (by positivity)

theorem add (hf : PG f) (hg : PG g) : PG fun x => f x + g x := by
  obtain ⟨A, n, hA, h1⟩ := hf.bound
  obtain ⟨B, m, hB, h2⟩ := hg.bound
  refine of_le (A := A + B) (n := n + m) (hf.cont.add hg.cont) fun x => (abs_add_le _ _).trans ?_
  have h3 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [add_mul]
  exact add_le_add
    ((h1 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by omega)) hA))
    ((h2 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by omega)) hB))

theorem const_mul (c : ℝ) (hf : PG f) : PG fun x => c * f x := (const c).mul hf

theorem sub (hf : PG f) (hg : PG g) : PG fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} (hf : ∀ i, PG (f i)) :
    PG fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

end PG

theorem ys_continuous (ξ : Tan d) : Continuous (ys ξ) :=
  (act_continuous _).comp (continuous_id.sub continuous_const)

theorem PG.ys (ξ : Tan d) (i : Fin d) : PG fun x => ys ξ x i := by
  refine PG.of_le (A := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (prec ξ)‖ * (1 + ‖ξ.vec‖)) (n := 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ys_continuous ξ)) fun x => ?_
  refine (PiLp.norm_apply_le (HessianVariationAux.ys ξ x) i).trans ?_
  refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (prec ξ)).le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := norm_sub_le x ξ.vec
  nlinarith [norm_nonneg x, norm_nonneg ξ.vec]

/-- The score of the Gaussian family in the direction `η`. -/
noncomputable def qs (ξ η : Tan d) (x : Vec d) : ℝ :=
  inner ℝ η.vec (ys ξ x) + (inner ℝ (ys ξ x) (act η.mat (ys ξ x)) - (prec ξ * η.mat).trace) / 2

theorem qs_eq_sum (ξ η : Tan d) (x : Vec d) : qs ξ η x = ∑ i, η.vec i * ys ξ x i +
    2⁻¹ * (∑ i, ∑ j, η.mat i j * (ys ξ x i * ys ξ x j) - (prec ξ * η.mat).trace) := by
  have h : ∑ i, ∑ j, ys ξ x i * η.mat i j * ys ξ x j =
      ∑ i, ∑ j, η.mat i j * (ys ξ x i * ys ξ x j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [qs, inner_eq_sum, inner_act_sum, h, div_eq_inv_mul]

theorem PG.sum_ys (ξ : Tan d) (v : Vec d) : PG fun x => ∑ i, v i * HessianVariationAux.ys ξ x i :=
  PG.sum _ fun i => (PG.ys ξ i).const_mul _

theorem PG.sum_ys_mul (ξ : Tan d) (M : Mat d) : PG fun x =>
    ∑ i, ∑ j, M i j * (HessianVariationAux.ys ξ x i * HessianVariationAux.ys ξ x j) :=
  PG.sum _ fun i => PG.sum _ fun j => ((PG.ys ξ i).mul (PG.ys ξ j)).const_mul _

theorem PG.qs (ξ η : Tan d) : PG (qs ξ η) := by
  have h := (PG.sum_ys ξ η.vec).add
    (((PG.sum_ys_mul ξ η.mat).sub (PG.const (prec ξ * η.mat).trace)).const_mul 2⁻¹)
  rwa [show HessianVariationAux.qs ξ η = _ from funext (qs_eq_sum ξ η)]

instance (a : Param d) : IsProbabilityMeasure (law a) := by unfold law; infer_instance

theorem PG.integrable_law {f : Vec d → ℝ} (hf : PG f) (a : Param d) : Integrable f (law a) := by
  obtain ⟨A, n, hA, hb⟩ := hf.bound
  have : IsGaussian (law a) := by unfold law; infer_instance
  have h0 : MemLp (fun x : Vec d => ‖x‖) n (law a) := (IsGaussian.memLp_id (law a) n (by simp)).norm
  have h1 : MemLp (fun x : Vec d => 1 + ‖x‖) n (law a) := (memLp_const (1 : ℝ)).add h0
  have h2 : Integrable (fun x : Vec d => A * (1 + ‖x‖) ^ n) (law a) := by
    refine (h1.integrable_norm_pow'.const_mul A).congr (.of_forall fun x => ?_)
    simp only
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
  exact h2.mono' hf.cont.aestronglyMeasurable (.of_forall hb)

theorem norm_const_pos {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    0 < √ξ.param.2.det * Real.exp (inner ℝ ξ.vec (act (prec ξ) ξ.vec) / 2) * Z0 d := by
  have := hξ.det_pos
  have := Z0_pos (d := d)
  positivity

theorem prec_posDef {ξ : Tan d} (hξ : ξ.param.2.PosDef) : (nat ξ).mat.PosDef := by
  rw [nat_mat]; exact hξ.inv

theorem expo_hasLineDerivAt (ξ : Tan d) (x v : Vec d) :
    HasLineDerivAt ℝ (expo (nat ξ)) (-inner ℝ v (ys ξ x) * expo (nat ξ) x) x v := by
  have h (t : ℝ) : inner ℝ (gens (x + t • v)) (nat ξ) = inner ℝ (gens x) (nat ξ) -
      t * inner ℝ v (ys ξ x) - t ^ 2 * (inner ℝ v (act (prec ξ) v) / 2) := by
    rw [inner_gens_nat, inner_gens_nat, ys, ys, show x + t • v - ξ.vec = x - ξ.vec + t • v by abel,
      act_add, act_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [inner_symm (prec_symm ξ) (x - ξ.vec) v]; ring
  unfold HasLineDerivAt
  simp only [expo, h]
  have h1 : HasDerivAt (fun t : ℝ => inner ℝ (gens x) (nat ξ) -
      t * inner ℝ v (ys ξ x) - t ^ 2 * (inner ℝ v (act (prec ξ) v) / 2)) (-inner ℝ v (ys ξ x)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ v (ys ξ x))).const_sub
      (inner ℝ (gens x) (nat ξ))).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (inner ℝ v (act (prec ξ) v) / 2))
    refine this.congr_deriv ?_
    simp
  simpa [mul_comm] using h1.exp

/-- Gaussian integration by parts in the variable `y = P (x - m)`. -/
theorem stein_law {ξ : Tan d} (hξ : ξ.param.2.PosDef) {f f' : Vec d → ℝ} {v : Vec d} (hf : PG f)
    (hf' : PG f') (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x v) :
    ∫ x, f' x ∂law ξ.param = ∫ x, f x * inner ℝ v (ys ξ x) ∂law ξ.param := by
  have hy : PG fun x => inner ℝ v (ys ξ x) := by
    simp only [inner_eq_sum]
    exact PG.sum _ fun i => (PG.ys ξ i).const_mul _
  have hP := prec_posDef hξ
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f') (g := expo (nat ξ))
    (g' := fun x => -inner ℝ v (ys ξ x) * expo (nat ξ) x) (v := v)
    (hf'.integrable hP) (((hf.mul hy).integrable hP).neg.congr (.of_forall fun x => by
      simp only [Pi.neg_apply, ContinuousLinearMap.mul_apply']; ring)) (hf.integrable hP)
    (fun x _ => hd x) fun x _ => expo_hasLineDerivAt ξ x v
  simp only [ContinuousLinearMap.mul_apply'] at h
  have h1 : ∫ x, f x * (-inner ℝ v (ys ξ x) * expo (nat ξ) x) =
      -∫ x, (f x * inner ℝ v (ys ξ x)) * expo (nat ξ) x := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [h1, neg_inj, integral_expo hξ, integral_expo hξ] at h
  exact (mul_left_cancel₀ (norm_const_pos hξ).ne' h).symm

theorem ys_hasLineDerivAt (ξ : Tan d) (x v : Vec d) (i : Fin d) :
    HasLineDerivAt ℝ (fun x => ys ξ x i) (act (prec ξ) v i) x v := by
  have h (t : ℝ) : ys ξ (x + t • v) i = ys ξ x i + t * act (prec ξ) v i := by
    rw [ys, ys, show x + t • v - ξ.vec = x - ξ.vec + t • v by abel, act_add, act_smul]; rfl
  unfold HasLineDerivAt
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (act (prec ξ) v i)).const_add (ys ξ x i)

theorem act_single (M : Mat d) (i j : Fin d) : act M (EuclideanSpace.single j 1) i = M i j := by
  rw [act_apply]; simp

theorem inner_single (v : Vec d) (j : Fin d) : inner ℝ (EuclideanSpace.single j (1 : ℝ)) v = v j := by
  simp [EuclideanSpace.inner_single_left]

theorem integral_ys {ξ : Tan d} (hξ : ξ.param.2.PosDef) (i : Fin d) :
    ∫ x, ys ξ x i ∂law ξ.param = 0 := by
  have := stein_law hξ (f := fun _ => 1) (f' := fun _ => 0) (v := EuclideanSpace.single i 1)
    (PG.const 1) (PG.const 0) fun x => by
      simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  simpa [inner_single] using this.symm

theorem integral_ys_mul {ξ : Tan d} (hξ : ξ.param.2.PosDef) (i j : Fin d) :
    ∫ x, ys ξ x i * ys ξ x j ∂law ξ.param = prec ξ i j := by
  have := stein_law hξ (v := EuclideanSpace.single j 1)
    (PG.ys ξ i) (PG.const _) fun x => ys_hasLineDerivAt ξ x _ i
  simpa [inner_single, act_single] using this.symm

theorem integral_sum_ys {ξ : Tan d} (hξ : ξ.param.2.PosDef) (v : Vec d) :
    ∫ x, ∑ i, v i * ys ξ x i ∂law ξ.param = 0 := by
  rw [integral_finsetSum _ fun i _ => ((PG.ys ξ i).const_mul (v i)).integrable_law ξ.param]
  simp [integral_const_mul, integral_ys hξ]

theorem integral_sum_ys_mul {ξ : Tan d} (hξ : ξ.param.2.PosDef) (M : Mat d) :
    ∫ x, ∑ i, ∑ j, M i j * (ys ξ x i * ys ξ x j) ∂law ξ.param = ∑ i, ∑ j, M i j * prec ξ i j := by
  have h2 (i j : Fin d) := (((PG.ys ξ i).mul (PG.ys ξ j)).const_mul (M i j)).integrable_law ξ.param
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j]
  simp_rw [integral_const_mul, integral_ys_mul hξ]

theorem trace_prec_mul (ξ : Tan d) (M : Mat d) :
    (prec ξ * M).trace = ∑ i, ∑ j, M i j * prec ξ i j := by
  rw [Matrix.trace_mul_comm, trace_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show prec ξ j i = (prec ξ)ᵀ i j from rfl, prec_symm]

theorem integral_qs {ξ : Tan d} (hξ : ξ.param.2.PosDef) (η : Tan d) :
    ∫ x, qs ξ η x ∂law ξ.param = 0 := by
  have h1 := (PG.sum_ys ξ η.vec).integrable_law ξ.param
  have h2 := (PG.sum_ys_mul ξ η.mat).integrable_law ξ.param
  have h3 := (((PG.sum_ys_mul ξ η.mat).sub
    (PG.const (prec ξ * η.mat).trace)).const_mul 2⁻¹).integrable_law ξ.param
  simp_rw [qs_eq_sum]
  rw [integral_add h1 h3, integral_const_mul,
    integral_sub h2 (integrable_const _), integral_sum_ys hξ, integral_sum_ys_mul hξ, trace_prec_mul]
  simp

/-! ### The natural parameter as a function of the displacement -/

open scoped Matrix.Norms.L2Operator in
theorem prec_hasFDerivAt {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ContDiffAt ℝ 1 (prec : Tan d → Mat d) ξ ∧ ∃ L : Tan d →L[ℝ] Mat d,
      HasFDerivAt (prec : Tan d → Mat d) L ξ ∧ ∀ η, L η = -(prec ξ * η.mat * prec ξ) := by
  let M : Tan d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
    { toFun := Tan.mat, map_add' := Tan.mat_add, map_smul' := Tan.mat_smul }
  have hM (η : Tan d) : M η = η.mat := rfl
  obtain ⟨u, hu⟩ := hξ.isUnit
  have h0 : (prec : Tan d → Mat d) = Ring.inverse ∘ fun ξ => 1 + M ξ := by
    funext ξ; exact Matrix.nonsing_inv_eq_ringInverse _
  have h1 : HasFDerivAt (fun ξ : Tan d => 1 + M ξ) M ξ := M.hasFDerivAt.const_add 1
  have hu' : (u : Mat d) = 1 + M ξ := hu
  constructor
  · rw [h0]
    refine ContDiffAt.comp ξ ?_ (contDiffAt_const.add M.contDiff.contDiffAt)
    rw [← hu']; exact contDiffAt_ringInverse ℝ u
  · have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu'] at h2
    refine ⟨_, h0 ▸ h2.comp ξ h1, fun η => ?_⟩
    have h3 : (↑u⁻¹ : Mat d) = prec ξ := by rw [Matrix.coe_units_inv, hu]; rfl
    rw [h3]; rfl

open scoped Matrix.Norms.L2Operator in
theorem nat_hasFDerivAt {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ContDiffAt ℝ 1 (nat : Tan d → Tan d) ξ ∧ ∃ L : Tan d →L[ℝ] Tan d,
      HasFDerivAt (nat : Tan d → Tan d) L ξ ∧ ∀ η, L η =
        Tan.mk (act (prec ξ) η.vec - act (prec ξ * η.mat * prec ξ) ξ.vec)
          (-(prec ξ * η.mat * prec ξ)) := by
  let v : Tan d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
    { toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul }
  let T : Mat d →L[ℝ] Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => map_smul _ c A }
  let K : Param d →L[ℝ] Tan d := LinearMap.toContinuousLinearMap (mkLin d)
  obtain ⟨h1, L, h2, h3⟩ := prec_hasFDerivAt hξ
  have h0 : (nat : Tan d → Tan d) = K ∘ fun ξ => (T (prec ξ) (v ξ), prec ξ) := rfl
  constructor
  · rw [h0]
    exact K.contDiff.contDiffAt.comp ξ
      (((T.contDiff.contDiffAt.comp ξ h1).clm_apply v.contDiff.contDiffAt).prodMk h1)
  · have h4 := K.hasFDerivAt.comp ξ
      (((T.hasFDerivAt.comp ξ h2).clm_apply (v.hasFDerivAt (x := ξ))).prodMk h2)
    refine ⟨_, h0 ▸ h4, fun η => ?_⟩
    change Tan.mk (act (prec ξ) η.vec + act (L η) ξ.vec) (L η) = _
    rw [h3, neg_act, sub_eq_add_neg]

/-- The constant relating the score to the sufficient statistic. -/
noncomputable def cs (ξ η : Tan d) : ℝ := inner ℝ η.vec (act (prec ξ) ξ.vec) -
  inner ℝ ξ.vec (act (prec ξ * η.mat * prec ξ) ξ.vec) / 2 + (prec ξ * η.mat).trace / 2

theorem inner_gens_deriv (ξ η : Tan d) (x : Vec d) : inner ℝ (gens x)
    (Tan.mk (act (prec ξ) η.vec - act (prec ξ * η.mat * prec ξ) ξ.vec)
      (-(prec ξ * η.mat * prec ξ))) = qs ξ η x + cs ξ η := by
  have hs : (prec ξ * η.mat * prec ξ)ᵀ = prec ξ * η.mat * prec ξ := by
    simp only [Matrix.transpose_mul, prec_symm, η.mat_transpose, Matrix.mul_assoc]
  have h1 : inner ℝ (ys ξ x) (act η.mat (ys ξ x)) =
      inner ℝ (x - ξ.vec) (act (prec ξ * η.mat * prec ξ) (x - ξ.vec)) := by
    rw [ys, real_inner_comm, inner_symm (prec_symm ξ), act_mul, act_mul]
  rw [inner_gens, Tan.mat_mk (by rw [Matrix.transpose_neg, hs]), Tan.vec_mk, qs, cs, h1, ys]
  simp only [act_sub, neg_act, inner_sub_left, inner_sub_right, inner_neg_right]
  rw [inner_symm (prec_symm ξ) x η.vec, inner_symm hs ξ.vec x]; ring

theorem norm_act_sq_le (M : Mat d) (v : Vec d) : ‖act M v‖ ^ 2 ≤ frobSq M * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, frobSq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [act_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v.ofLp

theorem posDef_of_lower {M : Mat d} {c : ℝ} (hc : 0 < c) (h : c • (1 : Mat d) ≤ M) : M.PosDef := by
  have h1 := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul hc
  simpa using h1.add_posSemidef (Matrix.le_iff.1 h)

theorem frobSq_mat_le (ξ : Tan d) : frobSq ξ.mat ≤ 2 * ‖ξ‖ ^ 2 := by
  have := Tan.norm_sq ξ
  nlinarith [sq_nonneg ‖ξ.vec‖]

theorem posDef_eventually {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ∀ᶠ ξ' in 𝓝 ξ, ξ'.param.2.PosDef := by
  obtain ⟨c, hc, h⟩ := exists_lower hξ
  rw [smul_one_le_iff (param_symm ξ)] at h
  filter_upwards [Metric.ball_mem_nhds ξ (by positivity : 0 < c / 4)] with ξ' h'
  refine posDef_of_lower (half_pos hc) ((smul_one_le_iff (param_symm ξ')).2 fun v => ?_)
  have h1 : ξ'.param.2 = ξ.param.2 + (ξ' - ξ).mat := by
    change 1 + ξ'.mat = 1 + ξ.mat + (ξ'.mat - ξ.mat); abel
  have h2 := norm_act_sq_le (ξ' - ξ).mat v
  have h3 := frobSq_mat_le (ξ' - ξ)
  have h4 := mem_ball_iff_norm.1 h'
  have h5 : ‖act (ξ' - ξ).mat v‖ ≤ c / 2 * ‖v‖ := by
    refine (abs_le_of_sq_le_sq' (h2.trans ?_) (by positivity)).2
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right (h3.trans ?_) (sq_nonneg _)
    nlinarith [norm_nonneg (ξ' - ξ)]
  have h6 := (abs_le.1 (abs_real_inner_le_norm v (act (ξ' - ξ).mat v))).1
  have h7 := mul_le_mul_of_nonneg_left h5 (norm_nonneg v)
  rw [h1, add_act, inner_add_right]
  linarith [h v]

/-- Differentiation of Gaussian expectations: only the weight and the density are differentiated. -/
theorem expect_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : E → Tan d}
    {F : E → Vec d → ℝ} {F' : E → Vec d → E →L[ℝ] ℝ} {e₀ : E} {A : ℝ} {n : ℕ}
    (hP : (ξ e₀).param.2.PosDef) (hA : 0 ≤ A) (hξ : ContDiffAt ℝ 1 ξ e₀)
    (hF : ∀ᶠ e in 𝓝 e₀, ∀ x, HasFDerivAt (fun e => F e x) (F' e x) e ∧
      |F e x| ≤ A * (1 + ‖x‖) ^ n ∧ ‖F' e x‖ ≤ A * (1 + ‖x‖) ^ n)
    (hm : ∀ᶠ e in 𝓝 e₀, Continuous (F e)) (hm' : ∀ v, Continuous fun x => F' e₀ x v)
    (hm'' : AEStronglyMeasurable (F' e₀)) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun e => ∫ x, F e x ∂law (ξ e).param) L e₀ ∧ ∀ v, L v =
      ∫ x, (F' e₀ x v + F e₀ x * qs (ξ e₀) (fderiv ℝ ξ e₀ v) x) ∂law (ξ e₀).param := by
  obtain ⟨hn, N', hN, hN'⟩ := nat_hasFDerivAt hP
  have hζ : ContDiffAt ℝ 1 (fun e => nat (ξ e)) e₀ := hn.comp e₀ hξ
  have hζ' : ∀ v, fderiv ℝ (fun e => nat (ξ e)) e₀ v = N' (fderiv ℝ ξ e₀ v) := fun v => by
    have := (hN.comp e₀ (hξ.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] Tan d => L v) this
  set A' := max A (‖fderiv ℝ (fun e => nat (ξ e)) e₀‖ + 1) with hA'
  have hAA : A ≤ A' := le_max_left _ _
  have hA0 : 0 ≤ A' := hA.trans hAA
  have h1 : ∀ᶠ e in 𝓝 e₀, HasFDerivAt (fun e => nat (ξ e)) (fderiv ℝ (fun e => nat (ξ e)) e) e ∧
      ‖fderiv ℝ (fun e => nat (ξ e)) e‖ ≤ A' := by
    have h2 := hζ.eventually (by simp)
    have h3 := (hζ.fderiv_right (m := 0) (by simp)).continuousAt.norm
    filter_upwards [h2, h3.eventually_lt_const (lt_add_one _)] with e h4 h5
    exact ⟨(h4.differentiableAt one_ne_zero).hasFDerivAt, h5.le.trans (le_max_right _ _)⟩
  have h1A : 1 ≤ A' := by
    refine le_trans ?_ (le_max_right _ _); linarith [norm_nonneg (fderiv ℝ (fun e => nat (ξ e)) e₀)]
  have hP' := prec_posDef hP
  obtain ⟨i1, d1⟩ := dui (F := F) (F' := F') (ζ := fun e => nat (ξ e)) (n := n) hP' hA0 h1
    (hF.mono fun e he x => ⟨(he x).1, (he x).2.1.trans (by gcongr), (he x).2.2.trans (by gcongr)⟩)
    (hm.mono fun e he => he.aestronglyMeasurable) hm''
  obtain ⟨i2, d2⟩ := dui (F := fun _ _ => 1) (F' := fun _ _ => 0) (ζ := fun e => nat (ξ e))
    (n := 0) hP' hA0 h1 (.of_forall fun e x => ⟨hasFDerivAt_const _ _, by simpa using h1A,
      by simpa using hA0⟩) (.of_forall fun e => aestronglyMeasurable_const)
    aestronglyMeasurable_const
  set D₁ := ∫ x, expo (nat (ξ e₀)) x • (F' e₀ x + F e₀ x • (innerSL ℝ (gens x)).comp
    (fderiv ℝ (fun e => nat (ξ e)) e₀)) with hD₁
  set D₂ := ∫ x, expo (nat (ξ e₀)) x • ((0 : E →L[ℝ] ℝ) + (1 : ℝ) • (innerSL ℝ (gens x)).comp
    (fderiv ℝ (fun e => nat (ξ e)) e₀)) with hD₂
  set κ := √(ξ e₀).param.2.det * Real.exp (inner ℝ (ξ e₀).vec (act (prec (ξ e₀)) (ξ e₀).vec) / 2)
    * Z0 d with hκ
  have hκ0 : 0 < κ := norm_const_pos hP
  have e1 : ∫ x, F e₀ x * expo (nat (ξ e₀)) x = κ * ∫ x, F e₀ x ∂law (ξ e₀).param :=
    integral_expo hP _
  have e2 : ∫ x, 1 * expo (nat (ξ e₀)) x = κ := by
    rw [integral_expo hP (fun _ => 1)]; simp [hκ]
  have hquot : (fun e => ∫ x, F e x ∂law (ξ e).param) =ᶠ[𝓝 e₀] fun e =>
      (∫ x, F e x * expo (nat (ξ e)) x) * (∫ x, 1 * expo (nat (ξ e)) x)⁻¹ := by
    filter_upwards [hξ.continuousAt.eventually (posDef_eventually hP)] with e he
    rw [integral_expo he, integral_expo he (fun _ => 1)]
    have := (norm_const_pos he).ne'
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have hinv : HasFDerivAt (fun e => (∫ x, 1 * expo (nat (ξ e)) x)⁻¹) ((-(κ ^ 2)⁻¹) • D₂) e₀ := by
    have h := (hasDerivAt_inv (x := ∫ x, 1 * expo (nat (ξ e₀)) x) (by rw [e2]; exact hκ0.ne'))
    rw [e2] at h
    exact HasDerivAt.comp_hasFDerivAt e₀ (by rw [e2]; exact h) d2
  refine ⟨_, ((d1.mul hinv).congr_of_eventuallyEq hquot), fun v => ?_⟩
  set η := fderiv ℝ ξ e₀ v with hη
  have hF0 : PG (F e₀) := PG.of_le hm.self_of_nhds fun x => (hF.self_of_nhds x).2.1
  have hF1 : PG fun x => F' e₀ x v := by
    refine PG.of_le (A := A * ‖v‖) (n := n) (hm' v) fun x => ((F' e₀ x).le_opNorm v).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hF.self_of_nhds x).2.2 (norm_nonneg v)
  have hq := PG.qs (ξ e₀) η
  have e3 : D₁ v = κ * (∫ x, (F' e₀ x v + F e₀ x * qs (ξ e₀) η x) ∂law (ξ e₀).param
      + cs (ξ e₀) η * ∫ x, F e₀ x ∂law (ξ e₀).param) := by
    rw [hD₁, ContinuousLinearMap.integral_apply i1, ← integral_const_mul (cs (ξ e₀) η),
      ← integral_add ((hF1.add (hF0.mul hq)).integrable_law _) ((hF0.const_mul _).integrable_law _),
      ← integral_expo hP]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hζ',
      hN', inner_gens_deriv, smul_eq_mul]
    ring
  have e4 : D₂ v = κ * cs (ξ e₀) η := by
    rw [hD₂, ContinuousLinearMap.integral_apply i2]
    have : ∫ x, (qs (ξ e₀) η x + cs (ξ e₀) η) ∂law (ξ e₀).param = cs (ξ e₀) η := by
      rw [integral_add (hq.integrable_law _) (integrable_const _), integral_qs hP]; simp
    rw [← this, ← integral_expo hP]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hζ',
      hN', inner_gens_deriv, smul_eq_mul, zero_apply]
    ring
  simp only [add_apply, smul_apply, smul_eq_mul, e1, e2, e3, e4]
  field_simp
  ring

theorem expect_const {g : Vec d → ℝ} (hg : PG g) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ : Tan d => ∫ x, g x ∂law ξ.param) L ξ ∧
      ∀ η, L η = ∫ x, g x * qs ξ η x ∂law ξ.param := by
  obtain ⟨A, n, hA, hb⟩ := hg.bound
  obtain ⟨L, h1, h2⟩ := expect_hasFDerivAt (ξ := fun ξ : Tan d => ξ) (F := fun _ => g)
    (F' := fun _ _ => 0) (n := n) hξ hA contDiffAt_id
    (.of_forall fun e x => ⟨hasFDerivAt_const _ _, hb x, by rw [norm_zero]; positivity⟩)
    (.of_forall fun e => hg.cont) (fun v => continuous_const) aestronglyMeasurable_const
  refine ⟨L, h1, fun η => ?_⟩
  rw [h2 η]
  simp

/-! ### Moving derivatives between the potential and the weights -/

variable {α β : ℝ}

theorem gradient_inner (V : Vec d → ℝ) (x u : Vec d) :
    inner ℝ (gradient V x) u = fderiv ℝ V x u := by
  simp only [gradient, InnerProductSpace.toDual_symm_apply]

theorem pg_grad (h : Normalized V α β) (i : Fin d) : PG fun x => gradient V x i := by
  refine PG.of_le (A := ‖gradient V 0‖ + β) (n := 1)
    ((h.gradient_entry_contDiff i).continuous) fun x => ?_
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  have h1 := h.gradient_lipschitz.dist_le_mul x 0
  rw [Real.coe_toNNReal β hβ, dist_zero_right, dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (gradient V x) (gradient V 0)
  have h3 : |gradient V x i| ≤ ‖gradient V x‖ := PiLp.norm_apply_le (gradient V x) i
  nlinarith [norm_nonneg x, norm_nonneg (gradient V 0)]

theorem pg_hess (h : Normalized V α β) (i j : Fin d) : PG fun x => hess V x i j :=
  PG.of_le (A := β) (n := 0) (h.hess_entry_continuous i j) fun x => by
    simpa using h.hess_entry_bound x i j

theorem pg_pot (h : Normalized V α β) : PG V := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  refine PG.of_le (A := |V 0| + ‖gradient V 0‖ + β / 2) (n := 2) h.contDiff.continuous fun x => ?_
  have h1 := h.taylor_lower 0 x
  have h2 := h.taylor_upper 0 x
  rw [sub_zero] at h1 h2
  have h3 := abs_le.1 (abs_real_inner_le_norm (gradient V 0) x)
  have h6 : 0 ≤ α / 2 * ‖x‖ ^ 2 := by have := h.pos; positivity
  have h7 := norm_nonneg x
  have h8 := abs_nonneg (V 0)
  have h9 := norm_nonneg (gradient V 0)
  have h10 : |V x| ≤ |V 0| + ‖gradient V 0‖ * ‖x‖ + β / 2 * ‖x‖ ^ 2 := by
    rw [abs_le]
    have := mul_nonneg hβ (sq_nonneg ‖x‖)
    constructor <;> linarith [neg_abs_le (V 0), le_abs_self (V 0)]
  refine h10.trans ?_
  have e : (|V 0| + ‖gradient V 0‖ + β / 2) * (1 + ‖x‖) ^ 2 -
      (|V 0| + ‖gradient V 0‖ * ‖x‖ + β / 2 * ‖x‖ ^ 2) = |V 0| * (2 * ‖x‖ + ‖x‖ ^ 2) +
        ‖gradient V 0‖ * (1 + ‖x‖ + ‖x‖ ^ 2) + β / 2 * (1 + 2 * ‖x‖) := by ring
  have : 0 ≤ |V 0| * (2 * ‖x‖ + ‖x‖ ^ 2) + ‖gradient V 0‖ * (1 + ‖x‖ + ‖x‖ ^ 2)
      + β / 2 * (1 + 2 * ‖x‖) := by positivity
  linarith

theorem line_pot (h : Normalized V α β) (x : Vec d) (i : Fin d) :
    HasLineDerivAt ℝ V (gradient V x i) x (EuclideanSpace.single i 1) := by
  have h1 := (h.contDiff.differentiable two_ne_zero x).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single i (1 : ℝ))
  rwa [← gradient_inner, real_inner_comm, inner_single] at h1

theorem line_grad (h : Normalized V α β) (x : Vec d) (i j : Fin d) :
    HasLineDerivAt ℝ (fun x => gradient V x i) (hess V x i j) x (EuclideanSpace.single j 1) := by
  obtain ⟨L, h1, h2⟩ := h.gradient_entry_hasFDerivAt x (EuclideanSpace.single j 1) i
  have h3 := h1.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
  rw [h2] at h3
  simpa using h3

theorem line_mul {f g : Vec d → ℝ} {f' g' : ℝ} {x v : Vec d} (hf : HasLineDerivAt ℝ f f' x v)
    (hg : HasLineDerivAt ℝ g g' x v) :
    HasLineDerivAt ℝ (fun x => f x * g x) (f' * g x + f x * g') x v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

section Stein

variable {ξ : Tan d} (hξ : ξ.param.2.PosDef)

include hξ

theorem stein_entry {f f' : Vec d → ℝ} (hf : PG f) (hf' : PG f') (j : Fin d)
    (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x (EuclideanSpace.single j 1)) :
    ∫ x, f' x ∂law ξ.param = ∫ x, f x * ys ξ x j ∂law ξ.param := by
  simpa only [inner_single] using stein_law hξ hf hf' hd

/-- `E[∂ₖf y_l] = E[f (y_k y_l - P_kl)]`. -/
theorem stein_two {f f' : Vec d → ℝ} (hf : PG f) (hf' : PG f') (k l : Fin d)
    (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x (EuclideanSpace.single k 1)) :
    ∫ x, f' x * ys ξ x l ∂law ξ.param =
      ∫ x, f x * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param := by
  have hP : prec ξ l k = prec ξ k l := congrFun (congrFun (prec_symm ξ) k) l
  have h1 := stein_entry hξ (hf.mul (PG.ys ξ l)) ((hf'.mul (PG.ys ξ l)).add (hf.mul (PG.const _))) k
    fun x => line_mul (hd x) (ys_hasLineDerivAt ξ x (EuclideanSpace.single k 1) l)
  simp only [act_single, hP] at h1
  rw [integral_add ((hf'.mul (PG.ys ξ l)).integrable_law _)
    ((hf.mul (PG.const _)).integrable_law _)] at h1
  have h2 : ∫ x, f x * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param =
      ∫ x, f x * ys ξ x l * ys ξ x k ∂law ξ.param - ∫ x, f x * prec ξ k l ∂law ξ.param := by
    rw [← integral_sub (((hf.mul (PG.ys ξ l)).mul (PG.ys ξ k)).integrable_law _)
      ((hf.mul (PG.const _)).integrable_law _)]
    congr 1; ext x; ring
  linarith

/-- `E[∂ⱼf (y_k y_l - P_kl)]` is symmetric in `(j, k, l)`. -/
theorem stein_three {f f' : Vec d → ℝ} (hf : PG f) (hf' : PG f') (j k l : Fin d)
    (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x (EuclideanSpace.single j 1)) :
    ∫ x, f' x * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param =
      ∫ x, f x * (ys ξ x j * ys ξ x k * ys ξ x l - prec ξ j k * ys ξ x l - prec ξ j l * ys ξ x k
        - prec ξ k l * ys ξ x j) ∂law ξ.param := by
  have hP (a b : Fin d) : prec ξ a b = prec ξ b a := congrFun (congrFun (prec_symm ξ) b) a
  have hkl := ((PG.ys ξ k).mul (PG.ys ξ l)).sub (PG.const (prec ξ k l))
  have hd' : PG fun x => prec ξ k j * ys ξ x l + ys ξ x k * prec ξ l j :=
    ((PG.ys ξ l).const_mul _).add ((PG.ys ξ k).mul (PG.const _))
  have h1 := stein_entry hξ (hf.mul hkl) ((hf'.mul hkl).add (hf.mul hd')) j fun x => by
    refine line_mul (hd x) ?_
    have h2 := line_mul (ys_hasLineDerivAt ξ x (EuclideanSpace.single j 1) k)
      (ys_hasLineDerivAt ξ x (EuclideanSpace.single j 1) l)
    simp only [act_single] at h2
    exact HasDerivAt.sub_const _ h2
  rw [integral_add ((hf'.mul hkl).integrable_law _) ((hf.mul hd').integrable_law _)] at h1
  have h2 : ∫ x, f x * (ys ξ x j * ys ξ x k * ys ξ x l - prec ξ j k * ys ξ x l
      - prec ξ j l * ys ξ x k - prec ξ k l * ys ξ x j) ∂law ξ.param =
      ∫ x, f x * (ys ξ x k * ys ξ x l - prec ξ k l) * ys ξ x j ∂law ξ.param -
        ∫ x, f x * (prec ξ k j * ys ξ x l + ys ξ x k * prec ξ l j) ∂law ξ.param := by
    rw [← integral_sub (((hf.mul hkl).mul (PG.ys ξ j)).integrable_law _)
      ((hf.mul hd').integrable_law _)]
    congr 1; ext x; rw [hP j k, hP j l]; ring
  linarith

omit hξ in
theorem expect_mul_qs {f : Vec d → ℝ} (hf : PG f) (η : Tan d) :
    ∫ x, f x * qs ξ η x ∂law ξ.param = ∑ k, η.vec k * ∫ x, f x * ys ξ x k ∂law ξ.param +
      2⁻¹ * ∑ k, ∑ l, η.mat k l * ∫ x, f x * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param := by
  have h1 (k : Fin d) := (hf.mul (PG.ys ξ k)).const_mul (η.vec k)
  have h2 (k l : Fin d) :=
    (hf.mul (((PG.ys ξ k).mul (PG.ys ξ l)).sub (PG.const (prec ξ k l)))).const_mul (η.mat k l)
  have h3 := PG.sum Finset.univ fun k => PG.sum Finset.univ (h2 k)
  simp_rw [← integral_const_mul]
  simp_rw [← integral_finsetSum _ fun l _ => (h2 _ l).integrable_law ξ.param]
  rw [← integral_finsetSum _ fun k _ => (PG.sum Finset.univ (h2 k)).integrable_law ξ.param,
    ← integral_finsetSum _ fun k _ => (h1 k).integrable_law ξ.param, ← integral_const_mul,
    ← integral_add ((PG.sum Finset.univ h1).integrable_law _) ((h3.const_mul _).integrable_law _)]
  congr 1; ext x
  rw [qs_eq_sum, trace_prec_mul, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [mul_left_comm, Finset.mul_sum]
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Stein

/-- The integrand `⟨∇V, u⟩ + ½ tr(∇²V U)` of the first derivative. -/
noncomputable def ff (V : Vec d → ℝ) (η : Tan d) (x : Vec d) : ℝ :=
  ∑ i, η.vec i * gradient V x i + 2⁻¹ * ∑ i, ∑ j, η.mat i j * hess V x i j

/-- `p = u + ½ U y`. -/
noncomputable def pp (ξ η : Tan d) (x : Vec d) : Vec d :=
  η.vec + (2⁻¹ : ℝ) • act η.mat (ys ξ x)

/-- The integrand `pᵀ ∇²V p - ¼ tr(P U ∇²V U)` of the second derivative, on the diagonal. -/
noncomputable def kk (V : Vec d → ℝ) (ξ η : Tan d) (x : Vec d) : ℝ :=
  inner ℝ (pp ξ η x) (act (hess V x) (pp ξ η x)) -
    (prec ξ * (η.mat * hess V x * η.mat)).trace / 4

theorem pg_ff (h : Normalized V α β) (η : Tan d) : PG (ff V η) :=
  (PG.sum _ fun i => (pg_grad h i).const_mul _).add
    ((PG.sum _ fun i => PG.sum _ fun j => (pg_hess h i j).const_mul _).const_mul _)

theorem integral_ff (h : Normalized V α β) (ξ η : Tan d) : ∫ x, ff V η x ∂law ξ.param =
    ∑ i, η.vec i * ∫ x, gradient V x i ∂law ξ.param +
      2⁻¹ * ∑ i, ∑ j, η.mat i j * ∫ x, hess V x i j ∂law ξ.param := by
  have h1 (i : Fin d) := (pg_grad h i).const_mul (η.vec i)
  have h2 (i j : Fin d) := (pg_hess h i j).const_mul (η.mat i j)
  have h3 := PG.sum Finset.univ fun i => PG.sum Finset.univ (h2 i)
  simp_rw [← integral_const_mul]
  simp_rw [← integral_finsetSum _ fun j _ => (h2 _ j).integrable_law ξ.param]
  rw [← integral_finsetSum _ fun i _ => (PG.sum Finset.univ (h2 i)).integrable_law ξ.param,
    ← integral_finsetSum _ fun i _ => (h1 i).integrable_law ξ.param, ← integral_const_mul,
    ← integral_add ((PG.sum Finset.univ h1).integrable_law _) ((h3.const_mul _).integrable_law _)]
  rfl

/-- Bonnet and Price. -/
theorem integral_pot_qs (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef) (η : Tan d) :
    ∫ x, V x * qs ξ η x ∂law ξ.param = ∫ x, ff V η x ∂law ξ.param := by
  rw [expect_mul_qs (pg_pot h), integral_ff h]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [stein_entry hξ (pg_pot h) (pg_grad h i) i fun x => line_pot h x i]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← stein_two hξ (pg_pot h) (pg_grad h i) i j fun x => line_pot h x i,
      stein_entry hξ (pg_grad h i) (pg_hess h i j) j fun x => line_grad h x i j]

theorem integral_ff_qs_aux (h : Normalized V α β) (ξ η : Tan d) :
    ∫ x, ff V η x * qs ξ η x ∂law ξ.param =
    ∑ i, η.vec i * ∫ x, gradient V x i * qs ξ η x ∂law ξ.param +
      2⁻¹ * ∑ i, ∑ j, η.mat i j * ∫ x, hess V x i j * qs ξ η x ∂law ξ.param := by
  have hq := PG.qs ξ η
  have h1 (i : Fin d) := ((pg_grad h i).mul hq).const_mul (η.vec i)
  have h2 (i j : Fin d) := ((pg_hess h i j).mul hq).const_mul (η.mat i j)
  have h3 := PG.sum Finset.univ fun i => PG.sum Finset.univ (h2 i)
  simp_rw [← integral_const_mul]
  simp_rw [← integral_finsetSum _ fun j _ => (h2 _ j).integrable_law ξ.param]
  rw [← integral_finsetSum _ fun i _ => (PG.sum Finset.univ (h2 i)).integrable_law ξ.param,
    ← integral_finsetSum _ fun i _ => (h1 i).integrable_law ξ.param, ← integral_const_mul,
    ← integral_add ((PG.sum Finset.univ h1).integrable_law _) ((h3.const_mul _).integrable_law _)]
  congr 1; ext x
  simp only [ff, add_mul, Finset.sum_mul, mul_assoc]

theorem kk_eq_sum (V : Vec d → ℝ) (ξ η : Tan d) (x : Vec d) : kk V ξ η x =
    ∑ i, ∑ k, (η.vec i * η.vec k * hess V x i k +
      2⁻¹ * ∑ l, η.vec i * η.mat k l * (hess V x i k * ys ξ x l) +
      2⁻¹ * ∑ j, η.mat i j * η.vec k * (hess V x i k * ys ξ x j) +
      2⁻¹ * (2⁻¹ * ∑ j, ∑ l, η.mat i j * η.mat k l *
        (hess V x i k * (ys ξ x j * ys ξ x l - prec ξ j l)))) := by
  have hU (a b : Fin d) : η.mat a b = η.mat b a := congrFun (congrFun η.mat_transpose b) a
  have h1 : (prec ξ * (η.mat * hess V x * η.mat)).trace =
      ∑ i, ∑ k, ∑ j, ∑ l, η.mat i j * η.mat k l * (hess V x i k * prec ξ j l) := by
    rw [show (prec ξ * (η.mat * hess V x * η.mat)).trace =
      (hess V x * (η.mat * prec ξ * η.mat)).trace by
        rw [show prec ξ * (η.mat * hess V x * η.mat) = (prec ξ * η.mat) * (hess V x * η.mat) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
      trace_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hU i j, show prec ξ l j = prec ξ j l from congrFun (congrFun (prec_symm ξ) j) l]; ring
  rw [kk, h1, inner_act_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 (i : Fin d) : pp ξ η x i = η.vec i + 2⁻¹ * ∑ j, η.mat i j * ys ξ x j := rfl
  have h3 : ∑ j, ∑ l, η.mat i j * η.mat k l * (hess V x i k * (ys ξ x j * ys ξ x l - prec ξ j l)) =
      hess V x i k * ((∑ j, η.mat i j * ys ξ x j) * ∑ l, η.mat k l * ys ξ x l) -
        ∑ j, ∑ l, η.mat i j * η.mat k l * (hess V x i k * prec ξ j l) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : ∑ l, η.vec i * η.mat k l * (hess V x i k * ys ξ x l) =
      η.vec i * hess V x i k * ∑ l, η.mat k l * ys ξ x l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have h5 : ∑ j, η.mat i j * η.vec k * (hess V x i k * ys ξ x j) =
      η.vec k * hess V x i k * ∑ j, η.mat i j * ys ξ x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [h3, h4, h5, h2, h2]
  ring

theorem integral_kk (h : Normalized V α β) (ξ η : Tan d) : ∫ x, kk V ξ η x ∂law ξ.param =
    ∑ i, ∑ k, (η.vec i * η.vec k * ∫ x, hess V x i k ∂law ξ.param +
      2⁻¹ * ∑ l, η.vec i * η.mat k l * ∫ x, hess V x i k * ys ξ x l ∂law ξ.param +
      2⁻¹ * ∑ j, η.mat i j * η.vec k * ∫ x, hess V x i k * ys ξ x j ∂law ξ.param +
      2⁻¹ * (2⁻¹ * ∑ j, ∑ l, η.mat i j * η.mat k l *
        ∫ x, hess V x i k * (ys ξ x j * ys ξ x l - prec ξ j l) ∂law ξ.param)) := by
  have h1 (i k : Fin d) := (pg_hess h i k).const_mul (η.vec i * η.vec k)
  have h2 (i k l : Fin d) := ((pg_hess h i k).mul (PG.ys ξ l)).const_mul (η.vec i * η.mat k l)
  have h3 (i k j : Fin d) := ((pg_hess h i k).mul (PG.ys ξ j)).const_mul (η.mat i j * η.vec k)
  have h4 (i k j l : Fin d) := ((pg_hess h i k).mul (((PG.ys ξ j).mul (PG.ys ξ l)).sub
    (PG.const (prec ξ j l)))).const_mul (η.mat i j * η.mat k l)
  have h2' (i k : Fin d) := (PG.sum Finset.univ (h2 i k)).const_mul 2⁻¹
  have h3' (i k : Fin d) := (PG.sum Finset.univ (h3 i k)).const_mul 2⁻¹
  have h4' (i k : Fin d) := ((PG.sum Finset.univ fun j =>
    PG.sum Finset.univ (h4 i k j)).const_mul 2⁻¹).const_mul 2⁻¹
  have h5 (i k : Fin d) := (((h1 i k).add (h2' i k)).add (h3' i k)).add (h4' i k)
  simp_rw [kk_eq_sum]
  rw [integral_finsetSum _ fun i _ => (PG.sum Finset.univ (h5 i)).integrable_law ξ.param]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (h5 i k).integrable_law ξ.param]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add ((((h1 i k).add (h2' i k)).add (h3' i k)).integrable_law _)
    ((h4' i k).integrable_law _),
    integral_add (((h1 i k).add (h2' i k)).integrable_law _) ((h3' i k).integrable_law _),
    integral_add ((h1 i k).integrable_law _) ((h2' i k).integrable_law _)]
  simp only [integral_const_mul]
  rw [integral_finsetSum _ fun l _ => (h2 i k l).integrable_law ξ.param,
    integral_finsetSum _ fun l _ => (h3 i k l).integrable_law ξ.param,
    integral_finsetSum _ fun j _ => (PG.sum Finset.univ (h4 i k j)).integrable_law ξ.param]
  simp_rw [integral_finsetSum _ fun l _ => (h4 i k _ l).integrable_law ξ.param, integral_const_mul]

theorem sum_alg (u : Fin d → ℝ) (U : Fin d → Fin d → ℝ) (a : Fin d → Fin d → ℝ)
    (b : Fin d → Fin d → Fin d → ℝ) (c : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hb : ∀ i j k, b i j k = b i k j) (hc : ∀ i j k l, c i j k l = c i k j l) :
    ∑ i, u i * (∑ k, u k * a i k + 2⁻¹ * ∑ k, ∑ l, U k l * b i k l) +
      2⁻¹ * ∑ i, ∑ j, U i j * (∑ k, u k * b i j k + 2⁻¹ * ∑ k, ∑ l, U k l * c i j k l) =
    ∑ i, ∑ k, (u i * u k * a i k + 2⁻¹ * ∑ l, u i * U k l * b i k l +
      2⁻¹ * ∑ j, U i j * u k * b i k j + 2⁻¹ * (2⁻¹ * ∑ j, ∑ l, U i j * U k l * c i k j l)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, U i j * (∑ k, u k * b i j k + 2⁻¹ * ∑ k, ∑ l, U k l * c i j k l) =
      ∑ k, (∑ j, U i j * u k * b i k j + 2⁻¹ * ∑ j, ∑ l, U i j * U k l * c i k j l) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [hb i j k]; ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by rw [hc i j k l]; ring
  rw [h1, Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ∑ l, u i * U k l * b i k l = u i * ∑ l, U k l * b i k l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [h2]; ring

/-- The second derivative of the expected potential, with all derivatives of order above two
moved onto the Gaussian weight. -/
theorem integral_ff_qs (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef) (η : Tan d) :
    ∫ x, ff V η x * qs ξ η x ∂law ξ.param = ∫ x, kk V ξ η x ∂law ξ.param := by
  have a1 (i k : Fin d) : ∫ x, gradient V x i * ys ξ x k ∂law ξ.param =
      ∫ x, hess V x i k ∂law ξ.param :=
    (stein_entry hξ (pg_grad h i) (pg_hess h i k) k fun x => line_grad h x i k).symm
  have a2 (i k l : Fin d) : ∫ x, gradient V x i * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param =
      ∫ x, hess V x i k * ys ξ x l ∂law ξ.param :=
    (stein_two hξ (pg_grad h i) (pg_hess h i k) k l fun x => line_grad h x i k).symm
  have hP (a b : Fin d) : prec ξ a b = prec ξ b a := congrFun (congrFun (prec_symm ξ) b) a
  have a3 (i j k : Fin d) : ∫ x, hess V x i j * ys ξ x k ∂law ξ.param =
      ∫ x, hess V x i k * ys ξ x j ∂law ξ.param := by
    rw [← a2, ← a2]; simp only [hP j k, mul_comm (ys ξ _ j)]
  have a4 (i j k l : Fin d) :
      ∫ x, hess V x i j * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param =
      ∫ x, hess V x i k * (ys ξ x j * ys ξ x l - prec ξ j l) ∂law ξ.param := by
    rw [stein_three hξ (pg_grad h i) (pg_hess h i j) j k l fun x => line_grad h x i j,
      stein_three hξ (pg_grad h i) (pg_hess h i k) k j l fun x => line_grad h x i k]
    congr 1; ext x; rw [hP j k]; ring
  rw [integral_ff_qs_aux h, integral_kk h]
  simp_rw [expect_mul_qs (pg_grad h _), expect_mul_qs (pg_hess h _ _), a1, a2]
  exact sum_alg _ _ _ _ _ a3 a4

/-! ### Frobenius estimates -/

theorem trace_mul_sq_le (A B : Mat d) : (A * B).trace ^ 2 ≤ frobSq A * frobSq B := by
  have h : frobSq B = ∑ i, ∑ j, B j i ^ 2 := Finset.sum_comm
  rw [trace_mul_sum, h, frobSq]
  simp only [← Finset.sum_product']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun p : Fin d × Fin d => A p.1 p.2) fun p => B p.2 p.1

theorem frobSq_transpose (A : Mat d) : frobSq Aᵀ = frobSq A := Finset.sum_comm

theorem frobSq_mul_le {A : Mat d} {c : ℝ} (hA : ∀ v, ‖act A v‖ ^ 2 ≤ c * ‖v‖ ^ 2) (B : Mat d) :
    frobSq (A * B) ≤ c * frobSq B := by
  rw [← frobSq_transpose, ← frobSq_transpose B, frobSq, frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hA (WithLp.toLp 2 fun i => B i j)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
  exact h

theorem frobSq_continuous : Continuous (frobSq : Mat d → ℝ) := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2

/-! ### The gradient -/

theorem logDet_tangent {R T : Mat d} (hR : R.PosDef) (hT : T.PosDef) :
    Real.log T.det ≤ Real.log R.det + (R⁻¹ * (T - R)).trace := by
  have hb {M : Mat d} (hM : M.PosDef) : ∃ s : ℝ, ∀ t, s ≤ t → M ≤ t • (1 : Mat d) := by
    obtain ⟨U, w, h1, h2, hw⟩ := exists_diag (posDef_isSymm hM)
    refine ⟨∑ i, |w i|, fun t ht => ?_⟩
    rw [hw]
    exact (diag_le_smul_one_iff h1 h2).2 fun i => (le_abs_self _).trans
      ((Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)).trans ht)
  obtain ⟨s, hs⟩ := hb hR
  obtain ⟨t, ht⟩ := hb hT
  have h1 := logDet_strong_convex hR hT (s := |s| + |t| + 1) (by positivity)
    (hs _ (by linarith [le_abs_self s, abs_nonneg t])) (ht _ (by linarith [le_abs_self t, abs_nonneg s]))
  have h3 : 0 ≤ frobSq (T - R) / (2 * (|s| + |t| + 1) ^ 2) :=
    div_nonneg (frobSq_nonneg _) (by positivity)
  linarith

theorem prec_continuousAt {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ContinuousAt (prec : Tan d → Mat d) ξ := by
  open scoped Matrix.Norms.L2Operator in exact (prec_hasFDerivAt hξ).1.continuousAt

theorem logDet_hasFDerivAt {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ : Tan d => Real.log ξ.param.2.det) L ξ ∧
      ∀ η, L η = (prec ξ * η.mat).trace := by
  let L : Tan d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun η => (prec ξ * η.mat).trace
      map_add' := fun a b => by rw [Tan.mat_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c a => by
        rw [Tan.mat_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  refine ⟨L, ?_, fun η => rfl⟩
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  have h1 : ContinuousAt (fun ξ' : Tan d => frobSq (prec ξ' - prec ξ)) ξ :=
    frobSq_continuous.continuousAt.comp
      ((prec_continuousAt hξ).sub continuousAt_const)
  have h2 : ∀ᶠ ξ' in 𝓝 ξ, frobSq (prec ξ' - prec ξ) < c ^ 2 / 2 := by
    refine h1.eventually_lt_const ?_
    simp only [sub_self]
    rw [show frobSq (0 : Mat d) = 0 by simp [frobSq]]; positivity
  filter_upwards [h2, posDef_eventually hξ] with ξ' h3 hξ'
  have e : ξ'.param.2 - ξ.param.2 = (ξ' - ξ).mat := by
    change 1 + ξ'.mat - (1 + ξ.mat) = ξ'.mat - ξ.mat; abel
  have e' : ξ.param.2 - ξ'.param.2 = -(ξ' - ξ).mat := by rw [← e, neg_sub]
  have h4 := logDet_tangent hξ hξ'
  have h5 := logDet_tangent hξ' hξ
  rw [e] at h4
  rw [e', Matrix.mul_neg, Matrix.trace_neg] at h5
  have h6 : ((prec ξ' - prec ξ) * (ξ' - ξ).mat).trace ^ 2 ≤ (c * ‖ξ' - ξ‖) ^ 2 := by
    refine (trace_mul_sq_le _ _).trans ((mul_le_mul h3.le (frobSq_mat_le _) (frobSq_nonneg _)
      (by positivity)).trans (le_of_eq (by ring)))
  have h7 := abs_le_of_sq_le_sq' h6 (by positivity)
  rw [Matrix.sub_mul, Matrix.trace_sub] at h7
  change |Real.log ξ'.param.2.det - Real.log ξ.param.2.det - (prec ξ * (ξ' - ξ).mat).trace| ≤ _
  change _ ≤ Real.log ξ.param.2.det + (prec ξ * (ξ' - ξ).mat).trace at h4
  change _ ≤ Real.log ξ'.param.2.det + -(prec ξ' * (ξ' - ξ).mat).trace at h5
  have : 0 ≤ c * ‖ξ' - ξ‖ := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The gradient field `(-g, H - C⁻¹)`. -/
noncomputable def JJ (V : Vec d → ℝ) (ξ : Tan d) : Tan d :=
  Tan.mk (-score V ξ.param) (meanHess V ξ.param - ξ.param.2⁻¹)

theorem JJ_mat (h : Normalized V α β) (ξ : Tan d) : (JJ V ξ).mat = meanHess V ξ.param - prec ξ :=
  Tan.mat_mk (by
    rw [Matrix.transpose_sub, meanHess_isSymm h, ← prec, prec_symm])

theorem inner_JJ (h : Normalized V α β) (ξ η : Tan d) :
    inner ℝ (JJ V ξ) η = ∫ x, ff V η x ∂law ξ.param - (prec ξ * η.mat).trace / 2 := by
  have hU (a b : Fin d) : η.mat a b = η.mat b a := congrFun (congrFun η.mat_transpose b) a
  have h1 (i : Fin d) : (∫ x, gradient V x ∂law ξ.param) i = ∫ x, gradient V x i ∂law ξ.param :=
    eval_integral_piLp (fun i => (pg_grad h i).integrable_law _) i
  rw [Tan.inner_def, JJ_mat h, integral_ff h, Matrix.sub_mul, Matrix.trace_sub, JJ, Tan.vec_mk,
    score, neg_neg, inner_eq_sum, trace_mul_sum]
  have h2 : ∑ i, ∑ j, meanHess V ξ.param i j * η.mat j i =
      ∑ i, ∑ j, η.mat i j * ∫ x, hess V x i j ∂law ξ.param :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hU j i, mul_comm]; rfl
  rw [h2]
  simp only [h1, mul_comm (∫ x, gradient V x _ ∂law ξ.param)]
  ring

theorem objT_hasGradientAt (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    HasGradientAt (objT V) (JJ V ξ) ξ := by
  obtain ⟨c, hc⟩ := objective_eq_energy h
  obtain ⟨L₁, h1, h2⟩ := expect_const (pg_pot h) hξ
  obtain ⟨L₂, h3, h4⟩ := logDet_hasFDerivAt hξ
  have h5 : objT V =ᶠ[𝓝 ξ] fun ξ => (∫ x, V x ∂law ξ.param) - Real.log ξ.param.2.det * 2⁻¹ + c := by
    filter_upwards [posDef_eventually hξ] with ξ' h'
    rw [objT, hc _ h', energy]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((h1.sub (h3.mul_const 2⁻¹)).add_const c).congr_of_eventuallyEq h5).congr_fderiv ?_
  ext η
  rw [InnerProductSpace.toDual_apply_apply, inner_JJ h]
  simp only [sub_apply, smul_apply, h2, h4, integral_pot_qs h hξ, smul_eq_mul]
  ring

/-! ### The derivative of the gradient -/

open scoped Matrix.Norms.L2Operator in
theorem trace_prec_hasFDerivAt {ξ : Tan d} (hξ : ξ.param.2.PosDef) (M : Mat d) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ : Tan d => (prec ξ * M).trace) L ξ ∧
      ∀ ζ, L ζ = -(prec ξ * ζ.mat * prec ξ * M).trace := by
  obtain ⟨-, L, h1, h2⟩ := prec_hasFDerivAt hξ
  let T : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => (A * M).trace
      map_add' := fun a b => by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c a => by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
  refine ⟨_, T.hasFDerivAt.comp ξ h1, fun ζ => ?_⟩
  change (L ζ * M).trace = _
  rw [h2, Matrix.neg_mul, Matrix.trace_neg]

theorem JJ_hasFDerivAt (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ∃ D : Tan d →L[ℝ] Tan d, HasFDerivAt (JJ V) D ξ ∧ ∀ ζ η, inner ℝ (D ζ) η =
      ∫ x, ff V η x * qs ξ ζ x ∂law ξ.param + (prec ξ * ζ.mat * prec ξ * η.mat).trace / 2 := by
  have h0 (η : Tan d) : ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ => inner ℝ (JJ V ξ) η) L ξ ∧ ∀ ζ,
      L ζ = ∫ x, ff V η x * qs ξ ζ x ∂law ξ.param
        + (prec ξ * ζ.mat * prec ξ * η.mat).trace / 2 := by
    obtain ⟨L₁, h1, h2⟩ := expect_const (pg_ff h η) hξ
    obtain ⟨L₂, h3, h4⟩ := trace_prec_hasFDerivAt hξ η.mat
    simp_rw [inner_JJ h, div_eq_mul_inv]
    refine ⟨_, h1.sub (h3.mul_const 2⁻¹), fun ζ => ?_⟩
    simp only [sub_apply, smul_apply, h2, h4, smul_eq_mul]
    ring
  choose L h1 h2 using h0
  let b := stdOrthonormalBasis ℝ (Tan d)
  have h3 : JJ V = fun ξ => ∑ i, inner ℝ (JJ V ξ) (b i) • b i := by
    funext ξ
    conv_lhs => rw [← b.sum_repr (JJ V ξ)]
    exact Finset.sum_congr rfl fun i _ => by rw [b.repr_apply_apply, real_inner_comm]
  have h4 : HasFDerivAt (JJ V) (∑ i, (L (b i)).smulRight (b i)) ξ := by
    rw [h3]
    exact HasFDerivAt.fun_sum fun i _ => (h1 (b i)).smul_const (b i)
  refine ⟨_, h4, fun ζ η => ?_⟩
  have h5 := (h4.inner ℝ (hasFDerivAt_const η ξ)).unique (h1 η)
  have h6 := congrArg (fun T : Tan d →L[ℝ] ℝ => T ζ) h5
  rw [← h2 η ζ, ← h6]
  simp

theorem gradient_eventually (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    gradient (objT V) =ᶠ[𝓝 ξ] JJ V := by
  filter_upwards [posDef_eventually hξ] with ξ' h' using (objT_hasGradientAt h h').gradient

theorem deriv_symm (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef)
    {D : Tan d →L[ℝ] Tan d} (hD : HasFDerivAt (JJ V) D ξ) (ζ η : Tan d) :
    inner ℝ (D ζ) η = inner ℝ (D η) ζ := by
  have h1 : ∀ᶠ ξ' in 𝓝 ξ, HasFDerivAt (objT V) (InnerProductSpace.toDual ℝ (Tan d) (JJ V ξ')) ξ' :=
    (posDef_eventually hξ).mono fun ξ' h' => (objT_hasGradientAt h h').hasFDerivAt
  let T : Tan d →L[ℝ] (Tan d →L[ℝ] ℝ) := innerSL ℝ
  have h2 : HasFDerivAt (fun ξ' => InnerProductSpace.toDual ℝ (Tan d) (JJ V ξ')) (T.comp D) ξ :=
    T.hasFDerivAt.comp ξ hD
  exact second_derivative_symmetric_of_eventually h1 h2 ζ η

theorem zero_param : (0 : Tan d).param = (0, 1) := by
  change ((0 : Vec d), (1 : Mat d) + 0) = _
  rw [add_zero]

theorem zero_posDef : (0 : Tan d).param.2.PosDef := by
  rw [zero_param]; exact Matrix.PosDef.one

/-- The Fisher–Rao field in terms of the gradient. -/
noncomputable def raise (ξ Z : Tan d) : Tan d :=
  Tan.mk (-act ξ.param.2 Z.vec) (-(ξ.param.2 * Z.mat * ξ.param.2))

theorem field_eq (h : Normalized V α β) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    field V ξ = raise ξ (JJ V ξ) := by
  have h1 : ξ.param.2 * prec ξ = 1 := Matrix.mul_nonsing_inv _ hξ.det_pos.ne'.isUnit
  rw [field, raise, JJ_mat h, JJ, Tan.vec_mk, act_neg, neg_neg, Matrix.mul_sub, h1, Matrix.sub_mul,
    Matrix.one_mul, neg_sub]

theorem vec_continuous : Continuous (Tan.vec : Tan d → Vec d) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul } : Tan d →ₗ[ℝ] Vec d)

theorem mat_continuous : Continuous (Tan.mat : Tan d → Mat d) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := Tan.mat, map_add' := Tan.mat_add, map_smul' := Tan.mat_smul } : Tan d →ₗ[ℝ] Mat d)

theorem raise_continuous : Continuous fun p : Tan d × Tan d => raise p.1 p.2 := by
  have h1 : Continuous fun p : Tan d × Tan d => p.1.param.2 :=
    continuous_const.add (mat_continuous.comp continuous_fst)
  refine mk_continuous.comp (Continuous.prodMk ?_ ?_)
  · refine Continuous.neg ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h2 : Continuous fun p : Tan d × Tan d => p.2.vec := vec_continuous.comp continuous_snd
    change Continuous fun p : Tan d × Tan d => ∑ j, p.1.param.2 i j * p.2.vec j
    exact continuous_finsetSum _ fun j _ => (h1.matrix_elem i j).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp h2)
  · exact ((h1.mul (mat_continuous.comp continuous_snd)).mul h1).neg

theorem raise_smul (ξ Z : Tan d) (c : ℝ) : raise ξ (c • Z) = c • raise ξ Z := by
  have h := (mkLin d).map_smul c (-act ξ.param.2 Z.vec, -(ξ.param.2 * Z.mat * ξ.param.2))
  change Tan.mk _ _ = c • Tan.mk _ _ at h
  rw [raise, raise, ← h, Tan.vec_smul, Tan.mat_smul, act_smul]
  simp

theorem raise_zero (Z : Tan d) : raise 0 Z = -Z := by
  have h : (0 : Tan d).param.2 = 1 := by rw [zero_param]
  refine Tan.ext ?_ ?_
  · rw [raise, Tan.vec_mk, h, act_one]; rfl
  · rw [raise, h, Matrix.one_mul, Matrix.mul_one, Tan.mat_mk]
    · rfl
    · rw [Matrix.transpose_neg, Z.mat_transpose]

theorem JJ_zero (h : Normalized V α β) (ho : IsOptimal V (0, 1)) : JJ V 0 = 0 := by
  obtain ⟨h1, h2⟩ := optimal_stationary h ho
  simp only at h2
  rw [JJ, zero_param, h1, ← h2, neg_zero, sub_self]
  exact (mkLin d).map_zero

theorem Lstar_eq (h : Normalized V α β) (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {D : Tan d →L[ℝ] Tan d} (hD : HasFDerivAt (JJ V) D 0) : D = Lstar V := by
  ext1 η
  have h1 := (hasLineDerivAt_iff_tendsto_slope_zero.1 (hD.hasLineDerivAt η))
  have h2 := (hasLineDerivAt_iff_tendsto_slope_zero.1 ((field_hasFDerivAt hV).hasLineDerivAt η))
  have h0 : field V 0 = 0 := by
    rw [field_eq h zero_posDef, JJ_zero h ho, raise_zero, neg_zero]
  simp only [zero_add, JJ_zero h ho, h0, sub_zero] at h1 h2
  have h3 : Tendsto (fun t : ℝ => t • η) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => t • η := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := (raise_continuous.tendsto ((0 : Tan d), D η)).comp (h3.prodMk_nhds h1)
  have h5 : Tendsto (fun t : ℝ => t⁻¹ • field V (t • η)) (𝓝[≠] 0) (𝓝 (raise 0 (D η))) := by
    refine h4.congr' ?_
    filter_upwards [h3.eventually (posDef_eventually zero_posDef)] with t ht
    rw [field_eq h ht, ← raise_smul]; rfl
  have h6 := tendsto_nhds_unique h5 h2
  rw [raise_zero, neg_apply, neg_inj] at h6
  exact h6

theorem normalized (hV : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := hV.bounds
  exact ⟨α, β, hV.contDiff, h0, h1, fun θ => by simpa only [inv_one] using h2 θ⟩

/-! ### Moments of the weights -/

theorem PG.sq {f : Vec d → ℝ} (hf : PG f) : PG fun x => f x ^ 2 := by
  simpa only [pow_two] using hf.mul hf

theorem PG.norm {f : Vec d → Vec d} (hf : ∀ i, PG fun x => f x i) : PG fun x => ‖f x‖ := by
  have hc : Continuous f := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hf i).cont)
  choose A n hA hb using fun i => (hf i).bound
  refine PG.of_le (A := ∑ i, A i) (n := ∑ i, n i) hc.norm fun x => ?_
  rw [abs_of_nonneg (norm_nonneg _), Finset.sum_mul]
  have h1 : ‖f x‖ ≤ ∑ i, |f x i| := by
    refine (abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun i _ => abs_nonneg _)).2
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, f x i ^ 2 = ∑ i, |f x i| ^ 2 := by simp
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  refine h1.trans (Finset.sum_le_sum fun i _ => (hb i x).trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x]) ?_) (hA i)
  exact Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem cauchy_schwarz {μ : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := discrim_le_zero (a := ∫ x, g x ^ 2 ∂μ) (b := 2 * ∫ x, f x * g x ∂μ)
    (c := ∫ x, f x ^ 2 ∂μ) fun t => by
      have h1 : 0 ≤ ∫ x, (t * g x + f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
      have h2 : ∫ x, (t * g x + f x) ^ 2 ∂μ = t * t * ∫ x, g x ^ 2 ∂μ +
          2 * t * ∫ x, f x * g x ∂μ + ∫ x, f x ^ 2 ∂μ := by
        have h3 : Integrable (fun x => t * t * g x ^ 2 + 2 * t * (f x * g x)) μ :=
          (hg.const_mul _).add (hfg.const_mul _)
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hg.const_mul _) (hfg.const_mul _), ← integral_add h3 hf]
        congr 1; ext x; ring
      linarith
  rw [discrim] at h
  linarith

section Moments

variable {ξ : Tan d} (hξ : ξ.param.2.PosDef)

theorem affine_sq (a : Vec d) (B : Mat d) (y : Vec d) : ‖a + act B y‖ ^ 2 =
    ‖a‖ ^ 2 + 2 * ∑ i, act Bᵀ a i * y i + ∑ i, ∑ j, (Bᵀ * B) i j * (y i * y j) := by
  have h : ∑ i, ∑ j, (Bᵀ * B) i j * (y i * y j) = inner ℝ y (act (Bᵀ * B) y) := by
    rw [inner_act_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, ← inner_eq_sum, ← inner_act, act_mul, inner_act Bᵀ y, Matrix.transpose_transpose,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_comm a (act B y)]
  ring

theorem pg_affine (ξ : Tan d) (a : Vec d) (B : Mat d) (i : Fin d) :
    PG fun x => (a + act B (ys ξ x)) i := by
  change PG fun x => a i + ∑ j, B i j * ys ξ x j
  exact (PG.const _).add (PG.sum _ fun j => (PG.ys ξ j).const_mul (B i j))

include hξ

theorem integral_affine_sq (a : Vec d) (B : Mat d) :
    ∫ x, ‖a + act B (ys ξ x)‖ ^ 2 ∂law ξ.param = ‖a‖ ^ 2 + (prec ξ * (Bᵀ * B)).trace := by
  have h1 := (PG.sum_ys ξ (act Bᵀ a)).const_mul 2
  have h2 := PG.sum_ys_mul ξ (Bᵀ * B)
  simp_rw [affine_sq]
  rw [integral_add (((PG.const _).add h1).integrable_law _) (h2.integrable_law _),
    integral_add ((PG.const _).integrable_law _) (h1.integrable_law _), integral_const_mul,
    integral_sum_ys hξ, integral_sum_ys_mul hξ, trace_prec_mul]
  simp

omit hξ in
theorem line_qs (ζ : Tan d) (x v : Vec d) : HasLineDerivAt ℝ (qs ξ ζ)
    (inner ℝ v (act (prec ξ) (ζ.vec + act ζ.mat (ys ξ x)))) x v := by
  have h (t : ℝ) : qs ξ ζ (x + t • v) = qs ξ ζ x +
      t * inner ℝ v (act (prec ξ) (ζ.vec + act ζ.mat (ys ξ x))) +
      t ^ 2 * (inner ℝ (act (prec ξ) v) (act ζ.mat (act (prec ξ) v)) / 2) := by
    have e : ys ξ (x + t • v) = ys ξ x + t • act (prec ξ) v := by
      rw [ys, ys, show x + t • v - ξ.vec = x - ξ.vec + t • v by abel, act_add, act_smul]
    rw [inner_symm (prec_symm ξ) v, qs, qs, e]
    simp only [act_add, act_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [inner_symm ζ.mat_transpose (act (prec ξ) v) (ys ξ x),
      real_inner_comm (act (prec ξ) v) ζ.vec,
      real_inner_comm (act (prec ξ) v) (act ζ.mat (ys ξ x)),
      inner_symm ζ.mat_transpose (ys ξ x) (act (prec ξ) v)]
    rw [real_inner_comm (act ζ.mat (ys ξ x))]
    ring
  unfold HasLineDerivAt
  simp only [h]
  have := (((hasDerivAt_id (0 : ℝ)).mul_const
    (inner ℝ v (act (prec ξ) (ζ.vec + act ζ.mat (ys ξ x))))).const_add (qs ξ ζ x)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      (inner ℝ (act (prec ξ) v) (act ζ.mat (act (prec ξ) v)) / 2))
  refine this.congr_deriv ?_
  simp

/-- The Fisher information. -/
theorem integral_qs_sq (ζ : Tan d) : ∫ x, qs ξ ζ x ^ 2 ∂law ξ.param =
    inner ℝ ζ.vec (act (prec ξ) ζ.vec) + (prec ξ * ζ.mat * prec ξ * ζ.mat).trace / 2 := by
  have hq := PG.qs ξ ζ
  have hY (a b : Fin d) : ζ.mat a b = ζ.mat b a := congrFun (congrFun ζ.mat_transpose b) a
  set b := act (prec ξ) ζ.vec with hb
  set B := prec ξ * ζ.mat with hB
  have hd (x : Vec d) (k : Fin d) : HasLineDerivAt ℝ (qs ξ ζ) (b k + ∑ j, B k j * ys ξ x j) x
      (EuclideanSpace.single k 1) := by
    have := line_qs (ξ := ξ) ζ x (EuclideanSpace.single k 1)
    rwa [inner_single, act_add, ← act_mul] at this
  have hd' (k : Fin d) : PG fun x => b k + ∑ j, B k j * ys ξ x j :=
    (PG.const _).add (PG.sum _ fun j => (PG.ys ξ j).const_mul _)
  have h1 (k : Fin d) : ∫ x, qs ξ ζ x * ys ξ x k ∂law ξ.param = b k := by
    rw [← stein_entry hξ hq (hd' k) k fun x => hd x k,
      integral_add (integrable_const _)
        ((PG.sum _ fun j => (PG.ys ξ j).const_mul (B k j)).integrable_law _)]
    have := integral_sum_ys hξ (WithLp.toLp 2 (B k))
    simp only at this
    rw [this]; simp
  have h2 (k l : Fin d) : ∫ x, qs ξ ζ x * (ys ξ x k * ys ξ x l - prec ξ k l) ∂law ξ.param =
      (B * prec ξ) k l := by
    rw [← stein_two hξ hq (hd' k) k l fun x => hd x k]
    simp only [add_mul, Finset.sum_mul]
    have h3 (j : Fin d) := ((PG.ys ξ j).const_mul (B k j)).mul (PG.ys ξ l)
    rw [integral_add (((PG.ys ξ l).const_mul (b k)).integrable_law _)
      ((PG.sum _ h3).integrable_law _), integral_const_mul, integral_ys hξ, mul_zero, zero_add,
      integral_finsetSum _ fun j _ => (h3 j).integrable_law _, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, integral_ys_mul hξ]
  simp_rw [pow_two]
  rw [expect_mul_qs hq, inner_eq_sum]
  simp_rw [h1, h2]
  rw [trace_mul_sum, div_eq_inv_mul]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hY i j, mul_comm]

end Moments

/-! ### The band estimates -/

theorem abs_inner_act_le {G : Mat d} (hG : Gᵀ = G) {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ v : Vec d, 0 ≤ inner ℝ v (act G v)) (h1 : ∀ v : Vec d, inner ℝ v (act G v) ≤ b * ‖v‖ ^ 2)
    (v w : Vec d) : |inner ℝ v (act G w)| ≤ b * ‖v‖ * ‖w‖ := by
  have hd := discrim_le_zero (a := inner ℝ w (act G w)) (b := 2 * inner ℝ v (act G w))
    (c := inner ℝ v (act G v)) fun t => by
      have h2 := h0 (v + t • w)
      simp only [act_add, act_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial] at h2
      rw [inner_symm hG w v] at h2
      linarith
  rw [discrim] at hd
  have hp := mul_le_mul (h1 v) (h1 w) (h0 w) (by positivity)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith

theorem norm_act_le {G : Mat d} (hG : Gᵀ = G) {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ v : Vec d, 0 ≤ inner ℝ v (act G v)) (h1 : ∀ v : Vec d, inner ℝ v (act G v) ≤ b * ‖v‖ ^ 2)
    (v : Vec d) : ‖act G v‖ ≤ b * ‖v‖ := by
  have h := abs_inner_act_le hG hb h0 h1 (act G v) v
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  rcases (norm_nonneg (act G v)).eq_or_lt with h2 | h2
  · rw [← h2]; positivity
  · refine le_of_mul_le_mul_left ?_ h2
    linarith

theorem abs_trace_le {A B : Mat d} {a b : ℝ} (hA : frobSq A ≤ a ^ 2) (hB : frobSq B ≤ b ^ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |(A * B).trace| ≤ a * b := by
  refine abs_le_of_sq_le_sq ((trace_mul_sq_le A B).trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul hA hB (frobSq_nonneg _) (sq_nonneg _)

/-- Left multiplication by a matrix of operator norm at most `c`. -/
theorem frobSq_mul_le_sq {A B : Mat d} {c b : ℝ} (hA : ∀ v, ‖act A v‖ ≤ c * ‖v‖)
    (hB : frobSq B ≤ b ^ 2) : frobSq (A * B) ≤ (c * b) ^ 2 := by
  have h : ∀ v, ‖act A v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := fun v => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA v) 2
  refine (frobSq_mul_le h B).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)

theorem frobSq_mul_le_sq' {A B : Mat d} {c b : ℝ} (hA : ∀ v, ‖act A v‖ ≤ c * ‖v‖)
    (hAs : Aᵀ = A) (hB : frobSq B ≤ b ^ 2) : frobSq (B * A) ≤ (c * b) ^ 2 := by
  rw [← frobSq_transpose, Matrix.transpose_mul, hAs]
  exact frobSq_mul_le_sq hA (by rwa [frobSq_transpose])

theorem norm_act_frob {A : Mat d} {a : ℝ} (ha : 0 ≤ a) (hA : frobSq A ≤ a ^ 2) (v : Vec d) :
    ‖act A v‖ ≤ a * ‖v‖ := by
  refine (abs_le_of_sq_le_sq' ((norm_act_sq_le A v).trans ?_) (by positivity)).2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)

/-- Pointwise Hessian bounds. -/
theorem hess_facts (h : Normalized V α β) (x : Vec d) :
    (∀ v w : Vec d, |inner ℝ v (act (hess V x) w)| ≤ β * ‖v‖ * ‖w‖) ∧
      ∀ v : Vec d, ‖act (hess V x) v‖ ≤ β * ‖v‖ := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  have hs : (hess V x)ᵀ = hess V x := h.hess_isSymm x
  have h1 := (smul_one_le_iff hs).1 (h.bounds x).1
  have h2 := (le_smul_one_iff hs).1 (h.bounds x).2
  have h0 : ∀ v : Vec d, 0 ≤ inner ℝ v (act (hess V x) v) := fun v =>
    (mul_nonneg h.pos.le (sq_nonneg _)).trans (h1 v)
  exact ⟨abs_inner_act_le hs hβ h0 h2, norm_act_le hs hβ h0 h2⟩

/-- `½ I ≼ C` bounds the precision by `2`. -/
theorem prec_facts {ξ : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) :
    ξ.param.2.PosDef ∧ (∀ v : Vec d, ‖act (prec ξ) v‖ ≤ 2 * ‖v‖) ∧
      prec ξ ≤ (2 : ℝ) • (1 : Mat d) := by
  have hξ := posDef_of_lower (by norm_num : (0 : ℝ) < 1 / 2) h₁
  have h2 := (smul_one_le_iff (param_symm ξ)).1 h₁
  have h3 (v : Vec d) : ‖act (prec ξ) v‖ ≤ 2 * ‖v‖ := by
    have h4 : act ξ.param.2 (act (prec ξ) v) = v := by
      rw [← act_mul, prec, Matrix.mul_nonsing_inv _ hξ.det_pos.ne'.isUnit, act_one]
    have h5 := h2 (act (prec ξ) v)
    rw [h4] at h5
    have h6 := h5.trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (act (prec ξ) v)).eq_or_lt with h7 | h7
    · rw [← h7]; positivity
    · refine le_of_mul_le_mul_left ?_ h7
      linarith
  refine ⟨hξ, h3, (le_smul_one_iff (prec_symm ξ)).2 fun v => (real_inner_le_norm _ _).trans ?_⟩
  nlinarith [h3 v, norm_nonneg v]

theorem trace_prec_gram_le {ξ : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (B : Mat d) :
    (prec ξ * (Bᵀ * B)).trace ≤ 2 * frobSq B := by
  have h0 : 0 ≤ Bᵀ * B := by
    have := Matrix.posSemidef_conjTranspose_mul_self B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this.nonneg
  have := trace_mul_mono (prec_facts h₁).2.2 h0
  rwa [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, ← frobSq_eq_trace] at this

section Band

variable {ξ : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2)

include h₁

theorem qs_sq_le (ζ : Tan d) :
    ∫ x, qs ξ ζ x ^ 2 ∂law ξ.param ≤ 2 * ‖ζ.vec‖ ^ 2 + 2 * frobSq ζ.mat := by
  obtain ⟨hξ, hP, hP'⟩ := prec_facts h₁
  have h0 := frobSq_nonneg ζ.mat
  have h1 := (le_smul_one_iff (prec_symm ξ)).1 hP' ζ.vec
  have hY : frobSq ζ.mat ≤ √(frobSq ζ.mat) ^ 2 := (Real.sq_sqrt h0).ge
  have h2 := frobSq_mul_le_sq' hP (prec_symm ξ) (frobSq_mul_le_sq hP hY)
  have h3 := (abs_le.1 (abs_trace_le h2 hY (by positivity) (by positivity))).2
  rw [integral_qs_sq hξ]
  nlinarith [Real.sq_sqrt h0]

omit h₁ in
theorem pp_eq (ξ η : Tan d) (x : Vec d) :
    pp ξ η x = η.vec + act ((2⁻¹ : ℝ) • η.mat) (ys ξ x) := by rw [pp, smul_act]

omit h₁ in
theorem frobSq_half (M : Mat d) : frobSq ((2⁻¹ : ℝ) • M) = frobSq M / 4 := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring

theorem pp_sq_le (η : Tan d) : ∫ x, ‖pp ξ η x‖ ^ 2 ∂law ξ.param ≤ ‖η‖ ^ 2 := by
  have h := trace_prec_gram_le h₁ ((2⁻¹ : ℝ) • η.mat)
  simp_rw [pp_eq]
  rw [integral_affine_sq (prec_facts h₁).1, Tan.norm_sq]
  rw [frobSq_half] at h
  linarith

theorem pp_four_le (η : Tan d) : ∫ x, (‖pp ξ η x‖ ^ 2) ^ 2 ∂law ξ.param ≤ 3 * (‖η‖ ^ 2) ^ 2 := by
  have h2 := trace_prec_gram_le h₁ ((2⁻¹ : ℝ) • η.mat)
  have hξ := (prec_facts h₁).1
  have hn := Tan.norm_sq η
  have h0 : 0 ≤ (prec ξ * (((2⁻¹ : ℝ) • η.mat)ᵀ * ((2⁻¹ : ℝ) • η.mat))).trace := by
    have := integral_affine_sq hξ 0 ((2⁻¹ : ℝ) • η.mat)
    rw [norm_zero] at this
    have h3 : 0 ≤ ∫ x, ‖0 + act ((2⁻¹ : ℝ) • η.mat) (ys ξ x)‖ ^ 2 ∂law ξ.param :=
      integral_nonneg fun x => sq_nonneg _
    linarith
  simp_rw [pp_eq]
  have hB0 := frobSq_half η.mat
  generalize (2⁻¹ : ℝ) • η.mat = B at *
  set N := ‖η.vec‖ ^ 2 + (prec ξ * (Bᵀ * B)).trace with hN
  have hs : (Bᵀ * B)ᵀ = Bᵀ * B := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  set δ : Tan d := Tan.mk ((2 : ℝ) • act Bᵀ η.vec) ((2 : ℝ) • (Bᵀ * B)) with hδ
  have hδm : δ.mat = (2 : ℝ) • (Bᵀ * B) := Tan.mat_mk (by rw [Matrix.transpose_smul, hs])
  have hδv : δ.vec = (2 : ℝ) • act Bᵀ η.vec := rfl
  have e (x : Vec d) : ‖η.vec + act B (ys ξ x)‖ ^ 2 = N + qs ξ δ x := by
    rw [affine_sq, qs_eq_sum, hδm, hδv, Matrix.mul_smul, Matrix.trace_smul, hN]
    simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  have hq := PG.qs ξ δ
  have e2 : ∫ x, (‖η.vec + act B (ys ξ x)‖ ^ 2) ^ 2 ∂law ξ.param =
      N ^ 2 + ∫ x, qs ξ δ x ^ 2 ∂law ξ.param := by
    have e3 (x : Vec d) : (‖η.vec + act B (ys ξ x)‖ ^ 2) ^ 2 =
        N ^ 2 + 2 * N * qs ξ δ x + qs ξ δ x ^ 2 := by rw [e]; ring
    simp_rw [e3]
    rw [integral_add (((PG.const _).add (hq.const_mul _)).integrable_law _) (hq.sq.integrable_law _),
      integral_add (integrable_const _) ((hq.const_mul _).integrable_law _), integral_const_mul,
      integral_qs hξ]
    simp
  have h3 := qs_sq_le h₁ δ
  have hb := frobSq_nonneg B
  have hb2 : frobSq B ≤ √(frobSq B) ^ 2 := (Real.sq_sqrt hb).ge
  have hb3 : frobSq Bᵀ ≤ √(frobSq B) ^ 2 := by rw [frobSq_transpose]; exact hb2
  have h4 : ‖δ.vec‖ ^ 2 ≤ 4 * (frobSq B * ‖η.vec‖ ^ 2) := by
    have := norm_act_sq_le Bᵀ η.vec
    rw [frobSq_transpose] at this
    rw [hδv, norm_smul, mul_pow, Real.norm_of_nonneg zero_le_two]
    linarith
  have h5 : frobSq δ.mat ≤ 4 * frobSq B ^ 2 := by
    have := frobSq_mul_le_sq (norm_act_frob (Real.sqrt_nonneg _) hb3) hb2
    rw [Real.mul_self_sqrt hb] at this
    have e4 : frobSq δ.mat = 4 * frobSq (Bᵀ * B) := by
      rw [hδm]
      simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    linarith
  rw [e2, hn]
  have ha := sq_nonneg ‖η.vec‖
  have h6 : N ≤ ‖η.vec‖ ^ 2 + 2 * frobSq B := by linarith
  have h7 : 0 ≤ N := by positivity
  have h8 : N ^ 2 ≤ (‖η.vec‖ ^ 2 + 2 * frobSq B) ^ 2 := pow_le_pow_left₀ h7 h6 2
  have h9 : frobSq η.mat = 4 * frobSq B := by linarith
  rw [h9]
  nlinarith [mul_nonneg hb ha, mul_nonneg hb hb, mul_nonneg ha ha]

end Band

/-! ### The third derivative along a segment -/

/-- The derivative of `y` in the direction `ζ` at fixed `x`. -/
noncomputable def yd (ξ ζ : Tan d) (x : Vec d) : Vec d :=
  -act (prec ξ) (ζ.vec + act ζ.mat (ys ξ x))

/-- The derivative of the weight `kk` in the direction `ζ` at fixed `x`. -/
noncomputable def kd (V : Vec d → ℝ) (ξ η ζ : Tan d) (x : Vec d) : ℝ :=
  inner ℝ (act η.mat (yd ξ ζ x)) (act (hess V x) (pp ξ η x)) +
    (prec ξ * ζ.mat * prec ξ * (η.mat * hess V x * η.mat)).trace / 4

theorem line_hasDerivAt (ζ : Tan d) (t : ℝ) : HasDerivAt (fun t : ℝ => t • ζ) ζ t := by
  simpa using (hasDerivAt_id t).smul_const ζ

open scoped Matrix.Norms.L2Operator in
theorem ys_hasDerivAt {ζ : Tan d} {t : ℝ} (ht : (t • ζ).param.2.PosDef) (x : Vec d) :
    HasDerivAt (fun t : ℝ => ys (t • ζ) x) (yd (t • ζ) ζ x) t := by
  let T : Mat d →L[ℝ] Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => map_smul _ c A }
  obtain ⟨-, L, h1, h2⟩ := prec_hasFDerivAt ht
  have h3 : HasDerivAt (fun t : ℝ => prec (t • ζ)) (L ζ) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • ζ) t h1 (line_hasDerivAt ζ t)
  have h4 : HasDerivAt (fun t : ℝ => T (prec (t • ζ))) (T (L ζ)) t :=
    T.hasFDerivAt.comp_hasDerivAt t h3
  have h5 : HasDerivAt (fun t : ℝ => x - (t • ζ).vec) (-ζ.vec) t := by
    have := ((hasDerivAt_id t).smul_const ζ.vec).const_sub x
    simpa using this
  refine (h4.clm_apply h5).congr_deriv ?_
  change act (L ζ) (x - (t • ζ).vec) + act (prec (t • ζ)) (-ζ.vec) = _
  rw [h2, neg_act, act_mul, act_mul, yd, act_add, act_neg, ys]
  abel

theorem kk_hasDerivAt (h : Normalized V α β) {ζ : Tan d} {t : ℝ} (ht : (t • ζ).param.2.PosDef)
    (η : Tan d) (x : Vec d) :
    HasDerivAt (fun t : ℝ => kk V (t • ζ) η x) (kd V (t • ζ) η ζ x) t := by
  have h1 : HasDerivAt (fun t : ℝ => pp (t • ζ) η x)
      ((2⁻¹ : ℝ) • act η.mat (yd (t • ζ) ζ x)) t :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) η.mat).hasFDerivAt.comp_hasDerivAt t
      (ys_hasDerivAt ht x)).const_smul (2⁻¹ : ℝ)).const_add η.vec
  have h2 : HasDerivAt (fun t : ℝ => act (hess V x) (pp (t • ζ) η x))
      (act (hess V x) ((2⁻¹ : ℝ) • act η.mat (yd (t • ζ) ζ x))) t :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess V x)).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨L, h3, h4⟩ := trace_prec_hasFDerivAt ht (η.mat * hess V x * η.mat)
  have h5 := h3.comp_hasDerivAt t (line_hasDerivAt ζ t)
  refine ((h1.inner ℝ h2).sub (h5.div_const 4)).congr_deriv ?_
  rw [h4, inner_symm (h.hess_isSymm x) (pp (t • ζ) η x), kd, inner_smul_left]
  simp only [conj_trivial]
  ring

open scoped Matrix.Norms.L2Operator in
theorem ent_hasDerivAt {ζ : Tan d} {t : ℝ} (ht : (t • ζ).param.2.PosDef) (M : Mat d) :
    HasDerivAt (fun t : ℝ => (prec (t • ζ) * M * prec (t • ζ) * M).trace)
      (-2 * (prec (t • ζ) * ζ.mat * prec (t • ζ) * (M * prec (t • ζ) * M)).trace) t := by
  let T : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => A.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c a => by rw [Matrix.trace_smul, RingHom.id_apply] }
  obtain ⟨-, L, h1, h2⟩ := prec_hasFDerivAt ht
  have h3 : HasDerivAt (fun t : ℝ => prec (t • ζ)) (L ζ) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • ζ) t h1 (line_hasDerivAt ζ t)
  have h4 := T.hasFDerivAt.comp_hasDerivAt t (((h3.mul_const M).mul h3).mul_const M)
  refine h4.congr_deriv ?_
  change ((L ζ * M * prec (t • ζ) + prec (t • ζ) * M * L ζ) * M).trace = _
  rw [h2]
  generalize prec (t • ζ) * ζ.mat * prec (t • ζ) = Q
  generalize prec (t • ζ) = P
  have e : (P * M * Q * M).trace = (Q * (M * P * M)).trace := by
    rw [Matrix.mul_assoc (P * M), Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg, e]
  simp only [Matrix.mul_assoc]; ring

theorem pg_kk (h : Normalized V α β) (ξ η : Tan d) : PG (kk V ξ η) := by
  rw [show kk V ξ η = _ from funext (kk_eq_sum V ξ η)]
  exact PG.sum _ fun i => PG.sum _ fun k => ((((pg_hess h i k).const_mul _).add
    ((PG.sum _ fun l => ((pg_hess h i k).mul (PG.ys ξ l)).const_mul _).const_mul _)).add
    ((PG.sum _ fun j => ((pg_hess h i k).mul (PG.ys ξ j)).const_mul _).const_mul _)).add
    (((PG.sum _ fun j => PG.sum _ fun l => ((pg_hess h i k).mul
      (((PG.ys ξ j).mul (PG.ys ξ l)).sub (PG.const _))).const_mul _).const_mul _).const_mul _)

theorem pg_pp (ξ η : Tan d) (i : Fin d) : PG fun x => pp ξ η x i := by
  simp_rw [pp_eq]; exact pg_affine ξ _ _ i

/-- `U ẏ` as an affine function of `y`. -/
theorem act_yd (ξ η ζ : Tan d) (x : Vec d) : act η.mat (yd ξ ζ x) =
    -act η.mat (act (prec ξ) ζ.vec) + act (-(η.mat * (prec ξ * ζ.mat))) (ys ξ x) := by
  rw [yd, act_neg, act_add, act_add, neg_act, act_mul, act_mul]; abel

theorem pg_act_yd (ξ η ζ : Tan d) (i : Fin d) : PG fun x => act η.mat (yd ξ ζ x) i := by
  simp_rw [act_yd]; exact pg_affine ξ _ _ i

theorem pg_kd (h : Normalized V α β) (ξ η ζ : Tan d) : PG (kd V ξ η ζ) := by
  have h1 : PG fun x => inner ℝ (act η.mat (yd ξ ζ x)) (act (hess V x) (pp ξ η x)) := by
    simp_rw [inner_act_sum]
    exact PG.sum _ fun i => PG.sum _ fun j =>
      ((pg_act_yd ξ η ζ i).mul (pg_hess h i j)).mul (pg_pp ξ η j)
  have h2 : PG fun x => (prec ξ * ζ.mat * prec ξ * (η.mat * hess V x * η.mat)).trace := by
    simp_rw [trace_mul_sum]
    refine PG.sum _ fun i => PG.sum _ fun j => PG.const_mul _ ?_
    simp_rw [Matrix.mul_apply]
    exact PG.sum _ fun k => (PG.sum _ fun l => (pg_hess h l k).const_mul _).mul (PG.const _)
  have h3 := h1.add (h2.const_mul 4⁻¹)
  refine ⟨h3.cont.congr fun x => ?_, ?_⟩
  · rw [kd, div_eq_inv_mul]
  · obtain ⟨A, n, hA, hb⟩ := h3.bound
    exact ⟨A, n, hA, fun x => by rw [kd, div_eq_inv_mul]; exact hb x⟩

theorem rough_bounds (h : Normalized V α β) {ξ η ζ : Tan d} {M : ℝ} (hM : 1 ≤ M) (hβ : β ≤ M)
    (hP : frobSq (prec ξ) ≤ M ^ 2) (hξ : ‖ξ.vec‖ ≤ M) (hU : frobSq η.mat ≤ M ^ 2)
    (hu : ‖η.vec‖ ≤ M) (hY : frobSq ζ.mat ≤ M ^ 2) (hw : ‖ζ.vec‖ ≤ M) (x : Vec d) :
    |kk V ξ η x| ≤ 5 * M ^ 9 * (1 + ‖x‖) ^ 2 ∧ |kd V ξ η ζ x| ≤ 5 * M ^ 9 * (1 + ‖x‖) ^ 2 := by
  have hβ0 : 0 ≤ β := h.pos.le.trans h.le
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  obtain ⟨hG1, hG2⟩ := hess_facts h x
  have hG1' (v w : Vec d) : |inner ℝ v (act (hess V x) w)| ≤ M * ‖v‖ * ‖w‖ :=
    (hG1 v w).trans (by gcongr)
  have hG2' (v : Vec d) : ‖act (hess V x) v‖ ≤ M * ‖v‖ := (hG2 v).trans (by gcongr)
  set s := 1 + ‖x‖ with hs
  have hs1 : 1 ≤ s := by linarith [norm_nonneg x]
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have p1 : M ≤ M ^ 3 * s := by
    nlinarith [pow_le_pow_right₀ hM (show 1 ≤ 3 by norm_num),
      mul_le_mul_of_nonneg_left hs1 (pow_nonneg hM0 3)]
  have y1 : ‖ys ξ x‖ ≤ M ^ 2 * s := by
    refine (norm_act_frob hM0 hP _).trans ?_
    have := norm_sub_le x ξ.vec
    nlinarith [norm_nonneg x, mul_nonneg hM0 (norm_nonneg x)]
  have y2 : ‖pp ξ η x‖ ≤ 2 * M ^ 3 * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h1 := (norm_act_frob hM0 hU (ys ξ x)).trans (mul_le_mul_of_nonneg_left y1 hM0)
    have h2 : 0 ≤ M ^ 3 * s := by positivity
    nlinarith
  have y3 : ‖ζ.vec + act ζ.mat (ys ξ x)‖ ≤ 2 * M ^ 3 * s := by
    refine (norm_add_le _ _).trans ?_
    have h1 := (norm_act_frob hM0 hY (ys ξ x)).trans (mul_le_mul_of_nonneg_left y1 hM0)
    nlinarith
  have y4 : ‖act η.mat (yd ξ ζ x)‖ ≤ 2 * M ^ 5 * s := by
    refine (norm_act_frob hM0 hU _).trans ?_
    rw [yd, norm_neg]
    have h1 := (norm_act_frob hM0 hP _).trans (mul_le_mul_of_nonneg_left y3 hM0)
    exact (mul_le_mul_of_nonneg_left h1 hM0).trans (le_of_eq (by ring))
  have t1 : frobSq (η.mat * hess V x * η.mat) ≤ (M * (M * M)) ^ 2 := by
    rw [Matrix.mul_assoc]
    exact frobSq_mul_le_sq (norm_act_frob hM0 hU) (frobSq_mul_le_sq hG2' hU)
  have t2 : frobSq (prec ξ * ζ.mat * prec ξ) ≤ (M * (M * M)) ^ 2 := by
    rw [Matrix.mul_assoc]
    exact frobSq_mul_le_sq (norm_act_frob hM0 hP) (frobSq_mul_le_sq (norm_act_frob hM0 hY) hP)
  have t3 := abs_trace_le hP t1 hM0 (by positivity)
  have t4 := abs_trace_le t2 t1 (by positivity) (by positivity)
  have q1 : M ^ 4 ≤ M ^ 9 * s ^ 2 := by
    nlinarith [pow_le_pow_right₀ hM (show 4 ≤ 9 by norm_num), one_le_pow₀ hs1 (n := 2),
      pow_nonneg hM0 9]
  have q2 : M ^ 6 ≤ M ^ 9 * s ^ 2 := by
    nlinarith [pow_le_pow_right₀ hM (show 6 ≤ 9 by norm_num), one_le_pow₀ hs1 (n := 2),
      pow_nonneg hM0 9]
  have q3 : M ^ 7 * s ^ 2 ≤ M ^ 9 * s ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (by positivity)
  constructor
  · have h1 : M * ‖pp ξ η x‖ * ‖pp ξ η x‖ ≤ M * (2 * M ^ 3 * s) * (2 * M ^ 3 * s) := by gcongr
    have h2 := (hG1' (pp ξ η x) (pp ξ η x)).trans h1
    rw [kk]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : 0 ≤ M ^ 4 := by positivity
    nlinarith
  · have h1 : M * ‖act η.mat (yd ξ ζ x)‖ * ‖pp ξ η x‖ ≤
        M * (2 * M ^ 5 * s) * (2 * M ^ 3 * s) := by gcongr
    have h2 := (hG1' (act η.mat (yd ξ ζ x)) (pp ξ η x)).trans h1
    rw [kd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : 0 ≤ M ^ 6 := by positivity
    nlinarith

/-! ### Lemma D.4 -/

/-- The diagonal second derivative of the objective. -/
noncomputable def phi (V : Vec d → ℝ) (ξ η : Tan d) : ℝ :=
  ∫ x, kk V ξ η x ∂law ξ.param + (prec ξ * η.mat * prec ξ * η.mat).trace / 2

theorem phi_hasDerivAt (h : Normalized V α β) {ζ : Tan d} {t : ℝ} (ht : (t • ζ).param.2.PosDef)
    (η : Tan d) : HasDerivAt (fun t : ℝ => phi V (t • ζ) η)
      (∫ x, (kd V (t • ζ) η ζ x + kk V (t • ζ) η x * qs (t • ζ) ζ x) ∂law (t • ζ).param -
        (prec (t • ζ) * ζ.mat * prec (t • ζ) * (η.mat * prec (t • ζ) * η.mat)).trace) t := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  have hc : Continuous fun t : ℝ => t • ζ := by fun_prop
  set M := 1 + β + √(frobSq (prec (t • ζ)) + 1) + (‖(t • ζ).vec‖ + 1) + √(frobSq η.mat) + ‖η.vec‖ +
    √(frobSq ζ.mat) + ‖ζ.vec‖ with hM
  have r1 := Real.sqrt_nonneg (frobSq (prec (t • ζ)) + 1)
  have r2 := Real.sqrt_nonneg (frobSq η.mat)
  have r3 := Real.sqrt_nonneg (frobSq ζ.mat)
  have r4 := norm_nonneg (t • ζ).vec
  have r5 := norm_nonneg η.vec
  have r6 := norm_nonneg ζ.vec
  have hs {a b : ℝ} (ha : 0 ≤ a) (hab : √a ≤ b) : a ≤ b ^ 2 := by
    rw [← Real.sq_sqrt ha]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hab 2
  have h1 : ∀ᶠ s in 𝓝 t, frobSq (prec (s • ζ)) < frobSq (prec (t • ζ)) + 1 :=
    (ContinuousAt.comp (f := fun s : ℝ => s • ζ) (x := t)
      (frobSq_continuous.continuousAt.comp (prec_continuousAt ht))
      hc.continuousAt).eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ s in 𝓝 t, ‖(s • ζ).vec‖ < ‖(t • ζ).vec‖ + 1 :=
    ((vec_continuous.comp hc).norm.continuousAt).eventually_lt_const (lt_add_one _)
  have hM1 : 1 ≤ M := by linarith
  have hb : ∀ᶠ s in 𝓝 t, ∀ x, |kk V (s • ζ) η x| ≤ 5 * M ^ 9 * (1 + ‖x‖) ^ 2 ∧
      |kd V (s • ζ) η ζ x| ≤ 5 * M ^ 9 * (1 + ‖x‖) ^ 2 := by
    filter_upwards [h1, h2] with s h3 h4 x
    exact rough_bounds h hM1 (by linarith)
      (h3.le.trans (hs (by have := frobSq_nonneg (prec (t • ζ)); linarith) (by linarith)))
      (by linarith) (hs (frobSq_nonneg _) (by linarith)) (by linarith)
      (hs (frobSq_nonneg _) (by linarith)) (by linarith) x
  have hp : ∀ᶠ s in 𝓝 t, (s • ζ).param.2.PosDef := hc.continuousAt.eventually (posDef_eventually ht)
  obtain ⟨L, h3, h4⟩ := expect_hasFDerivAt (ξ := fun s : ℝ => s • ζ) (e₀ := t)
    (F := fun s x => kk V (s • ζ) η x)
    (F' := fun s x => ContinuousLinearMap.toSpanSingleton ℝ (kd V (s • ζ) η ζ x))
    (A := 5 * M ^ 9) (n := 2) ht (by positivity)
    (by have : ContDiff ℝ 1 fun s : ℝ => s • ζ := by fun_prop
        exact this.contDiffAt)
    (by filter_upwards [hb, hp] with s h5 h6 x
        exact ⟨(kk_hasDerivAt h h6 η x).hasFDerivAt, (h5 x).1, by
          rw [ContinuousLinearMap.norm_toSpanSingleton]; exact (h5 x).2⟩)
    (.of_forall fun s => (pg_kk h _ _).cont)
    (fun v => by
      simp only [ContinuousLinearMap.toSpanSingleton_apply]
      exact (pg_kd h (t • ζ) η ζ).cont.const_smul v)
    (by
      have : Continuous fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a :=
        ContinuousLinearMap.toSpanSingletonCLE.continuous
      exact (this.comp (pg_kd h _ _ _).cont).aestronglyMeasurable)
  have h5 := h3.hasDerivAt
  rw [h4 1, show fderiv ℝ (fun s : ℝ => s • ζ) t 1 = ζ by
    rw [fderiv_apply_one_eq_deriv]; exact (line_hasDerivAt ζ t).deriv] at h5
  refine (h5.add ((ent_hasDerivAt ht η.mat).div_const 2)).congr_deriv ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  ring

theorem kk_le (h : Normalized V α β) {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η : Tan d) (x : Vec d) :
    |kk V ξ η x| ≤ β * (‖pp ξ η x‖ ^ 2 + ‖η‖ ^ 2) := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  obtain ⟨hG1, hG2⟩ := hess_facts h x
  have hU0 := frobSq_nonneg η.mat
  have hU : frobSq η.mat ≤ √(frobSq η.mat) ^ 2 := (Real.sq_sqrt hU0).ge
  have h2 := abs_trace_le (frobSq_mul_le_sq hP hU) (frobSq_mul_le_sq hG2 hU) (by positivity)
    (by positivity)
  have h3 : (prec ξ * (η.mat * hess V x * η.mat)) = prec ξ * η.mat * (hess V x * η.mat) := by
    simp only [Matrix.mul_assoc]
  have h4 := hG1 (pp ξ η x) (pp ξ η x)
  have h5 := frobSq_mat_le η
  rw [kk, h3]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h6 : 2 * √(frobSq η.mat) * (β * √(frobSq η.mat)) = 2 * β * frobSq η.mat := by
    linear_combination 2 * β * Real.sq_sqrt hU0
  have h7 := mul_le_mul_of_nonneg_left h5 hβ
  rw [h6] at h2
  nlinarith

/-- Frobenius norms `a` of `U` and `c` of `Y` in terms of `‖η‖` and `‖ζ‖`. -/
theorem frob_norms (η : Tan d) : ∃ a : ℝ, 0 ≤ a ∧ a ^ 2 = frobSq η.mat ∧ a ^ 2 ≤ 2 * ‖η‖ ^ 2 ∧
    a ≤ 1.4143 * ‖η‖ ∧ ‖η‖ ^ 2 = ‖η.vec‖ ^ 2 + a ^ 2 / 2 := by
  have h1 := Real.sq_sqrt (frobSq_nonneg η.mat)
  have h2 : √(frobSq η.mat) ^ 2 ≤ 2 * ‖η‖ ^ 2 := by rw [h1]; exact frobSq_mat_le η
  refine ⟨_, Real.sqrt_nonneg _, h1, h2, ?_, by rw [h1]; exact Tan.norm_sq η⟩
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [sq_nonneg ‖η‖]

theorem density_term (h : Normalized V α β) {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η ζ : Tan d) :
    |∫ x, kk V ξ η x * qs ξ ζ x ∂law ξ.param| ≤ 5 * β * ‖ζ‖ * ‖η‖ ^ 2 := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have hPs := prec_symm ξ
  obtain ⟨a, ha0, ha2, han, -, -⟩ := frob_norms η
  obtain ⟨c, hc0, hc2, hcz, hcz', hzn⟩ := frob_norms ζ
  set z := ‖ζ‖ with hz
  set n := ‖η‖ ^ 2 with hn
  have hz0 : 0 ≤ z := norm_nonneg _
  have hn0 : 0 ≤ n := sq_nonneg _
  have hkk := pg_kk h ξ η
  have hq := PG.qs ξ ζ
  have hpn : PG fun x => ‖pp ξ η x‖ := PG.norm (pg_pp ξ η)
  have h2 : ∫ x, kk V ξ η x ^ 2 ∂law ξ.param ≤ β ^ 2 * (6 * n ^ 2) := by
    have h3 : ∫ x, kk V ξ η x ^ 2 ∂law ξ.param ≤
        ∫ x, β ^ 2 * ((‖pp ξ η x‖ ^ 2) ^ 2 + (2 * n * ‖pp ξ η x‖ ^ 2 + n ^ 2)) ∂law ξ.param := by
      refine integral_mono (hkk.sq.integrable_law _) (((hpn.sq.sq.add
        ((hpn.sq.const_mul _).add (PG.const _))).const_mul _).integrable_law _) fun x => ?_
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (kk_le h h₁ η x) 2
      rw [sq_abs] at h4
      exact h4.trans (le_of_eq (by ring))
    refine h3.trans ?_
    rw [integral_const_mul, integral_add (hpn.sq.sq.integrable_law _)
      (((hpn.sq.const_mul _).add (PG.const _)).integrable_law _),
      integral_add ((hpn.sq.const_mul _).integrable_law _) (integrable_const _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have h5 := pp_four_le h₁ η
    have h6 := mul_le_mul_of_nonneg_left (pp_sq_le h₁ η) (by positivity : 0 ≤ 2 * n)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    nlinarith
  have h3 : ∫ x, qs ξ ζ x ^ 2 ∂law ξ.param ≤ 4 * z ^ 2 := by
    have := qs_sq_le h₁ ζ
    rw [← hc2] at this
    nlinarith [sq_nonneg c]
  have h4 := cauchy_schwarz (hkk.sq.integrable_law ξ.param) (hq.sq.integrable_law _)
    ((hkk.mul hq).integrable_law _)
  refine abs_le_of_sq_le_sq (h4.trans ((mul_le_mul h2 h3 (integral_nonneg fun x => sq_nonneg _)
    (by positivity)).trans ?_)) (by positivity)
  have : 0 ≤ β ^ 2 * z ^ 2 * n ^ 2 := by positivity
  nlinarith

theorem yd_sq_le {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η ζ : Tan d) :
    ∫ x, ‖act η.mat (yd ξ ζ x)‖ ^ 2 ∂law ξ.param ≤ 32 * ‖η‖ ^ 2 * ‖ζ‖ ^ 2 := by
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have hPs := prec_symm ξ
  obtain ⟨a, ha0, ha2, han, -, -⟩ := frob_norms η
  obtain ⟨c, hc0, hc2, hcz, hcz', hzn⟩ := frob_norms ζ
  set z := ‖ζ‖ with hz
  set n := ‖η‖ ^ 2 with hn
  have hz0 : 0 ≤ z := norm_nonneg _
  have hn0 : 0 ≤ n := sq_nonneg _
  simp_rw [act_yd]
  rw [integral_affine_sq hξ]
  have h3 := trace_prec_gram_le h₁ (-(η.mat * (prec ξ * ζ.mat)))
  have h4 : frobSq (-(η.mat * (prec ξ * ζ.mat))) ≤ (a * (2 * c)) ^ 2 := by
    rw [show frobSq (-(η.mat * (prec ξ * ζ.mat))) = frobSq (η.mat * (prec ξ * ζ.mat)) by
      simp [frobSq]]
    exact frobSq_mul_le_sq (norm_act_frob ha0 ha2.ge) (frobSq_mul_le_sq hP hc2.ge)
  have h5 : ‖-act η.mat (act (prec ξ) ζ.vec)‖ ^ 2 ≤ (a * (2 * ‖ζ.vec‖)) ^ 2 := by
    rw [norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_act_frob ha0 ha2.ge _).trans
      (mul_le_mul_of_nonneg_left (hP _) ha0)) 2
  have h6 : 4 * ‖ζ.vec‖ ^ 2 + 8 * c ^ 2 ≤ 16 * z ^ 2 := by nlinarith [sq_nonneg ‖ζ.vec‖]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg a)
  have h8 := mul_le_mul_of_nonneg_right han (by positivity : 0 ≤ 16 * z ^ 2)
  nlinarith

theorem kd_le (h : Normalized V α β) {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η ζ : Tan d) (x : Vec d) :
    |kd V ξ η ζ x| ≤ β * (‖act η.mat (yd ξ ζ x)‖ * ‖pp ξ η x‖) + 3 * β * ‖ζ‖ * ‖η‖ ^ 2 := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have hPs := prec_symm ξ
  obtain ⟨a, ha0, ha2, han, -, -⟩ := frob_norms η
  obtain ⟨c, hc0, hc2, hcz, hcz', hzn⟩ := frob_norms ζ
  set z := ‖ζ‖ with hz
  set n := ‖η‖ ^ 2 with hn
  have hz0 : 0 ≤ z := norm_nonneg _
  have hn0 : 0 ≤ n := sq_nonneg _
  obtain ⟨hG1, hG2⟩ := hess_facts h x
  have t1 : frobSq (η.mat * hess V x * η.mat) ≤ (a * (β * a)) ^ 2 := by
    rw [Matrix.mul_assoc]
    exact frobSq_mul_le_sq (norm_act_frob ha0 ha2.ge) (frobSq_mul_le_sq hG2 ha2.ge)
  have t2 : frobSq (prec ξ * ζ.mat * prec ξ) ≤ (2 * (2 * c)) ^ 2 :=
    frobSq_mul_le_sq' hP hPs (frobSq_mul_le_sq hP hc2.ge)
  have t3 := abs_trace_le t2 t1 (by positivity) (by positivity)
  have t4 := hG1 (act η.mat (yd ξ ζ x)) (pp ξ η x)
  rw [kd]
  refine (abs_add_le _ _).trans (add_le_add (t4.trans (le_of_eq (by ring))) ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have t5 : c * a ^ 2 ≤ 1.4143 * z * (2 * n) := mul_le_mul hcz' han (sq_nonneg _) (by positivity)
  have t6 := mul_le_mul_of_nonneg_left t5 hβ
  have : 0 ≤ β * z * n := by positivity
  nlinarith

theorem weight_term (h : Normalized V α β) {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η ζ : Tan d) :
    |∫ x, kd V ξ η ζ x ∂law ξ.param| ≤ 9 * β * ‖ζ‖ * ‖η‖ ^ 2 := by
  have h2 := yd_sq_le h₁ η ζ
  have h5 := kd_le h h₁ η ζ
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  set z := ‖ζ‖ with hz
  set n := ‖η‖ ^ 2 with hn
  have hz0 : 0 ≤ z := norm_nonneg _
  have hn0 : 0 ≤ n := sq_nonneg _
  have hpn : PG fun x => ‖pp ξ η x‖ := PG.norm (pg_pp ξ η)
  have hyn : PG fun x => ‖act η.mat (yd ξ ζ x)‖ := PG.norm (pg_act_yd ξ η ζ)
  have h3 := cauchy_schwarz (hyn.sq.integrable_law ξ.param) (hpn.sq.integrable_law _)
    ((hyn.mul hpn).integrable_law _)
  have h4 : ∫ x, ‖act η.mat (yd ξ ζ x)‖ * ‖pp ξ η x‖ ∂law ξ.param ≤ 6 * z * n := by
    refine (abs_le_of_sq_le_sq' (h3.trans ((mul_le_mul h2 (pp_sq_le h₁ η)
      (integral_nonneg fun x => sq_nonneg _) (by positivity)).trans ?_)) (by positivity)).2
    have : 0 ≤ z ^ 2 * n ^ 2 := by positivity
    nlinarith
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    ((pg_kd h ξ η ζ).integrable_law _).abs
    ((((hyn.mul hpn).const_mul β).add (PG.const _)).integrable_law _) h5).trans ?_)
  rw [integral_add (((hyn.mul hpn).const_mul β).integrable_law _) (integrable_const _),
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have := mul_le_mul_of_nonneg_left h4 hβ
  linarith

theorem entropy_term {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η ζ : Tan d) :
    |(prec ξ * ζ.mat * prec ξ * (η.mat * prec ξ * η.mat)).trace| ≤ 23 * ‖ζ‖ * ‖η‖ ^ 2 := by
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have hPs := prec_symm ξ
  obtain ⟨a, ha0, ha2, han, -, -⟩ := frob_norms η
  obtain ⟨c, hc0, hc2, hcz, hcz', hzn⟩ := frob_norms ζ
  set z := ‖ζ‖ with hz
  set n := ‖η‖ ^ 2 with hn
  have hz0 : 0 ≤ z := norm_nonneg _
  have hn0 : 0 ≤ n := sq_nonneg _
  have t1 : frobSq (η.mat * prec ξ * η.mat) ≤ (a * (2 * a)) ^ 2 := by
    rw [Matrix.mul_assoc]
    exact frobSq_mul_le_sq (norm_act_frob ha0 ha2.ge) (frobSq_mul_le_sq hP ha2.ge)
  have t2 : frobSq (prec ξ * ζ.mat * prec ξ) ≤ (2 * (2 * c)) ^ 2 :=
    frobSq_mul_le_sq' hP hPs (frobSq_mul_le_sq hP hc2.ge)
  have t3 := abs_trace_le t2 t1 (by positivity) (by positivity)
  have t5 : c * a ^ 2 ≤ 1.4143 * z * (2 * n) := mul_le_mul hcz' han (sq_nonneg _) (by positivity)
  have : 0 ≤ z * n := by positivity
  nlinarith

theorem third_bound (h : Normalized V α β) {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (η ζ : Tan d) :
    |∫ x, (kd V ξ η ζ x + kk V ξ η x * qs ξ ζ x) ∂law ξ.param -
      (prec ξ * ζ.mat * prec ξ * (η.mat * prec ξ * η.mat)).trace| ≤
        (14 * β + 23) * ‖ζ‖ * ‖η‖ ^ 2 := by
  have b1 := abs_le.1 (density_term h h₁ η ζ)
  have b2 := abs_le.1 (weight_term h h₁ η ζ)
  have b3 := abs_le.1 (entropy_term h₁ η ζ)
  rw [integral_add ((pg_kd h ξ η ζ).integrable_law _)
    (((pg_kk h ξ η).mul (PG.qs ξ ζ)).integrable_law _), abs_le]
  constructor <;> linarith

/-- The covariance band is star-shaped about the optimizer. -/
theorem band_segment {ξ : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 / 2 : ℝ) • (1 : Mat d) ≤ (t • ξ).param.2 := by
  rw [smul_one_le_iff (param_symm _)] at h₁ ⊢
  intro v
  have e : (t • ξ).param.2 = (1 - t) • (1 : Mat d) + t • ξ.param.2 := by
    change 1 + t • ξ.mat = (1 - t) • (1 : Mat d) + t • (1 + ξ.mat)
    module
  rw [e, add_act, smul_act, smul_act, act_one, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_left (h₁ v) ht.1, sq_nonneg ‖v‖, ht.2,
    mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg ‖v‖)]

theorem one_le_beta [NeZero d] (h : Normalized V α β) (ho : IsOptimal V (0, 1)) : 1 ≤ β := by
  have h1 := (optimal_stationary h ho).2
  have h2 := (meanHess_bounds h (0, 1)).2
  rw [← h1] at h2
  simp only [inv_one] at h2
  have h3 := (Matrix.le_iff.1 h2).diag_nonneg (i := (0 : Fin d))
  simpa using h3

/-- A symmetric operator is bounded by its quadratic form. -/
theorem opNorm_le_of_symm {A : Tan d →L[ℝ] Tan d} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ v w, inner ℝ (A v) w = inner ℝ (A w) v) (hq : ∀ v, |inner ℝ (A v) v| ≤ K * ‖v‖ ^ 2) :
    ‖A‖ ≤ K := by
  refine A.opNorm_le_bound hK fun v => ?_
  rcases (norm_nonneg (A v)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  rcases (norm_nonneg v).eq_or_lt with h1 | h1
  · rw [norm_eq_zero.1 h1.symm, map_zero, norm_zero, mul_zero]
  -- test against `w = (‖v‖ / ‖A v‖) A v`, which has the norm of `v`
  set w := (‖v‖ / ‖A v‖) • A v with hw
  have hwn : ‖w‖ = ‖v‖ := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h2 : inner ℝ (A v) w = ‖v‖ * ‖A v‖ := by
    rw [hw, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have h3 := (abs_le.1 (hq (v + w))).2
  have h4 := (abs_le.1 (hq (v - w))).1
  have h5 := parallelogram_law_with_norm ℝ v w
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h3 h4
  rw [hs w v, h2] at h3 h4
  have h6 : ‖v‖ * ‖A v‖ ≤ K * ‖v‖ ^ 2 := by
    have h7 : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 4 * ‖v‖ ^ 2 := by rw [hwn] at h5; linarith
    have h8 : K * ‖v + w‖ ^ 2 + K * ‖v - w‖ ^ 2 = K * (4 * ‖v‖ ^ 2) := by rw [← mul_add, h7]
    linarith
  refine le_of_mul_le_mul_left ?_ h1
  linarith

theorem variation_bound (h : Normalized V α β) {ξ : Tan d}
    (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2) (hβ : 1 ≤ β) :
    ‖fderiv ℝ (gradient (objT V)) ξ - fderiv ℝ (gradient (objT V)) 0‖ ≤ 64 * β * ‖ξ‖ := by
  have hξ := (prec_facts h₁).1
  obtain ⟨D₁, d1, e1⟩ := JJ_hasFDerivAt h hξ
  obtain ⟨D₀, d0, e0⟩ := JJ_hasFDerivAt h zero_posDef
  rw [(d1.congr_of_eventuallyEq (gradient_eventually h hξ)).fderiv,
    (d0.congr_of_eventuallyEq (gradient_eventually h zero_posDef)).fderiv]
  have hdiag {ξ' : Tan d} (h' : ξ'.param.2.PosDef) (η : Tan d) :
      ∫ x, ff V η x * qs ξ' η x ∂law ξ'.param + (prec ξ' * η.mat * prec ξ' * η.mat).trace / 2 =
        phi V ξ' η := by rw [integral_ff_qs h h', phi]
  refine opNorm_le_of_symm (by positivity) (fun v w => ?_) fun η => ?_
  · rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, deriv_symm h hξ d1,
      deriv_symm h zero_posDef d0]
  · rw [sub_apply, inner_sub_left, e1, e0, hdiag hξ, hdiag zero_posDef]
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => phi V (t • ξ) η)
      (C := (14 * β + 23) * ‖ξ‖ * ‖η‖ ^ 2)
      (fun t ht => (phi_hasDerivAt h (prec_facts (band_segment h₁ ht)).1 η).hasDerivWithinAt)
      fun t ht => third_bound h (band_segment h₁ (Set.Ico_subset_Icc_self ht)) η ξ
    simp only [one_smul, zero_smul, Real.norm_eq_abs] at h2
    refine h2.trans ?_
    have : 0 ≤ ‖ξ‖ * ‖η‖ ^ 2 := by positivity
    nlinarith

end HessianVariationAux

open HessianVariationAux

/-- The gradient of the objective in the fixed inner product (6.1): `(-g, H - C⁻¹)`. -/
theorem objT_gradient (hV : UniformCurvature V) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    HasGradientAt (objT V) (Tan.mk (-score V ξ.param) (meanHess V ξ.param - ξ.param.2⁻¹)) ξ := by
  obtain ⟨α, β, h⟩ := normalized hV
  exact objT_hasGradientAt h hξ

theorem objT_gradient_differentiable (hV : UniformCurvature V) {ξ : Tan d}
    (hξ : ξ.param.2.PosDef) : DifferentiableAt ℝ (gradient (objT V)) ξ := by
  obtain ⟨α, β, h⟩ := normalized hV
  obtain ⟨D, hD, -⟩ := JJ_hasFDerivAt h hξ
  exact (hD.congr_of_eventuallyEq (gradient_eventually h hξ)).differentiableAt

/-- At the optimizer the generator is the Hessian of the objective. -/
theorem objT_hessian_zero (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    fderiv ℝ (gradient (objT V)) 0 = Lstar V := by
  obtain ⟨α, β, h⟩ := normalized hV
  obtain ⟨D, hD, -⟩ := JJ_hasFDerivAt h zero_posDef
  rw [(hD.congr_of_eventuallyEq (gradient_eventually h zero_posDef)).fderiv, Lstar_eq h hV ho hD]

/-- Lemma D.4. -/
theorem hessian_variation [NeZero d] (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {ξ : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ ξ.param.2)
    (h₂ : ξ.param.2 ≤ (3 / 2 : ℝ) • (1 : Mat d)) :
    ‖fderiv ℝ (gradient (objT V)) ξ - Lstar V‖ ≤ 64 * betaRel V 1 * ‖ξ‖ := by
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV (Matrix.PosDef.one (n := Fin d) (R := ℝ))
  have h : Normalized V (alphaRel V 1) (betaRel V 1) :=
    ⟨hV.contDiff, hα, hαβ, fun θ => by simpa only [inv_one] using hb θ⟩
  rw [← objT_hessian_zero hV ho]
  exact variation_bound h h₁ (one_le_beta h ho)

end FisherRaoGVI
