module

public import FisherRaoGVI.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-! # Standard Gaussian moments, factor representation, and Stein's identity -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ}

/-- The standard Gaussian on `ℝᵈ`. -/
noncomputable abbrev stdG (d : ℕ) : Measure (Vec d) := stdGaussian (Vec d)

namespace SteinAux

theorem act_apply (M : Mat d) (v : Vec d) (i : Fin d) : act M v i = ∑ j, M i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]

end SteinAux

theorem integrable_norm_sq : Integrable (fun z : Vec d => ‖z‖ ^ 2) (stdG d) := by
  simpa using (IsGaussian.memLp_two_id (μ := stdG d)).integrable_norm_pow (by norm_num)

theorem integrable_entry (i : Fin d) : Integrable (fun z : Vec d => z i) (stdG d) := by
  refine (IsGaussian.integrable_id (μ := stdG d)).mono (by fun_prop) (.of_forall fun z => ?_)
  exact PiLp.norm_apply_le z i

theorem integrable_entry_mul (i j : Fin d) :
    Integrable (fun z : Vec d => z i * z j) (stdG d) := by
  refine integrable_norm_sq.mono (by fun_prop) (.of_forall fun z => ?_)
  rw [norm_mul, norm_pow, norm_norm, sq]
  exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (norm_nonneg _) (norm_nonneg _)

theorem integral_entry (i : Fin d) : ∫ z : Vec d, z i ∂stdG d = 0 :=
  integral_strongDual_stdGaussian (E := Vec d) (EuclideanSpace.proj i)

theorem integral_entry_mul (i j : Fin d) :
    ∫ z : Vec d, z i * z j ∂stdG d = if i = j then 1 else 0 := by
  have h := covariance_eval_multivariateGaussian (μ := (0 : Vec d)) (Matrix.PosSemidef.one) i j
  rw [multivariateGaussian_zero_one, covariance] at h
  simpa [integral_entry, Matrix.one_apply] using h

/-- The law `N(m, S Sᵀ)` is the image of the standard Gaussian under `z ↦ m + S z`,
for every square factor `S`, symmetric or not. -/
theorem law_factor (m : Vec d) (S : Mat d) :
    law (m, S * Sᵀ) = (stdG d).map fun z => m + act S z := by
  have hS : (S * Sᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose S
  have hm : (stdG d).map (fun z => m + act S z) =
      ((stdG d).map (Matrix.toEuclideanCLM (𝕜 := ℝ) S)).map (fun x => m + x) := by
    rw [Measure.map_map (measurable_const_add m) (by fun_prop)]; rfl
  have : IsFiniteMeasure (law (m, S * Sᵀ)) :=
    inferInstanceAs (IsFiniteMeasure (multivariateGaussian m (S * Sᵀ)))
  apply Measure.ext_of_charFun
  ext t
  have hn : ‖act Sᵀ t‖ ^ 2 = t.ofLp ⬝ᵥ (S * Sᵀ) *ᵥ t.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp [act, dotProduct, sq]
  have hc : charFun ((stdG d).map (Matrix.toEuclideanCLM (𝕜 := ℝ) S)) t =
      charFun (stdG d) (act Sᵀ t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1; ext z; congr 3
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM, real_inner_comm, act, real_inner_comm,
      Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hm, charFun_map_const_add, hc, charFun_stdGaussian, law, charFun_multivariateGaussian hS,
    ← Complex.exp_add, ← hn]
  congr 1
  rw [real_inner_comm]
  push_cast
  ring

/-- `E‖u + D Z‖² = ‖u‖² + ‖D‖_F²`. -/
theorem integral_norm_sq_affine (u : Vec d) (D : Mat d) :
    ∫ z : Vec d, ‖u + act D z‖ ^ 2 ∂stdG d = ‖u‖ ^ 2 + frobSq D := by
  have key (z : Vec d) : ‖u + act D z‖ ^ 2 =
      ∑ i, (u i ^ 2 + ∑ j, 2 * u i * D i j * z j +
        ∑ j, ∑ k, D i j * D i k * (z j * z k)) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.add_apply, SteinAux.act_apply, add_sq, sq (∑ j, D i j * z j), Finset.sum_mul_sum,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg (u i ^ 2 + ·) ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h1 (i j : Fin d) : Integrable (fun z : Vec d => 2 * u i * D i j * z j) (stdG d) :=
    (integrable_entry j).const_mul _
  have h2 (i j k : Fin d) :
      Integrable (fun z : Vec d => D i j * D i k * (z j * z k)) (stdG d) :=
    (integrable_entry_mul j k).const_mul _
  have h1' (i : Fin d) : Integrable (fun z : Vec d => ∑ j, 2 * u i * D i j * z j) (stdG d) :=
    integrable_finsetSum _ fun j _ => h1 i j
  have h2'' (i j : Fin d) :
      Integrable (fun z : Vec d => ∑ k, D i j * D i k * (z j * z k)) (stdG d) :=
    integrable_finsetSum _ fun k _ => h2 i j k
  have h2' (i : Fin d) :
      Integrable (fun z : Vec d => ∑ j, ∑ k, D i j * D i k * (z j * z k)) (stdG d) :=
    integrable_finsetSum _ fun j _ => h2'' i j
  have hc (i : Fin d) : Integrable (fun _ : Vec d => u i ^ 2) (stdG d) := integrable_const _
  simp_rw [key]
  refine (integral_finsetSum _ fun i _ => ((hc i).add (h1' i)).add (h2' i)).trans ?_
  rw [EuclideanSpace.real_norm_sq_eq, frobSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (integral_add ((hc i).add (h1' i)) (h2' i)).trans ?_
  refine congrArg₂ (· + ·) ((integral_add (hc i) (h1' i)).trans ?_) ?_
  · rw [integral_finsetSum _ fun j _ => h1 i j]
    simp [integral_const_mul, integral_entry]
  · rw [integral_finsetSum _ fun j _ => h2'' i j]
    simp_rw [integral_finsetSum _ fun k _ => h2 i _ k, integral_const_mul, integral_entry_mul]
    simp [sq]

namespace SteinAux

theorem hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  rw [gaussianPDFReal_def]
  have h : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp
    ring
  refine (h.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹).congr_deriv ?_
  ring

theorem integrable_gaussian_iff {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
  simp

/-- One-dimensional Stein identity. -/
theorem stein_one {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {K : ℝ} (hK : ∀ x, |g' x| ≤ K) :
    ∫ x, g x * x ∂gaussianReal 0 1 = ∫ x, g' x ∂gaussianReal 0 1 := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hgrow (x : ℝ) : |g x| ≤ |g 0| + K * |x| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := K)
      (s := Set.univ) (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => hK x) convex_univ
      (Set.mem_univ 0) (Set.mem_univ x)
    simp only [Real.norm_eq_abs, sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
  have i1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
  have I1 : Integrable (fun x => g x * x) (gaussianReal 0 1) := by
    refine ((i1.const_mul |g 0|).add (i2.const_mul K)).mono' (by fun_prop) (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [hgrow x, abs_nonneg x, sq_abs x]
  have I2 : Integrable g' (gaussianReal 0 1) :=
    (integrable_const K).mono' (by fun_prop) (.of_forall hK)
  have I3 : Integrable g (gaussianReal 0 1) :=
    ((integrable_const |g 0|).add (i1.const_mul K)).mono' (by fun_prop) (.of_forall hgrow)
  rw [integrable_gaussian_iff] at I1 I2 I3
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (u' := g')
    (v := gaussianPDFReal 0 1) (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => hg x) (fun x _ => hasDerivAt_pdf x)
    (I1.neg.congr (.of_forall fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (I2.congr (.of_forall fun x => mul_comm _ _))
    (I3.congr (.of_forall fun x => mul_comm _ _))
  simp only [mul_neg, integral_neg, neg_inj] at this
  calc _ = ∫ x, g x * (x * gaussianPDFReal 0 1 x) := by
        congr 1; ext x; rw [smul_eq_mul]; ring
    _ = _ := this
    _ = _ := by congr 1; ext x; exact mul_comm _ _

/-- Split off coordinate `j`. -/
theorem integral_split {n : ℕ} (j : Fin (n + 1)) {G : Vec (n + 1) → ℝ}
    (hG : Integrable G (stdG (n + 1))) :
    ∫ z, G z ∂stdG (n + 1) = ∫ y, ∫ t, G (WithLp.toLp 2 (j.insertNth t y)) ∂gaussianReal 0 1
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) j).symm
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG (n + 1)) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  have h := hlp.comp hmp
  rw [← hlp.integral_comp' G, ← hmp.integral_comp' (fun x => G (MeasurableEquiv.toLp 2 _ x))]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hG)

theorem insertNth_eq {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ) : Vec (n + 1)) =
      WithLp.toLp 2 (j.insertNth 0 y : Fin (n + 1) → ℝ) + t • EuclideanSpace.single j 1 := by
  ext i
  induction i using j.succAboveCases <;> simp

end SteinAux

/-- Stein's identity for `C¹` functions with bounded derivative. -/
theorem stein {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K)
    (j : Fin d) :
    ∫ z : Vec d, f z * z j ∂stdG d =
      ∫ z : Vec d, fderiv ℝ f z (EuclideanSpace.single j 1) ∂stdG d := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hc : Continuous f := hf.continuous
  have hc' : Continuous fun z => fderiv ℝ f z (EuclideanSpace.single j 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb (z : Vec d) : |fderiv ℝ f z (EuclideanSpace.single j 1)| ≤ K := by
    simpa using (fderiv ℝ f z).le_of_opNorm_le (hK z) (EuclideanSpace.single j 1)
  have hgrow (z : Vec d) : |f z| ≤ |f 0| + K * ‖z‖ := by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (fun x _ => hd x) (fun x _ => hK x) (Set.mem_univ 0) (Set.mem_univ z)
    simp only [Real.norm_eq_abs, sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (f z) (f 0)]
  have hn : Integrable (fun z : Vec d => ‖z‖) (stdG d) :=
    (IsGaussian.integrable_id (μ := stdG d)).norm
  have I1 : Integrable (fun z : Vec d => f z * z j) (stdG d) := by
    refine ((hn.const_mul |f 0|).add (integrable_norm_sq.const_mul K)).mono'
      (by fun_prop) (.of_forall fun z => ?_)
    have hz : |z j| ≤ ‖z‖ := PiLp.norm_apply_le z j
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    calc |f z| * |z j| ≤ (|f 0| + K * ‖z‖) * ‖z‖ :=
          mul_le_mul (hgrow z) hz (abs_nonneg _) ((abs_nonneg _).trans (hgrow z))
      _ = _ := by ring
  have I2 : Integrable (fun z : Vec d => fderiv ℝ f z (EuclideanSpace.single j 1)) (stdG d) :=
    (integrable_const K).mono' hc'.aestronglyMeasurable (.of_forall hb)
  cases d with
  | zero => exact j.elim0
  | succ n =>
    rw [SteinAux.integral_split j I1, SteinAux.integral_split j I2]
    congr 1; ext y
    obtain ⟨a, ha⟩ : ∃ a : Vec (n + 1), ∀ t : ℝ, WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ) =
        a + t • EuclideanSpace.single j 1 := ⟨_, fun t => SteinAux.insertNth_eq j t y⟩
    have := SteinAux.stein_one
      (g := fun t => f (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ)))
      (g' := fun t => fderiv ℝ f (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ))
        (EuclideanSpace.single j 1)) (fun t => ?_) ?_ (K := K) (fun t => hb _)
    · simpa using this
    · simp_rw [ha]
      have h1 : HasDerivAt (fun t : ℝ => a + t • EuclideanSpace.single j 1) (EuclideanSpace.single j 1) t := by
        simpa using ((hasDerivAt_id t).smul_const
          (EuclideanSpace.single j (1 : ℝ) : Vec (n + 1))).const_add a
      exact (hd _).hasFDerivAt.comp_hasDerivAt t h1
    · simp_rw [ha]
      exact hc'.comp (by fun_prop)

end FisherRaoGVI
