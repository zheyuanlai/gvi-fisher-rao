module

public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Stein
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-! # Lemma D.1: the Gaussian weighted-Hessian moment -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

namespace WeightedHessianAux

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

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

/-- One-dimensional Stein identity, assuming only integrability. -/
theorem stein_one {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (I1 : Integrable (fun x => g x * x) (gaussianReal 0 1)) (I2 : Integrable g' (gaussianReal 0 1))
    (I3 : Integrable g (gaussianReal 0 1)) :
    ∫ x, g x * x ∂gaussianReal 0 1 = ∫ x, g' x ∂gaussianReal 0 1 := by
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
    (∀ᵐ y ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1),
      Integrable (fun t => G (WithLp.toLp 2 (j.insertNth t y))) (gaussianReal 0 1)) ∧
    ∫ z, G z ∂stdG (n + 1) = ∫ y, ∫ t, G (WithLp.toLp 2 (j.insertNth t y)) ∂gaussianReal 0 1
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) j).symm
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG (n + 1)) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  have h := hlp.comp hmp
  refine ⟨(h.integrable_comp_of_integrable hG).prod_left_ae, ?_⟩
  rw [← hlp.integral_comp' G, ← hmp.integral_comp' (fun x => G (MeasurableEquiv.toLp 2 _ x))]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hG)

theorem insertNth_eq {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ) : Vec (n + 1)) =
      WithLp.toLp 2 (j.insertNth 0 y : Fin (n + 1) → ℝ) + t • EuclideanSpace.single j 1 := by
  ext i
  induction i using j.succAboveCases <;> simp

/-- Stein's identity in direction `j`, assuming only integrability. -/
theorem stein_int {f f' : Vec d → ℝ} (j : Fin d)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => f (z + t • EuclideanSpace.single j 1)) (f' z) 0)
    (I1 : Integrable (fun z : Vec d => f z * z j) (stdG d)) (I2 : Integrable f' (stdG d))
    (I3 : Integrable f (stdG d)) :
    ∫ z : Vec d, f z * z j ∂stdG d = ∫ z : Vec d, f' z ∂stdG d := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    obtain ⟨a1, e1⟩ := integral_split j I1
    obtain ⟨a2, e2⟩ := integral_split j I2
    rw [e1, e2]
    refine integral_congr_ae ?_
    filter_upwards [a1, a2, (integral_split j I3).1] with y b1 b2 b3
    have := stein_one (g := fun t => f (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ)))
      (g' := fun t => f' (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ))) (fun t => ?_)
      (by simpa using b1) b2 b3
    · simpa using this
    · have h0 := hd (WithLp.toLp 2 (j.insertNth t y : Fin (n + 1) → ℝ))
      have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
      have h2 := HasDerivAt.scomp_of_eq t h0 h1 (by simp)
      refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [Function.comp]
      rw [insertNth_eq j s, insertNth_eq j t, add_assoc, ← add_smul]
      congr 3; ring

/-- `1 / (1 - 2a) ≤ exp (2 (a + 2 a²))` for `|a| ≤ 1/4`. -/
theorem scalar_mgf {a : ℝ} (ha : |a| ≤ 1 / 4) : √(1 / (1 - 2 * a)) ≤ Real.exp (a + 2 * a ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have h0 : 0 < 1 - 2 * a := by linarith
  refine (Real.sqrt_le_left (Real.exp_pos _).le).2 ?_
  rw [← Real.exp_nat_mul, div_le_iff₀ h0]
  rcases le_total 0 a with h | h
  · have := Real.quadratic_le_exp_of_nonneg (x := ((2 : ℕ) : ℝ) * (a + 2 * a ^ 2)) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this h0.le)
    push_cast
    nlinarith [mul_nonneg h h, mul_nonneg (mul_nonneg h h) h,
      mul_nonneg (mul_nonneg h h) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (mul_nonneg h h) h) (sub_nonneg.2 h2)]
  · have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (a + 2 * a ^ 2))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this h0.le)
    push_cast
    nlinarith [mul_nonneg (mul_self_nonneg a) (neg_nonneg.2 h)]

theorem mgf_one {a : ℝ} (ha : |a| ≤ 1 / 4) :
    Integrable (fun x => Real.exp (a * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (a * x ^ 2) ∂gaussianReal 0 1 ≤ Real.exp (a + 2 * a ^ 2) := by
  have h0 : 0 < 1 / 2 - a := by linarith [(abs_le.1 ha).2]
  have e (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, e]
    exact (integrable_exp_neg_mul_sq h0).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    refine le_trans (Real.sqrt_le_sqrt (le_of_eq ?_)) (scalar_mgf ha)
    have : (1 - 2 * a) ≠ 0 := by linarith
    have h0' := h0.ne'
    have := Real.pi_ne_zero
    field_simp

/-- Exponential moments of a diagonal quadratic form. -/
theorem mgf_diag {a : Fin d → ℝ} (ha : ∀ j, |a j| ≤ 1 / 4) :
    Integrable (fun z : Vec d => Real.exp (∑ j, a j * z j ^ 2)) (stdG d) ∧
      ∫ z : Vec d, Real.exp (∑ j, a j * z j ^ 2) ∂stdG d ≤
        Real.exp (∑ j, (a j + 2 * a j ^ 2)) := by
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG d) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  simp only [Real.exp_sum]
  constructor
  · rw [← hlp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact Integrable.fintype_prod (f := fun j x => Real.exp (a j * x ^ 2))
      fun j => (mgf_one (ha j)).1
  · rw [← hlp.integral_comp' fun z : Vec d => ∏ j, Real.exp (a j * z j ^ 2)]
    refine (integral_fintype_prod_eq_prod (fun j x => Real.exp (a j * x ^ 2))).trans_le ?_
    exact Finset.prod_le_prod (fun j _ => integral_nonneg fun x => (Real.exp_pos _).le)
      fun j _ => (mgf_one (ha j)).2

/-- Gibbs variational inequality for a bounded density. -/
theorem gibbs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w u : Ω → ℝ} {t K : ℝ} (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ Real.exp t) (hw : Integrable w μ)
    (hw1 : ∫ x, w x ∂μ = 1) (hwu : Integrable (fun x => w x * u x) μ)
    (hu : Integrable (fun x => Real.exp (u x)) μ) (hK : ∫ x, Real.exp (u x) ∂μ ≤ Real.exp K) :
    ∫ x, w x * u x ∂μ ≤ t + K := by
  have hp (x : Ω) : w x * u x ≤ (t + K - 1) * w x + Real.exp (-K) * Real.exp (u x) := by
    have h2 := Real.add_one_le_exp (u x - (t + K))
    have h3 := mul_le_mul_of_nonneg_left h2 (h0 x)
    have h4 := mul_le_mul_of_nonneg_right (h1 x) (Real.exp_pos (u x - (t + K))).le
    rw [← Real.exp_add, show t + (u x - (t + K)) = -K + u x by ring, Real.exp_add] at h4
    linarith
  refine (integral_mono hwu ((hw.const_mul _).add (hu.const_mul _)) hp).trans ?_
  rw [integral_add' (hw.const_mul _) (hu.const_mul _), integral_const_mul, integral_const_mul, hw1]
  have := mul_le_mul_of_nonneg_left hK (Real.exp_pos (-K)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  linarith

/-- Continuous functions of polynomial growth. -/
def PG (f : Vec d → ℝ) : Prop :=
  Continuous f ∧ ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ z, |f z| ≤ K * (1 + ‖z‖) ^ n

theorem PG.integrable {f : Vec d → ℝ} (h : PG f) : Integrable f (stdG d) := by
  obtain ⟨hc, K, n, -, hb⟩ := h
  have h0 : MemLp (fun z : Vec d => ‖z‖) n (stdG d) :=
    MemLp.norm (IsGaussian.memLp_id (stdG d) n (ENNReal.natCast_ne_top n))
  have h1 : MemLp (fun z : Vec d => 1 + ‖z‖) n (stdG d) := MemLp.add (memLp_const (1 : ℝ)) h0
  have h2 : Integrable (fun z : Vec d => (1 + ‖z‖) ^ n) (stdG d) := by
    refine h1.integrable_norm_pow'.congr (.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  exact (h2.const_mul K).mono' hc.aestronglyMeasurable (.of_forall hb)

theorem PG.const (c : ℝ) : PG fun _ : Vec d => c :=
  ⟨continuous_const, |c|, 0, abs_nonneg _, fun z => by simp⟩

theorem PG.coord (i : Fin d) : PG fun z : Vec d => z i := by
  refine ⟨by fun_prop, 1, 1, zero_le_one, fun z => ?_⟩
  have : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
  linarith

theorem PG.mul {f g : Vec d → ℝ} (hf : PG f) (hg : PG g) : PG fun z => f z * g z := by
  obtain ⟨hc, K, n, hK, hb⟩ := hf
  obtain ⟨hc', K', n', hK', hb'⟩ := hg
  refine ⟨hc.mul hc', K * K', n + n', mul_nonneg hK hK', fun z => ?_⟩
  rw [abs_mul, pow_add]
  calc _ ≤ (K * (1 + ‖z‖) ^ n) * (K' * (1 + ‖z‖) ^ n') :=
        mul_le_mul (hb z) (hb' z) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem PG.add {f g : Vec d → ℝ} (hf : PG f) (hg : PG g) : PG fun z => f z + g z := by
  obtain ⟨hc, K, n, hK, hb⟩ := hf
  obtain ⟨hc', K', n', hK', hb'⟩ := hg
  refine ⟨hc.add hc', K + K', n + n', add_nonneg hK hK', fun z => ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h2 := pow_le_pow_right₀ h1 (Nat.le_add_right n n')
  have h3 := pow_le_pow_right₀ h1 (Nat.le_add_left n' n)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hb z).trans (mul_le_mul_of_nonneg_left h2 hK))
    ((hb' z).trans (mul_le_mul_of_nonneg_left h3 hK')))

theorem PG.sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} (hf : ∀ i, PG (f i)) :
    PG fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PG.const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem PG.hess (h : Normalized V α β) (i j : Fin d) : PG fun z => hess V z i j :=
  ⟨h.hess_entry_continuous i j, β, 0, h.pos.le.trans h.le, fun z => by
    simpa using h.hess_entry_bound z i j⟩

theorem PG.grad (h : Normalized V α β) (i : Fin d) : PG fun z => gradient V z i := by
  refine ⟨(h.gradient_entry_contDiff i).continuous, ‖gradient V 0‖ + β, 1,
    add_nonneg (norm_nonneg _) (h.pos.le.trans h.le), fun z => ?_⟩
  have h1 : |gradient V z i| ≤ ‖gradient V z‖ := PiLp.norm_apply_le (gradient V z) i
  have h2 := h.gradient_lipschitz.dist_le_mul z 0
  rw [dist_eq_norm, dist_zero_right, Real.coe_toNNReal _ (h.pos.le.trans h.le)] at h2
  have h3 := norm_le_norm_add_norm_sub' (gradient V z) (gradient V 0)
  have h4 := mul_nonneg (norm_nonneg (gradient V 0)) (norm_nonneg z)
  have h5 := h.pos.le.trans h.le
  rw [pow_one]
  nlinarith

theorem grad_line (h : Normalized V α β) (z : Vec d) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => gradient V (z + t • EuclideanSpace.single j 1) i)
      (hess V z i j) 0 := by
  obtain ⟨L, h1, h2⟩ := h.gradient_entry_hasFDerivAt z (EuclideanSpace.single j 1) i
  have h3 : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z
  refine (h1.comp_hasDerivAt_of_eq 0 h3 (by simp)).congr_deriv ?_
  rw [h2]
  simp

theorem coord_line (z : Vec d) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => (z + t • EuclideanSpace.single j (1 : ℝ)) i)
      (if i = j then 1 else 0) 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (z i)
  simpa [Pi.single_apply] using this

/-- Two integrations by parts exchange an off-diagonal Hessian entry for a diagonal one. -/
theorem swap (h : Normalized V α β) {i j : Fin d} (hij : i ≠ j) :
    ∫ z : Vec d, hess V z i j * (z i * z j) ∂stdG d =
      ∫ z : Vec d, hess V z i i * (z j ^ 2 - 1) ∂stdG d := by
  have pg := PG.grad h i
  have pi := PG.coord (d := d) i
  have pj := PG.coord (d := d) j
  have pj2 : PG fun z : Vec d => z j ^ 2 - 1 := by
    simpa only [sq, sub_eq_add_neg] using (pj.mul pj).add (PG.const (-1))
  have s1 := stein_int (f := fun z => gradient V z i * (z i * z j))
    (f' := fun z => hess V z i j * (z i * z j) + gradient V z i * z i) j (fun z => by
      have := (grad_line h z i j).mul ((coord_line z i j).mul (coord_line z j j))
      refine this.congr_deriv ?_
      simp [hij]) ((pg.mul (pi.mul pj)).mul pj).integrable
    (((PG.hess h i j).mul (pi.mul pj)).add (pg.mul pi)).integrable (pg.mul (pi.mul pj)).integrable
  have s2 := stein_int (f := fun z => gradient V z i * (z j ^ 2 - 1))
    (f' := fun z => hess V z i i * (z j ^ 2 - 1)) i (fun z => by
      have := (grad_line h z i i).mul (((coord_line z j i).pow 2).sub_const 1)
      refine this.congr_deriv ?_
      simp [hij.symm]) ((pg.mul pj2).mul pi).integrable
    ((PG.hess h i i).mul pj2).integrable (pg.mul pj2).integrable
  rw [integral_add ((PG.hess h i j).mul (pi.mul pj)).integrable (pg.mul pi).integrable] at s1
  rw [← s2, ← sub_eq_iff_eq_add.2 s1, ← integral_sub ((pg.mul (pi.mul pj)).mul pj).integrable
    (pg.mul pi).integrable]
  exact integral_congr_ae (.of_forall fun z => by ring)

/-- The weighted Hessian form at a diagonal matrix. -/
noncomputable def quad (V : Vec d → ℝ) (l : Fin d → ℝ) (z : Vec d) : ℝ :=
  ∑ i, ∑ j, l i * z i * (hess V z i j * (l j * z j))

theorem quad_pg (h : Normalized V α β) (l : Fin d → ℝ) : PG (quad V l) :=
  .sum _ fun i => .sum _ fun j => ((PG.const (l i)).mul (.coord i)).mul
    ((PG.hess h i j).mul ((PG.const (l j)).mul (.coord j)))

/-- `q(z) = zᵀ X z - tr X`. -/
def cen (l : Fin d → ℝ) (z : Vec d) : ℝ := ∑ j, l j * (z j ^ 2 - 1)

theorem sq_pg (j : Fin d) : PG fun z : Vec d => z j ^ 2 - 1 := by
  simpa only [sq, sub_eq_add_neg] using ((PG.coord j).mul (.coord j)).add (PG.const (-1))

theorem cen_pg (l : Fin d → ℝ) : PG (cen l) := .sum _ fun j => (PG.const _).mul (sq_pg j)

theorem quad_identity (h : Normalized V α β) (hm : ∀ i, ∫ z, hess V z i i ∂stdG d = 1)
    (l : Fin d → ℝ) :
    ∫ z, quad V l z ∂stdG d =
      ∑ i, l i ^ 2 + ∑ i, l i * ∫ z, hess V z i i * cen l z ∂stdG d := by
  have key (i j : Fin d) : ∫ z : Vec d, hess V z i j * (z i * z j) ∂stdG d =
      (∫ z : Vec d, hess V z i i * (z j ^ 2 - 1) ∂stdG d) + if i = j then 1 else 0 := by
    split_ifs with hij
    · subst hij
      have := integral_add ((PG.hess h i i).mul (sq_pg i)).integrable (PG.hess h i i).integrable
      rw [hm i] at this
      refine Eq.trans ?_ this
      exact integral_congr_ae (.of_forall fun z => by ring)
    · rw [swap h hij, add_zero]
  have e1 (i : Fin d) : ∫ z, hess V z i i * cen l z ∂stdG d =
      ∑ j, l j * ∫ z : Vec d, hess V z i i * (z j ^ 2 - 1) ∂stdG d := by
    simp only [cen, Finset.mul_sum, ← integral_const_mul]
    rw [integral_finsetSum _ fun j _ =>
      ((PG.hess h i i).mul ((PG.const _).mul (sq_pg j))).integrable]
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae (.of_forall fun z => by ring)
  have pij (i j : Fin d) : PG fun z : Vec d => l i * z i * (hess V z i j * (l j * z j)) :=
    ((PG.const (l i)).mul (.coord i)).mul ((PG.hess h i j).mul ((PG.const (l j)).mul (.coord j)))
  simp only [quad]
  rw [integral_finsetSum _ fun i _ => (PG.sum _ (pij i)).integrable, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (pij i j).integrable, e1]
  have e2 (j : Fin d) : ∫ z : Vec d, l i * z i * (hess V z i j * (l j * z j)) ∂stdG d =
      l i * l j * ((∫ z : Vec d, hess V z i i * (z j ^ 2 - 1) ∂stdG d) +
        if i = j then 1 else 0) := by
    rw [← key, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  simp only [e2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [add_comm, sq]
  simp only [mul_assoc]

theorem hess_psd (h : Normalized V α β) (z : Vec d) : (hess V z).PosSemidef := by
  have h1 := (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul h.pos.le
  simpa using h1.add (Matrix.le_iff.1 (h.bounds z).1)

theorem diag_nonneg (h : Normalized V α β) (z : Vec d) (i : Fin d) : 0 ≤ hess V z i i :=
  (hess_psd h z).diag_nonneg

theorem quad_eq (V : Vec d → ℝ) (l : Fin d → ℝ) (z : Vec d) :
    quad V l z = (fun i => l i * z i) ⬝ᵥ hess V z *ᵥ fun j => l j * z j := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]

theorem quad_nonneg (h : Normalized V α β) (l : Fin d → ℝ) (z : Vec d) : 0 ≤ quad V l z := by
  rw [quad_eq]
  exact (hess_psd h z).dotProduct_mulVec_nonneg _

theorem quad_add_le (h : Normalized V α β) (l m : Fin d → ℝ) (z : Vec d) :
    quad V (fun i => l i + m i) z ≤ 2 * quad V l z + 2 * quad V m z := by
  have h1 := quad_nonneg h (fun i => l i - m i) z
  have h2 : quad V (fun i => l i + m i) z + quad V (fun i => l i - m i) z =
      2 * quad V l z + 2 * quad V m z := by
    simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- `M ≼ tr(M) I` in coordinates. -/
theorem psd_le_trace {M : Mat d} (hM : M.PosSemidef) (x : Fin d → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ M.trace * ∑ i, x i ^ 2 := by
  have hs : M.IsSymm := hM.1
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hs
  have hw : ∀ i, 0 ≤ w i := by
    rw [← smul_one_le_diag_iff h1 h2, zero_smul]
    exact Matrix.nonneg_iff_posSemidef.2 hM
  have h3 := (diag_le_smul_one_iff h1 h2 (c := ∑ i, w i)).2 fun i =>
    Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i)
  have h4 := (Matrix.le_iff.1 h3).dotProduct_mulVec_nonneg x
  rw [trace_diag h2]
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h4
  have h5 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [h5] at h4
  linarith

/-- Few nonzero entries. -/
theorem large (h : Normalized V α β) (hm : ∀ i, ∫ z, hess V z i i ∂stdG d = 1) {t : ℝ}
    (ht : β ≤ Real.exp t) {l : Fin d → ℝ} {S : Finset (Fin d)} (hS : (S.card : ℝ) ≤ t)
    (hl : ∀ i ∉ S, l i = 0) :
    ∫ z, quad V l z ∂stdG d ≤ 11 / 2 * t * ∑ i, l i ^ 2 := by
  classical
  set a : Fin d → ℝ := fun j => if j ∈ S then 1 / 4 else 0 with ha
  have pa : PG fun z : Vec d => ∑ j, a j * z j ^ 2 := .sum _ fun j => by
    simpa only [sq] using (PG.const (a j)).mul ((PG.coord j).mul (.coord j))
  have pw (i : Fin d) := (PG.hess h i i).mul pa
  have hp (z : Vec d) : quad V l z ≤ ∑ i, 4 * l i ^ 2 * (hess V z i i * ∑ j, a j * z j ^ 2) := by
    have h1 := ((hess_psd h z).conjTranspose_mul_mul_same (Matrix.diagonal l))
    have h2 := psd_le_trace h1 fun i => if i ∈ S then z i else 0
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.diagonal_conjTranspose,
        Matrix.mul_diagonal, Matrix.diagonal_mul, star_trivial]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, hl]
      ring
    · simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_conjTranspose,
        Matrix.mul_diagonal, Matrix.diagonal_mul, star_trivial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : ∑ j, (if j ∈ S then z j else 0) ^ 2 = 4 * ∑ j, a j * z j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S <;> simp [ha, hj]
      rw [h3]; ring
  have hG (i : Fin d) : ∫ z : Vec d, hess V z i i * ∑ j, a j * z j ^ 2 ∂stdG d ≤ 11 / 8 * t := by
    have ha' : ∀ j, |a j| ≤ 1 / 4 := fun j => by
      by_cases hj : j ∈ S <;> simp [ha, hj]
    obtain ⟨m1, m2⟩ := mgf_diag ha'
    have := gibbs (fun z => diag_nonneg h z i)
      (fun z => ((le_abs_self _).trans (h.hess_entry_bound z i i)).trans ht)
      (PG.hess h i i).integrable (hm i) (pw i).integrable m1 m2
    have e : ∑ j, (a j + 2 * a j ^ 2) = (3 / 8 : ℝ) * (S.card : ℝ) := by
      have : ∀ j, a j + 2 * a j ^ 2 = if j ∈ S then (3 / 8 : ℝ) else 0 := fun j => by
        by_cases hj : j ∈ S <;> simp [ha, hj]
        norm_num
      simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e] at this
    linarith
  have pg (i : Fin d) := (PG.const (d := d) (4 * l i ^ 2)).mul (pw i)
  refine (integral_mono (quad_pg h l).integrable (PG.sum _ pg).integrable hp).trans ?_
  rw [integral_finsetSum _ fun i _ => (pg i).integrable, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  have := mul_le_mul_of_nonneg_left (hG i) (by positivity : 0 ≤ 4 * l i ^ 2)
  linarith

theorem small_aux (h : Normalized V α β) (hm : ∀ i, ∫ z, hess V z i i ∂stdG d = 1) {t : ℝ}
    (ht0 : 0 < t) (ht : β ≤ Real.exp t) {l : Fin d → ℝ} (hl : ∀ i, l i ^ 2 * t ≤ 1)
    (hl1 : ∑ i, l i ^ 2 ≤ 1) (i : Fin d) :
    ∫ z, hess V z i i * cen l z ∂stdG d ≤ 9 / 2 * √t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht0
  have hs2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  set a : Fin d → ℝ := fun j => √t / 4 * l j with ha
  have ha' : ∀ j, |a j| ≤ 1 / 4 := fun j => by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    simp only [ha, mul_pow, div_pow, hs2]
    linarith [hl j]
  obtain ⟨m1, m2⟩ := mgf_diag ha'
  have e (z : Vec d) : √t / 4 * cen l z = -∑ j, a j + ∑ j, a j * z j ^ 2 := by
    simp only [cen, ha, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hE (z : Vec d) : Real.exp (√t / 4 * cen l z) =
      Real.exp (-∑ j, a j) * Real.exp (∑ j, a j * z j ^ 2) := by rw [e, Real.exp_add]
  have hsum : ∑ j, 2 * a j ^ 2 ≤ t / 8 := by
    have : ∑ j, 2 * a j ^ 2 = t / 8 * ∑ j, l j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha, mul_pow, div_pow, hs2]; ring
    rw [this]
    nlinarith
  have hK : ∫ z, Real.exp (√t / 4 * cen l z) ∂stdG d ≤ Real.exp (t / 8) := by
    simp only [hE]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left m2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Finset.sum_add_distrib, neg_add_cancel_left]
    exact Real.exp_le_exp.2 hsum
  have hc := (PG.const (d := d) (√t / 4)).mul (cen_pg l)
  have := gibbs (fun z => diag_nonneg h z i)
    (fun z => ((le_abs_self _).trans (h.hess_entry_bound z i i)).trans ht)
    (PG.hess h i i).integrable (hm i) ((PG.hess h i i).mul hc).integrable
    (by simp only [hE]; exact m1.const_mul _) hK
  have e2 : ∫ z, hess V z i i * (√t / 4 * cen l z) ∂stdG d =
      √t / 4 * ∫ z, hess V z i i * cen l z ∂stdG d := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [e2] at this
  refine le_of_mul_le_mul_left (this.trans (le_of_eq ?_)) (by positivity : 0 < √t / 4)
  linear_combination (-9 / 8) * hs2

/-- All entries small. -/
theorem small (h : Normalized V α β) (hm : ∀ i, ∫ z, hess V z i i ∂stdG d = 1) {t : ℝ}
    (ht0 : 0 < t) (ht : β ≤ Real.exp t) {l : Fin d → ℝ} (hl : ∀ i, l i ^ 2 * t ≤ 1)
    (hl1 : ∑ i, l i ^ 2 ≤ 1) :
    ∫ z, quad V l z ∂stdG d ≤ 1 + 9 / 2 * √(d * t) := by
  have hb (i : Fin d) : l i * ∫ z, hess V z i i * cen l z ∂stdG d ≤ |l i| * (9 / 2 * √t) := by
    have h1 := small_aux h hm ht0 ht hl hl1 i
    have h2 := small_aux h hm ht0 ht (l := fun i => -l i) (by simpa using hl) (by simpa using hl1) i
    have e : ∫ z, hess V z i i * cen (fun i => -l i) z ∂stdG d =
        -∫ z, hess V z i i * cen l z ∂stdG d := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [cen, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [e] at h2
    rw [← abs_of_nonneg (by positivity : 0 ≤ 9 / 2 * √t)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity : 0 ≤ 9 / 2 * √t)]
    exact abs_le.2 ⟨by linarith, h1⟩
  have hc : ∑ i, |l i| ≤ √d := by
    refine Real.le_sqrt_of_sq_le ?_
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |l i|) fun _ => 1
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h5
    exact h5.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hl1)
  rw [quad_identity h hm, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
  rw [← Finset.sum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 9 / 2 * √t)
  linarith

theorem unit_bound (h : Normalized V α β) (hm : ∀ i, ∫ z, hess V z i i ∂stdG d = 1) {t : ℝ}
    (ht1 : 1 ≤ t) (ht : β ≤ Real.exp t) {l : Fin d → ℝ} (hl1 : ∑ i, l i ^ 2 = 1) :
    ∫ z, quad V l z ∂stdG d ≤ 32 * (t + √(d * t)) := by
  classical
  have ht0 : 0 < t := one_pos.trans_le ht1
  set S : Finset (Fin d) := Finset.univ.filter fun i => 1 < l i ^ 2 * t with hS
  set l1 : Fin d → ℝ := fun i => if i ∈ S then l i else 0 with h1
  set l2 : Fin d → ℝ := fun i => if i ∈ S then 0 else l i with h2
  have e1 : ∑ i, l1 i ^ 2 = ∑ i ∈ S, l i ^ 2 := by simp [h1, ite_pow, Finset.sum_ite_mem]
  have hle : ∑ i ∈ S, l i ^ 2 ≤ 1 := by
    rw [← hl1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hcard : (S.card : ℝ) ≤ t := by
    have : ∑ i ∈ S, (1 : ℝ) ≤ ∑ i ∈ S, l i ^ 2 * t :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
    rw [← Finset.sum_mul] at this
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    nlinarith
  have b1 := large h hm ht hcard (l := l1) fun i hi => by simp [h1, hi]
  have b2 := small h hm ht0 ht (l := l2) (fun i => by
    by_cases hi : i ∈ S
    · simp [h2, hi]
    · have : ¬ 1 < l i ^ 2 * t := fun hc => hi (by simp [hS, hc])
      simpa [h2, hi] using this) (by
    rw [← hl1]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [h2, hi, sq_nonneg])
  have el : l = fun i => l1 i + l2 i := by
    ext i; by_cases hi : i ∈ S <;> simp [h1, h2, hi]
  have hq (z : Vec d) : quad V l z ≤ 2 * quad V l1 z + 2 * quad V l2 z := by
    have := quad_add_le h l1 l2 z
    rwa [← el] at this
  have p1 := (PG.const (d := d) 2).mul (quad_pg h l1)
  have p2 := (PG.const (d := d) 2).mul (quad_pg h l2)
  refine (integral_mono (quad_pg h l).integrable (p1.add p2).integrable hq).trans ?_
  rw [integral_add p1.integrable p2.integrable, integral_const_mul, integral_const_mul]
  have := Real.sqrt_nonneg (d * t)
  rw [e1] at b1
  nlinarith

theorem diag_bound (h : Normalized V α β) (hm : ∀ i, ∫ z, hess V z i i ∂stdG d = 1) {t : ℝ}
    (ht1 : 1 ≤ t) (ht : β ≤ Real.exp t) (l : Fin d → ℝ) :
    ∫ z, quad V l z ∂stdG d ≤ 32 * (t + √(d * t)) * ∑ i, l i ^ 2 := by
  have h0 : 0 ≤ ∑ i, l i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases h0.eq_or_lt with h1 | h1
  · have : ∀ i, l i = 0 := fun i => by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (l i)).1 h1.symm i
        (Finset.mem_univ i)
    simp [quad, this]
  · set N := √(∑ i, l i ^ 2) with hN
    have hN0 : 0 < N := Real.sqrt_pos.2 h1
    have hN2 : N ^ 2 = ∑ i, l i ^ 2 := Real.sq_sqrt h0
    have := unit_bound h hm ht1 ht (l := fun i => N⁻¹ * l i) (by
      simp only [mul_pow, ← Finset.mul_sum, ← hN2]
      field_simp)
    have e (z : Vec d) : quad V l z = N ^ 2 * quad V (fun i => N⁻¹ * l i) z := by
      simp only [quad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp
    simp only [e]
    rw [integral_const_mul, ← hN2, mul_comm]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg N)

theorem law_zero_one : law ((0, 1) : Param d) = stdG d := multivariateGaussian_zero_one

/-- Rotation invariance of the standard Gaussian. -/
theorem integral_rot {U : Mat d} (hU : U * Uᵀ = 1) {f : Vec d → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂stdG d = ∫ z, f (0 + act U z) ∂stdG d := by
  have h := law_factor 0 U
  rw [hU, law_zero_one] at h
  conv_lhs => rw [h]
  exact integral_map (by unfold act; fun_prop) hf.aestronglyMeasurable

theorem inner_act_act (M : Mat d) (v : Vec d) :
    inner ℝ v (act M v) = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [act, Matrix.inner_toEuclideanCLM]

theorem normalized_rot (h : Normalized V α β) {U : Mat d} (hU : Uᵀ * U = 1) :
    Normalized (pullV V U 0) α β := by
  have e (c : ℝ) : Uᵀ * (c • (1 : Mat d)) * U = c • 1 := by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, hU]
  refine ⟨h.contDiff.comp (contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) U).contDiff),
    h.pos, h.le, fun z => ?_⟩
  rw [hess_pullV h.contDiff, ← e α, ← e β]
  exact ⟨conj_le _ (h.bounds _).1, conj_le _ (h.bounds _).2⟩

theorem hess_mean (h : Normalized V α β) (ho : IsOptimal V (0, 1)) (i j : Fin d) :
    Integrable (fun z => hess V z i j) (stdG d) ∧
      ∫ z, hess V z i j ∂stdG d = (1 : Mat d) i j := by
  refine ⟨(integrable_const β).mono' (h.hess_entry_continuous i j).aestronglyMeasurable
    (.of_forall fun z => h.hess_entry_bound z i j), ?_⟩
  have := congrFun (congrFun (optimal_stationary h ho).2 i) j
  simp only [inv_one, meanHess, law_zero_one, Matrix.of_apply] at this
  exact this.symm

theorem mean_rot (h : Normalized V α β) (ho : IsOptimal V (0, 1)) {U : Mat d}
    (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) (i : Fin d) :
    ∫ z, hess (pullV V U 0) z i i ∂stdG d = 1 := by
  simp only [hess_pullV h.contDiff]
  have hc : Continuous fun z => (Uᵀ * hess V z * U) i i := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
      continuous_const.mul (h.hess_entry_continuous l k)).mul continuous_const
  rw [← integral_rot hU hc]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  have hi (k l : Fin d) := ((hess_mean h ho l k).1.const_mul (Uᵀ i l)).mul_const (U k i)
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  have : (1 : ℝ) = (Uᵀ * (1 : Mat d) * U) i i := by rw [mul_one, hU', Matrix.one_apply_eq]
  rw [this]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_const_mul, (hess_mean h ho l k).2]

/-- The integrand in the eigenbasis of `X`. -/
theorem integrand_rot (hV : ContDiff ℝ 2 V) {U : Mat d} (hU' : Uᵀ * U = 1) (w : Fin d → ℝ)
    (z : Vec d) :
    inner ℝ (act (U * Matrix.diagonal w * Uᵀ) (0 + act U z))
      (act (hess V (0 + act U z)) (act (U * Matrix.diagonal w * Uᵀ) (0 + act U z))) =
      quad (pullV V U 0) w z := by
  have e : (act (U * Matrix.diagonal w * Uᵀ) (0 + act U z)).ofLp = U *ᵥ fun i => w i * z i := by
    have : (act (U * Matrix.diagonal w * Uᵀ) (0 + act U z)).ofLp =
        (U * Matrix.diagonal w * Uᵀ) *ᵥ (U *ᵥ z.ofLp) := by rw [zero_add]; rfl
    rw [this, Matrix.mulVec_mulVec, mul_assoc _ Uᵀ U, hU', mul_one, ← Matrix.mulVec_mulVec]
    congr 1; ext i; rw [Matrix.mulVec_diagonal]
  rw [inner_act_act, e, quad_eq, hess_pullV hV, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ Uᵀ, Matrix.vecMul_transpose]

theorem one_le_beta [NeZero d] (h : Normalized V α β) (ho : IsOptimal V (0, 1)) : 1 ≤ β := by
  obtain ⟨h1, h2⟩ := hess_mean h ho 0 0
  rw [Matrix.one_apply_eq] at h2
  rw [← h2]
  refine (integral_mono h1 (integrable_const β) fun z =>
    (le_abs_self _).trans (h.hess_entry_bound z 0 0)).trans ?_
  simp

theorem form_continuous (h : Normalized V α β) (X : Mat d) :
    Continuous fun z => inner ℝ (act X z) (act (hess V z) (act X z)) := by
  simp only [inner_act_act, dotProduct, Matrix.mulVec]
  have hX (i : Fin d) : Continuous fun z => (act X z).ofLp i := by unfold act; fun_prop
  exact continuous_finsetSum _ fun i _ => (hX i).mul (continuous_finsetSum _ fun j _ =>
    (h.hess_entry_continuous i j).mul (hX j))

end WeightedHessianAux

open WeightedHessianAux

variable {d : ℕ} [NeZero d] {V : Vec d → ℝ}

/-- Lemma D.1, with the numerical constant of the paper. -/
theorem weighted_hessian_moment (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {X : Mat d}
    (hX : X.IsSymm) :
    ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d ≤
      min (betaRel V 1) (32 * (Real.log (4 * betaRel V 1)
        + √(d * Real.log (4 * betaRel V 1)))) * frobSq X := by
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV Matrix.PosDef.one
  have h : Normalized V (alphaRel V 1) (betaRel V 1) :=
    ⟨hV.contDiff, hα, hαβ, fun θ => by simpa only [inv_one] using hb θ⟩
  generalize alphaRel V 1 = α at h
  generalize betaRel V 1 = β at h ⊢
  have hβ := one_le_beta h ho
  have hexp : Real.exp (Real.log (4 * β)) = 4 * β := Real.exp_log (by linarith)
  have ht1 : 1 ≤ Real.log (4 * β) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hF := frobSq_nonneg X
  rw [min_mul_of_nonneg _ _ hF]
  refine le_min ?_ ?_
  · have hsq := integral_norm_sq_affine 0 X
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    rw [← hsq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => ?_) ?_ (.of_forall fun z => ?_)
    · have := (smul_one_le_iff (h.hess_isSymm z)).1 (h.bounds z).1 (act X z)
      exact (mul_nonneg h.pos.le (sq_nonneg _)).trans this
    · have hm : MemLp (fun z => act X z) 2 (stdG d) :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) X).comp_memLp' IsGaussian.memLp_two_id
      exact hm.integrable_norm_pow'.const_mul β
    · exact (le_smul_one_iff (h.hess_isSymm z)).1 (h.bounds z).2 (act X z)
  · obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hX
    rw [integral_rot h1 (form_continuous h _), frobSq_diag h2]
    simp only [integrand_rot h.contDiff h2]
    exact diag_bound (normalized_rot h h2) (mean_rot h ho h1 h2) ht1 (by linarith) w

end FisherRaoGVI

