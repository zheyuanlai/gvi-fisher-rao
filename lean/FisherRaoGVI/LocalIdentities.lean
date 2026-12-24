module

public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.WeightedHessian
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic

/-! # The intermediate identities in the proofs of Lemmas D.1 and D.4 -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- The operator norm `‖X‖_op`. -/
noncomputable def matOpNorm (X : Mat d) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖

namespace LocalIdentitiesAux

section Chaos

open WeightedHessianAux

theorem act_diag (l : Fin d → ℝ) (z : Vec d) (i : Fin d) : act (Matrix.diagonal l) z i = l i * z i := by
  change (Matrix.diagonal l *ᵥ z.ofLp) i = _
  rw [Matrix.mulVec_diagonal]

theorem form_diag (V : Vec d → ℝ) (l : Fin d → ℝ) (z : Vec d) :
    inner ℝ (act (Matrix.diagonal l) z) (act (hess V z) (act (Matrix.diagonal l) z)) =
      quad V l z := by
  rw [HessianVariationAux.inner_act_sum, quad]
  simp only [act_diag, mul_assoc]

theorem chaos_diag (l : Fin d → ℝ) (z : Vec d) :
    inner ℝ z (act (Matrix.diagonal l) z) - (Matrix.diagonal l).trace = cen l z := by
  rw [HessianVariationAux.inner_eq_sum, Matrix.trace_diagonal, cen, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [act_diag]; ring

theorem frobSq_diagonal (l : Fin d → ℝ) : frobSq (Matrix.diagonal l) = ∑ i, l i ^ 2 := by
  have := frobSq_diag (U := (1 : Mat d)) (w := l) (by simp)
  simpa using this

open scoped Matrix.Norms.L2Operator in
theorem matOpNorm_diagonal (l : Fin d → ℝ) : matOpNorm (Matrix.diagonal l) = ‖l‖ :=
  Matrix.l2_opNorm_diagonal (𝕜 := ℝ) l

theorem abs_le_matOpNorm (l : Fin d → ℝ) (i : Fin d) : |l i| ≤ matOpNorm (Matrix.diagonal l) := by
  rw [matOpNorm_diagonal]; exact norm_le_pi_norm l i

/-- `E e^{a x²} = (1 - 2a)^{-1/2}`. -/
theorem mgf_exact {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x => Real.exp (a * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (a * x ^ 2) ∂gaussianReal 0 1 = √(1 / (1 - 2 * a)) := by
  have h0 : 0 < 1 / 2 - a := by linarith
  have e (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  constructor
  · rw [integrable_gaussian_iff]
    simp only [e]
    exact (integrable_exp_neg_mul_sq h0).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have : (1 - 2 * a) ≠ 0 := by linarith
    have h0' := h0.ne'
    have := Real.pi_ne_zero
    field_simp

theorem mgf_diag_exact {a : Fin d → ℝ} (ha : ∀ j, a j < 1 / 2) :
    Integrable (fun z : Vec d => Real.exp (∑ j, a j * z j ^ 2)) (stdG d) ∧
      ∫ z : Vec d, Real.exp (∑ j, a j * z j ^ 2) ∂stdG d = ∏ j, √(1 / (1 - 2 * a j)) := by
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG d) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  simp only [Real.exp_sum]
  constructor
  · rw [← hlp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact Integrable.fintype_prod (f := fun j x => Real.exp (a j * x ^ 2))
      fun j => (mgf_exact (ha j)).1
  · rw [← hlp.integral_comp' fun z : Vec d => ∏ j, Real.exp (a j * z j ^ 2)]
    refine (integral_fintype_prod_eq_prod (fun j x => Real.exp (a j * x ^ 2))).trans ?_
    exact Finset.prod_congr rfl fun j _ => (mgf_exact (ha j)).2

/-- `log y ≤ (y - y⁻¹) / 2` at `y = (1 - x)⁻¹`. -/
theorem neg_log_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    -Real.log (1 - x) ≤ x / (1 - x) / 2 + x / 2 := by
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg h0])
  have h3 : HasSum (fun n : ℕ => x ^ (n + 1) / 2 + if n = 0 then x / 2 else 0)
      (x / (1 - x) / 2 + x / 2) := by
    refine HasSum.add ?_ (hasSum_ite_eq 0 (x / 2))
    have := ((hasSum_geometric_of_lt_one h0 h1).mul_left x).div_const 2
    simpa only [pow_succ', div_eq_mul_inv] using this
  refine hasSum_le (fun n => ?_) h2 h3
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, if_false, add_zero]
    refine div_le_div_of_nonneg_left (by positivity) two_pos ?_
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- `-½ (log (1 - 2a) + 2a) ≤ a² / (1 - 2c)` for `|a| ≤ c < 1/2`. -/
theorem scalar_log {a c : ℝ} (hac : |a| ≤ c) (hc : 2 * c < 1) :
    -(1 / 2) * (Real.log (1 - 2 * a) + 2 * a) ≤ a ^ 2 / (1 - 2 * c) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hac
  have hc0 : 0 ≤ c := (abs_nonneg a).trans hac
  rcases le_total 0 a with h | h
  · have h3 : 0 < 1 - 2 * a := by linarith
    have h4 := neg_log_le (x := 2 * a) (by linarith) (by linarith)
    have h5 : a ^ 2 / (1 - 2 * a) ≤ a ^ 2 / (1 - 2 * c) :=
      div_le_div_of_nonneg_left (sq_nonneg a) (by linarith) (by linarith)
    refine le_trans ?_ h5
    have h6 : a ^ 2 / (1 - 2 * a) = (2 * a / (1 - 2 * a) / 2 + 2 * a / 2) / 2 - a := by
      simp only [div_eq_mul_inv]
      linear_combination (-(a / 2)) * inv_mul_cancel₀ h3.ne'
    rw [h6]; linarith
  · have h3 := Real.le_log_one_add_of_nonneg (x := -(2 * a)) (by linarith)
    rw [← sub_eq_add_neg] at h3
    have h4 : -(2 * a) - 2 * a ^ 2 ≤ 2 * -(2 * a) / (-(2 * a) + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (neg_nonneg.2 h) (sq_nonneg a)]
    have h5 : a ^ 2 ≤ a ^ 2 / (1 - 2 * c) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg a, mul_nonneg hc0 (sq_nonneg a)]
    linarith

theorem log_mgf_cen {l : Fin d → ℝ} {s b : ℝ} (hb : ∀ i, |l i| ≤ b) (hs : 2 * |s| * b < 1) :
    Integrable (fun z => Real.exp (s * cen l z)) (stdG d) ∧
      ∫ z, Real.exp (s * cen l z) ∂stdG d =
        Real.exp (-(1 / 2) * ∑ i, (Real.log (1 - 2 * s * l i) + 2 * s * l i)) ∧
      -(1 / 2) * ∑ i, (Real.log (1 - 2 * s * l i) + 2 * s * l i) ≤
        s ^ 2 * (∑ i, l i ^ 2) / (1 - 2 * |s| * b) := by
  have ha (i : Fin d) : |s * l i| ≤ |s| * b := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg s)
  have ha' (i : Fin d) : s * l i < 1 / 2 := by linarith [(abs_le.1 (ha i)).2]
  obtain ⟨h1, h2⟩ := mgf_diag_exact ha'
  have e (z : Vec d) : Real.exp (s * cen l z) =
      Real.exp (-∑ i, s * l i) * Real.exp (∑ i, s * l i * z i ^ 2) := by
    rw [← Real.exp_add, cen, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨by simp only [e]; exact h1.const_mul _, ?_, ?_⟩
  · simp only [e]
    rw [integral_const_mul, h2, Finset.mul_sum]
    have e2 (i : Fin d) : √(1 / (1 - 2 * (s * l i))) =
        Real.exp (-(1 / 2) * Real.log (1 - 2 * s * l i)) := by
      have h3 : 0 < 1 - 2 * s * l i := by linarith [ha' i]
      rw [show 1 - 2 * (s * l i) = 1 - 2 * s * l i by ring, ← Real.exp_log (Real.sqrt_pos.2
        (one_div_pos.2 h3)), Real.log_sqrt (by positivity), one_div, Real.log_inv]
      congr 1; ring
    simp only [e2]
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have := scalar_log (ha i) (by linarith)
    rw [mul_pow, ← mul_assoc, ← mul_assoc] at this
    exact this

/-- The optimal Chernoff parameter. -/
theorem chernoff_alg {F b v : ℝ} (hF : 0 < F) (hb : 0 ≤ b) (hv : 0 < v) :
    ∃ s : ℝ, 0 < s ∧ 2 * s * b < 1 ∧
      s ^ 2 * F ^ 2 / (1 - 2 * s * b) = s * (2 * F * √v + 2 * b * v) - v ∧
      (F + 2 * b * √v) * s = √v := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 < w ∧ v = w ^ 2 :=
    ⟨√v, Real.sqrt_pos.2 hv, (Real.sq_sqrt hv.le).symm⟩
  rw [Real.sqrt_sq hw.le]
  have hD : 0 < F + 2 * b * w := by positivity
  have h1 : 1 - 2 * (w / (F + 2 * b * w)) * b = F / (F + 2 * b * w) := by field_simp; ring
  refine ⟨w / (F + 2 * b * w), by positivity, ?_, ?_, by field_simp⟩
  · have : 0 < F / (F + 2 * b * w) := by positivity
    linarith
  · rw [h1]
    field_simp
    ring

theorem tail_one {l : Fin d → ℝ} {F b v : ℝ} (hF : 0 ≤ F) (hlF : ∑ i, l i ^ 2 = F ^ 2)
    (hb0 : 0 ≤ b) (hb : ∀ i, |l i| ≤ b) (hv : 0 ≤ v) :
    (stdG d).real {z | 2 * F * √v + 2 * b * v < cen l z} ≤ Real.exp (-v) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  rcases hF.eq_or_lt with rfl | hF
  · have h0 (i : Fin d) : l i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (l i)).1
        (by simpa using hlF) i (Finset.mem_univ i)
      simpa using this
    have : {z : Vec d | 2 * 0 * √v + 2 * b * v < cen l z} = ∅ := by
      ext z
      have : 0 ≤ 2 * b * v := by positivity
      simpa [cen, h0] using this
    rw [this]
    simp [(Real.exp_pos _).le]
  · obtain ⟨s, hs, hsb, h1, -⟩ := chernoff_alg hF hb0 hv
    obtain ⟨h2, h3, h4⟩ := log_mgf_cen (s := s) hb (by rwa [abs_of_pos hs])
    rw [abs_of_pos hs, hlF, h1] at h4
    have h5 := measure_ge_le_exp_mul_mgf (μ := stdG d) (X := cen l) (t := s)
      (2 * F * √v + 2 * b * v) hs.le h2
    rw [mgf, h3] at h5
    have h6 : {z | 2 * F * √v + 2 * b * v < cen l z} ⊆ {z | 2 * F * √v + 2 * b * v ≤ cen l z} :=
      Set.ofPred_subset_ofPred.2 fun z hz => le_of_lt hz
    refine (measureReal_mono h6).trans (h5.trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- Gibbs' inequality with the sharp exponential moment. -/
theorem weighted_cen {w : Vec d → ℝ} {l : Fin d → ℝ} {F b t : ℝ} (hF : 0 ≤ F)
    (hlF : ∑ i, l i ^ 2 = F ^ 2) (hb0 : 0 ≤ b) (hb : ∀ i, |l i| ≤ b) (ht : 0 < t) (hw : PG w)
    (h0 : ∀ z, 0 ≤ w z) (h1 : ∀ z, w z ≤ Real.exp t) (hw1 : ∫ z, w z ∂stdG d = 1) :
    ∫ z, w z * cen l z ∂stdG d ≤ 2 * F * √t + 2 * b * t := by
  rcases hF.eq_or_lt with rfl | hF
  · have h0 (i : Fin d) : l i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (l i)).1
        (by simpa using hlF) i (Finset.mem_univ i)
      simpa using this
    simp only [cen, h0, zero_mul, Finset.sum_const_zero, mul_zero, integral_zero]
    positivity
  · obtain ⟨s, hs, hsb, h2, -⟩ := chernoff_alg hF hb0 ht
    obtain ⟨h3, h4, h5⟩ := log_mgf_cen (s := s) hb (by rwa [abs_of_pos hs])
    rw [abs_of_pos hs, hlF, h2] at h5
    have h6 := gibbs h0 h1 hw.integrable hw1
      (hw.mul ((PG.const s).mul (cen_pg l))).integrable h3 (h4.trans_le (Real.exp_le_exp.2 h5))
    have e : ∫ z, w z * (s * cen l z) ∂stdG d = s * ∫ z, w z * cen l z ∂stdG d := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [e] at h6
    exact le_of_mul_le_mul_left (by linarith) hs

/-! ### The paper's constants -/

theorem star [NeZero d] (hV : UniformCurvature V) :
    Normalized V (alphaRel V 1) (betaRel V 1) := by
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV (Matrix.PosDef.one (n := Fin d) (R := ℝ))
  exact ⟨hV.contDiff, hα, hαβ, fun θ => by simpa only [inv_one] using hb θ⟩

theorem hess_diag_mean (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (i : Fin d) :
    ∫ z, hess V z i i ∂stdG d = 1 := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  rw [(hess_mean h ho i i).2, Matrix.one_apply_eq]

theorem log_facts [NeZero d] (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    1 ≤ betaRel V 1 ∧ 1 ≤ Real.log (4 * betaRel V 1) ∧
      Real.exp (Real.log (4 * betaRel V 1)) = 4 * betaRel V 1 := by
  have hβ := WeightedHessianAux.one_le_beta (star hV) ho
  refine ⟨hβ, ?_, Real.exp_log (by linarith)⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem trace_diag_mul (l : Fin d → ℝ) (H : Mat d) :
    (Matrix.diagonal l * H).trace = ∑ i, l i * H i i := by
  simp [Matrix.trace, Matrix.diagonal_mul]

theorem sqrt_frobSq (X : Mat d) : √(frobSq X) ^ 2 = frobSq X := Real.sq_sqrt (frobSq_nonneg X)

theorem matOpNorm_nonneg (X : Mat d) : 0 ≤ matOpNorm X := norm_nonneg _

/-! ### Truncation of the chi-square variable -/

theorem chi_truncated {S : Finset (Fin d)} {r : ℕ} (hr : S.card ≤ r) {t A : ℝ} (ht : 1 ≤ t)
    (hA : A = r + 2 * √(r * t) + 2 * t) :
    ∫ z in {z : Vec d | A < ∑ i ∈ S, z i ^ 2}, ∑ i ∈ S, z i ^ 2 ∂stdG d ≤ A * Real.exp (-t) := by
  classical
  have ht0 : 0 < t := one_pos.trans_le ht
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hr)
    subst this
    simp only [Finset.sum_empty, integral_zero]
    positivity
  have hF : 0 < √(r : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hr0)
  have hF2 : √(r : ℝ) ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
  obtain ⟨s, hs, hsb, h1, h2⟩ := chernoff_alg hF zero_le_one ht0
  rw [hF2, mul_one] at h1
  rw [mul_one] at hsb h2
  set l : Fin d → ℝ := fun i => if i ∈ S then 1 else 0 with hl
  have hl1 (i : Fin d) : |l i| ≤ 1 := by by_cases hi : i ∈ S <;> simp [hl, hi]
  have hl2 : ∑ i, l i ^ 2 = (S.card : ℝ) := by simp [hl, ite_pow, Finset.sum_ite_mem]
  have hc (z : Vec d) : ∑ i ∈ S, z i ^ 2 = cen l z + S.card := by
    simp only [cen, hl, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  obtain ⟨h3, h4, h5⟩ := log_mgf_cen (s := s) hl1 (by rw [abs_of_pos hs]; linarith)
  rw [abs_of_pos hs, mul_one, hl2] at h5
  have hsq : √(r * t) = √(r : ℝ) * √t := Real.sqrt_mul (Nat.cast_nonneg r) t
  have ht2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have ht3 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hsA : 1 ≤ s * A := by
    have h6 : √(r : ℝ) + 2 * √t ≤ A * √t := by
      have h8 : 0 ≤ (r : ℝ) * √t := by positivity
      have h9 := mul_le_mul_of_nonneg_left ht hF.le
      have h10 := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t)
      have h11 : A * √t = r * √t + 2 * (√(r : ℝ) * t) + 2 * (t * √t) := by
        rw [hA, hsq]; linear_combination 2 * √(r : ℝ) * ht2
      linarith
    have h7 : √t * 1 ≤ √t * (s * A) := by nlinarith
    exact le_of_mul_le_mul_left h7 (one_pos.trans_le ht3)
  have hW : PG fun z : Vec d => ∑ i ∈ S, z i ^ 2 :=
    .sum _ fun i => by simpa only [sq] using (PG.coord (d := d) i).mul (.coord i)
  have hm : MeasurableSet {z : Vec d | A < ∑ i ∈ S, z i ^ 2} :=
    measurableSet_lt measurable_const hW.1.measurable
  have hE (z : Vec d) : A * Real.exp (s * (∑ i ∈ S, z i ^ 2 - A)) =
      A * Real.exp (s * (S.card - A)) * Real.exp (s * cen l z) := by
    rw [mul_assoc, ← Real.exp_add, hc]
    congr 2; ring
  have hI : Integrable (fun z : Vec d => A * Real.exp (s * (∑ i ∈ S, z i ^ 2 - A))) (stdG d) := by
    simp only [hE]; exact h3.const_mul _
  calc ∫ z in {z : Vec d | A < ∑ i ∈ S, z i ^ 2}, ∑ i ∈ S, z i ^ 2 ∂stdG d
      ≤ ∫ z in {z : Vec d | A < ∑ i ∈ S, z i ^ 2},
          A * Real.exp (s * (∑ i ∈ S, z i ^ 2 - A)) ∂stdG d := by
        refine setIntegral_mono_on hW.integrable.integrableOn hI.integrableOn hm fun z hz => ?_
        have hz' : A < ∑ i ∈ S, z i ^ 2 := hz
        have h8 := Real.add_one_le_exp (s * (∑ i ∈ S, z i ^ 2 - A))
        have h9 := mul_le_mul_of_nonneg_left h8 hA0
        have h10 := mul_le_mul_of_nonneg_right hsA (sub_nonneg.2 hz'.le)
        linarith
    _ ≤ ∫ z : Vec d, A * Real.exp (s * (∑ i ∈ S, z i ^ 2 - A)) ∂stdG d :=
        setIntegral_le_integral hI (.of_forall fun z => by positivity)
    _ ≤ A * Real.exp (-t) := by
        simp only [hE]
        rw [integral_const_mul, h4, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
        have hk : (S.card : ℝ) ≤ r := Nat.cast_le.2 hr
        have h11 : s ^ 2 * (S.card : ℝ) / (1 - 2 * s) ≤ s ^ 2 * r / (1 - 2 * s) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (sq_nonneg s)) (by linarith)
        have h12 := mul_le_mul_of_nonneg_left hk hs.le
        rw [hA, hsq]
        linarith

end Chaos

theorem rt_le {r t : ℝ} (hr : r ≤ 2 * t) (ht : 0 ≤ t) : √(r * t) ≤ 1.5 * t :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg t]⟩

end LocalIdentitiesAux

open LocalIdentitiesAux

/-! ## The proof of Lemma D.1 -/

section LemmaD1

/-- (D.1), for every symmetric `X`:
`E[(XZ)ᵀ∇²V(Z)(XZ)] = ‖X‖_F² + E[tr(X ∇²V(Z)) (ZᵀXZ - tr X)]`. -/
theorem weightedHessian_identity (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {X : Mat d}
    (hX : X.IsSymm) :
    ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d = frobSq X +
      ∫ z, (X * hess V z).trace * (inner ℝ z (act X z) - X.trace) ∂stdG d := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  have h0 := HessianVariationAux.zero_posDef (d := d)
  have hp : HessianVariationAux.prec (0 : Tan d) = 1 := by
    rw [HessianVariationAux.prec, HessianVariationAux.zero_param, inv_one]
  have hy (z : Vec d) : HessianVariationAux.ys 0 z = z := by
    simp [HessianVariationAux.ys, hp, act]
  have hl : law (0 : Tan d).param = stdG d := by
    rw [HessianVariationAux.zero_param, WeightedHessianAux.law_zero_one]
  set η : Tan d := Tan.mk 0 X
  have hη : η.mat = X := Tan.mat_mk hX
  have hη' : η.vec = 0 := rfl
  have h1 := HessianVariationAux.integral_ff_qs h h0 η
  have e1 (z : Vec d) : HessianVariationAux.ff V η z * HessianVariationAux.qs 0 η z =
      4⁻¹ * ((X * hess V z).trace * (inner ℝ z (act X z) - X.trace)) := by
    have hs (i j : Fin d) : hess V z i j = hess V z j i :=
      congrFun (congrFun (h.hess_isSymm z) j) i
    have : (X * hess V z).trace = ∑ i, ∑ j, X i j * hess V z i j := by
      rw [HessianVariationAux.trace_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
    rw [HessianVariationAux.ff, HessianVariationAux.qs, hy, hp, hη, hη', Matrix.one_mul, this]
    simp
    ring
  have e2 (z : Vec d) : HessianVariationAux.kk V 0 η z =
      4⁻¹ * inner ℝ (act X z) (act (hess V z) (act X z)) - 4⁻¹ * (X * hess V z * X).trace := by
    rw [HessianVariationAux.kk, HessianVariationAux.pp, hy, hp, hη, hη', Matrix.one_mul, zero_add,
      HessianVariationAux.act_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have i1 : HessianVariationAux.PG fun z => (X * hess V z * X).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    exact .sum _ fun i => .sum _ fun j => .sum _ fun k =>
      ((HessianVariationAux.pg_hess h _ _).const_mul _).mul (.const _)
  have i2 : HessianVariationAux.PG fun z => inner ℝ (act X z) (act (hess V z) (act X z)) := by
    simp only [HessianVariationAux.inner_act_sum]
    have hc (i : Fin d) : HessianVariationAux.PG fun z => act X z i := by
      have := HessianVariationAux.pg_affine 0 0 X i
      simpa only [hy, zero_add] using this
    exact .sum _ fun i => .sum _ fun j =>
      ((hc i).mul (HessianVariationAux.pg_hess h i j)).mul (hc j)
  have e3 : ∫ z, (X * hess V z * X).trace ∂stdG d = frobSq X := by
    have hi (i j : Fin d) := (WeightedHessianAux.hess_mean h ho i j).1
    have : ∀ z, (X * hess V z * X).trace = ∑ i, ∑ j, (X * X) j i * hess V z i j := fun z => by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        HessianVariationAux.trace_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _,
      frobSq_eq_trace, hX.eq]
    simp only [integral_finsetSum _ fun j _ => (hi _ j).const_mul _, integral_const_mul,
      (WeightedHessianAux.hess_mean h ho _ _).2, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  have j1 := (i1.integrable_law (0 : Tan d).param).const_mul 4⁻¹
  have j2 := (i2.integrable_law (0 : Tan d).param).const_mul 4⁻¹
  simp only [e1, e2] at h1
  rw [integral_sub j2 j1, integral_const_mul, integral_const_mul, integral_const_mul, hl, e3] at h1
  linarith

/-- The integrations by parts behind (D.1): `E[Z_i Z_j ∂_ij V] = E[(Z_j² - 1) ∂_ii V]` for `i ≠ j`,
and the diagonal terms satisfy the same identity after subtracting `E[∂_ii V] = 1`. -/
theorem weightedHessian_parts (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (∀ i j : Fin d, i ≠ j → ∫ z : Vec d, z i * z j * hess V z i j ∂stdG d =
      ∫ z : Vec d, (z j ^ 2 - 1) * hess V z i i ∂stdG d) ∧
    ∀ i : Fin d, ∫ z, hess V z i i ∂stdG d = 1 ∧
      ∫ z : Vec d, z i * z i * hess V z i i ∂stdG d - ∫ z, hess V z i i ∂stdG d =
        ∫ z : Vec d, (z i ^ 2 - 1) * hess V z i i ∂stdG d := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  refine ⟨fun i j hij => ?_, fun i => ⟨hess_diag_mean hV ho i, ?_⟩⟩
  · have := WeightedHessianAux.swap h hij
    simpa only [mul_comm] using this
  · rw [← integral_sub ((((WeightedHessianAux.PG.coord i).mul (.coord i)).mul
      (WeightedHessianAux.PG.hess h i i)).integrable) (WeightedHessianAux.PG.hess h i i).integrable]
    exact integral_congr_ae (.of_forall fun z => by ring)

/-- The Gaussian moment generating function of `ZᵀXZ - tr X` for `X = diag(λ)`: whenever
`2|s|‖X‖_op < 1`, it is finite and
`log E e^{s(ZᵀXZ - tr X)} = -½ ∑ᵢ [log(1 - 2sλᵢ) + 2sλᵢ] ≤ s²‖X‖_F² / (1 - 2|s|‖X‖_op)`. -/
theorem chaos_log_mgf {l : Fin d → ℝ} {X : Mat d} (hX : X = Matrix.diagonal l) {s : ℝ}
    (hs : 2 * |s| * matOpNorm X < 1) :
    Integrable (fun z => Real.exp (s * (inner ℝ z (act X z) - X.trace))) (stdG d) ∧
      Real.log (∫ z, Real.exp (s * (inner ℝ z (act X z) - X.trace)) ∂stdG d) =
        -(1 / 2) * ∑ i, (Real.log (1 - 2 * s * l i) + 2 * s * l i) ∧
      -(1 / 2) * ∑ i, (Real.log (1 - 2 * s * l i) + 2 * s * l i) ≤
        s ^ 2 * frobSq X / (1 - 2 * |s| * matOpNorm X) := by
  subst hX
  obtain ⟨h1, h2, h3⟩ := log_mgf_cen (abs_le_matOpNorm l) hs
  simp only [chaos_diag, frobSq_diagonal]
  exact ⟨h1, by rw [h2, Real.log_exp], h3⟩

/-- The Laurent–Massart estimate for arbitrary real eigenvalues:
`P(|ZᵀXZ - tr X| > 2‖X‖_F √v + 2‖X‖_op v) ≤ 2 e^{-v}` for `v ≥ 0` and every symmetric `X`. -/
theorem laurent_massart {X : Mat d} (hX : X.IsSymm) {v : ℝ} (hv : 0 ≤ v) :
    (stdG d).real {z | 2 * √(frobSq X) * √v + 2 * matOpNorm X * v <
      |inner ℝ z (act X z) - X.trace|} ≤ 2 * Real.exp (-v) := by
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag hX
  have hU : (stdG d).map (act U) = stdG d := by
    have := law_factor 0 U
    simp only [zero_add] at this
    rw [h1, WeightedHessianAux.law_zero_one] at this
    exact this.symm
  have hform (z : Vec d) : inner ℝ (act U z) (act X (act U z)) - X.trace =
      WeightedHessianAux.cen w z := by
    rw [← chaos_diag, h3, trace_diag h2, Matrix.trace_diagonal, HessianVariationAux.act_mul,
      HessianVariationAux.act_mul, ← HessianVariationAux.act_mul Uᵀ U, h2,
      HessianVariationAux.act_one, HessianVariationAux.inner_act U, ← HessianVariationAux.act_mul,
      h2, HessianVariationAux.act_one]
  have hF : ∑ i, w i ^ 2 = √(frobSq X) ^ 2 := by rw [sqrt_frobSq, h3, frobSq_diag h2]
  have hb (i : Fin d) : |w i| ≤ matOpNorm X := by
    have h4 : ‖act U (EuclideanSpace.single i 1)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        HessianVariationAux.inner_act, ← HessianVariationAux.act_mul, h2,
        HessianVariationAux.act_one, real_inner_self_eq_norm_sq]
      simp
    have h5 : act X (act U (EuclideanSpace.single i 1)) =
        w i • act U (EuclideanSpace.single i 1) := by
      rw [h3, HessianVariationAux.act_mul, HessianVariationAux.act_mul,
        ← HessianVariationAux.act_mul Uᵀ U, h2, HessianVariationAux.act_one,
        ← HessianVariationAux.act_smul]
      congr 1
      ext j
      rw [act_diag]
      by_cases h : j = i <;> simp [h]
    have h6 := (Matrix.toEuclideanCLM (𝕜 := ℝ) X).le_opNorm (act U (EuclideanSpace.single i 1))
    change ‖act X _‖ ≤ matOpNorm X * _ at h6
    rwa [h5, norm_smul, h4, mul_one, mul_one] at h6
  have hc : Continuous fun z : Vec d => inner ℝ z (act X z) - X.trace := by unfold act; fun_prop
  have hm : MeasurableSet {z : Vec d | 2 * √(frobSq X) * √v + 2 * matOpNorm X * v <
      |inner ℝ z (act X z) - X.trace|} := (isOpen_lt continuous_const hc.abs).measurableSet
  conv_lhs => rw [← hU]
  rw [map_measureReal_apply (by unfold act; fun_prop) hm]
  have hs : act U ⁻¹' {z : Vec d | 2 * √(frobSq X) * √v + 2 * matOpNorm X * v <
      |inner ℝ z (act X z) - X.trace|} ⊆
      {z | 2 * √(frobSq X) * √v + 2 * matOpNorm X * v < WeightedHessianAux.cen w z} ∪
      {z | 2 * √(frobSq X) * √v + 2 * matOpNorm X * v <
        WeightedHessianAux.cen (fun i => -w i) z} := by
    intro z hz
    change _ < |inner ℝ (act U z) (act X (act U z)) - X.trace| at hz
    rw [hform] at hz
    have : WeightedHessianAux.cen (fun i => -w i) z = -WeightedHessianAux.cen w z := by
      simp only [WeightedHessianAux.cen, neg_mul, Finset.sum_neg_distrib]
    rcases lt_abs.1 hz with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← this] at h; exact h)
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  have t1 := tail_one (Real.sqrt_nonneg _) hF (matOpNorm_nonneg X) hb hv
  have t2 := tail_one (l := fun i => -w i) (Real.sqrt_nonneg _) (by simpa using hF)
    (matOpNorm_nonneg X) (by simpa using hb) hv
  linarith

variable [NeZero d]

/-- For `X = diag(λ)`: `|tr(X∇²V)| ≤ tr(|X|∇²V) ≤ β⋆ tr|X|` and `E[tr(|X|∇²V(Z))] = tr|X|`. -/
theorem weightedHessian_abs_trace (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (l : Fin d → ℝ) :
    (∀ z, |(Matrix.diagonal l * hess V z).trace| ≤
        (Matrix.diagonal (fun i => |l i|) * hess V z).trace ∧
      (Matrix.diagonal (fun i => |l i|) * hess V z).trace ≤
        betaRel V 1 * (Matrix.diagonal fun i => |l i|).trace) ∧
    ∫ z, (Matrix.diagonal (fun i => |l i|) * hess V z).trace ∂stdG d =
      (Matrix.diagonal fun i => |l i|).trace := by
  have h := star hV
  simp only [trace_diag_mul, Matrix.trace_diagonal]
  refine ⟨fun z => ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_), ?_⟩, ?_⟩
  · rw [abs_mul, abs_of_nonneg (WeightedHessianAux.diag_nonneg h z i)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h.hess_entry_bound z i i))
      (abs_nonneg _)
  · rw [integral_finsetSum _ fun i _ =>
      ((WeightedHessianAux.PG.const _).mul (WeightedHessianAux.PG.hess h i i)).integrable]
    simp [integral_const_mul, hess_diag_mean hV ho]

/-- (D.2), for `X = diag(λ)` and `t = log(4β⋆)`:
`|E[tr(X∇²V(Z)) (ZᵀXZ - tr X)]| ≤ 4 tr|X| (‖X‖_F √t + ‖X‖_op t)`. -/
theorem weightedHessian_tail (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {l : Fin d → ℝ} {X : Mat d} (hX : X = Matrix.diagonal l) {t : ℝ}
    (ht : t = Real.log (4 * betaRel V 1)) :
    |∫ z, (X * hess V z).trace * (inner ℝ z (act X z) - X.trace) ∂stdG d| ≤
      4 * (∑ i, |l i|) * (√(frobSq X) * √t + matOpNorm X * t) := by
  subst hX
  have h := star hV
  obtain ⟨hβ, ht1, he⟩ := log_facts hV ho
  rw [← ht] at ht1 he
  have ht0 : 0 < t := one_pos.trans_le ht1
  set F := √(frobSq (Matrix.diagonal l)) with hF
  set b := matOpNorm (Matrix.diagonal l) with hb
  have hF2 : ∑ i, l i ^ 2 = F ^ 2 := by rw [hF, sqrt_frobSq, frobSq_diagonal]
  have hK : 0 ≤ F * √t + b * t := by
    have := matOpNorm_nonneg (Matrix.diagonal l)
    positivity
  have hw (i : Fin d) := WeightedHessianAux.PG.hess h i i
  have h1 (i : Fin d) : |∫ z, hess V z i i * WeightedHessianAux.cen l z ∂stdG d| ≤
      2 * (F * √t + b * t) := by
    have hu (z : Vec d) : hess V z i i ≤ Real.exp t := by
      rw [he]
      linarith [(le_abs_self _).trans (h.hess_entry_bound z i i)]
    have h2 := weighted_cen (Real.sqrt_nonneg _) hF2 (matOpNorm_nonneg _) (abs_le_matOpNorm l) ht0
      (hw i) (fun z => WeightedHessianAux.diag_nonneg h z i) hu (hess_diag_mean hV ho i)
    have h3 := weighted_cen (l := fun i => -l i) (Real.sqrt_nonneg _) (by simpa using hF2)
      (matOpNorm_nonneg _) (by simpa using abs_le_matOpNorm l) ht0
      (hw i) (fun z => WeightedHessianAux.diag_nonneg h z i) hu (hess_diag_mean hV ho i)
    have e : ∫ z, hess V z i i * WeightedHessianAux.cen (fun i => -l i) z ∂stdG d =
        -∫ z, hess V z i i * WeightedHessianAux.cen l z ∂stdG d := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [WeightedHessianAux.cen, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [e] at h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : ∫ z, (Matrix.diagonal l * hess V z).trace *
      (inner ℝ z (act (Matrix.diagonal l) z) - (Matrix.diagonal l).trace) ∂stdG d =
      ∑ i, l i * ∫ z, hess V z i i * WeightedHessianAux.cen l z ∂stdG d := by
    simp only [chaos_diag, trace_diag_mul, Finset.sum_mul, ← integral_const_mul]
    rw [integral_finsetSum _ fun i _ => (((WeightedHessianAux.PG.const (l i)).mul (hw i)).mul
      (WeightedHessianAux.cen_pg l)).integrable]
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun z => by ring)
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∑ i, |l i * ∫ z, hess V z i i * WeightedHessianAux.cen l z ∂stdG d| ≤
      (∑ i, |l i|) * (2 * (F * √t + b * t)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 i) (abs_nonneg _)
  have h5 : 0 ≤ (∑ i, |l i|) * (F * √t + b * t) :=
    mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hK
  linarith

omit [NeZero d] in
/-- The truncated chi-square moment: for `|S| ≤ r`, `t ≥ 1` and `A = r + 2√(rt) + 2t`,
`E[∑_{i∈S} Z_i²; ∑_{i∈S} Z_i² > A] ≤ e^{-t} (r + 3√(rt) + 4t)`. -/
theorem chiSq_truncated {S : Finset (Fin d)} {r : ℕ} (hr : S.card ≤ r) {t A : ℝ} (ht : 1 ≤ t)
    (hA : A = r + 2 * √(r * t) + 2 * t) :
    ∫ z in {z : Vec d | A < ∑ i ∈ S, z i ^ 2}, ∑ i ∈ S, z i ^ 2 ∂stdG d ≤
      Real.exp (-t) * (r + 3 * √(r * t) + 4 * t) := by
  refine (chi_truncated hr ht hA).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := Real.sqrt_nonneg (r * t)
  linarith

omit [NeZero d] in
/-- On the complementary event, `(XZ)(XZ)ᵀ ≼ A X²`, where `S` contains the indices of the nonzero
diagonal entries of `X = diag(λ)`. -/
theorem weightedHessian_outer_le {l : Fin d → ℝ} {S : Finset (Fin d)} (hS : ∀ i ∉ S, l i = 0)
    {X : Mat d} (hX : X = Matrix.diagonal l) {A : ℝ} {z : Vec d} (hz : ∑ i ∈ S, z i ^ 2 ≤ A) :
    Matrix.vecMulVec (act X z).ofLp (act X z).ofLp ≤ A • (X * X) := by
  classical
  subst hX
  rw [Matrix.le_iff]
  have hs : (A • (Matrix.diagonal l * Matrix.diagonal l) -
      Matrix.vecMulVec (act (Matrix.diagonal l) z).ofLp (act (Matrix.diagonal l) z).ofLp)ᵀ =
      A • (Matrix.diagonal l * Matrix.diagonal l) -
      Matrix.vecMulVec (act (Matrix.diagonal l) z).ofLp (act (Matrix.diagonal l) z).ofLp := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]
  refine (SpectralAux.posSemidef_iff_inner hs).2 fun v => ?_
  have e1 : inner ℝ v (act (A • (Matrix.diagonal l * Matrix.diagonal l) -
      Matrix.vecMulVec (act (Matrix.diagonal l) z).ofLp (act (Matrix.diagonal l) z).ofLp) v) =
      A * ∑ i, (v i * l i) ^ 2 - (∑ i, v i * l i * (if i ∈ S then z i else 0)) ^ 2 := by
    rw [HessianVariationAux.inner_act_sum, Finset.mul_sum, sq (∑ i, _), Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 (i : Fin d) : l i * (if i ∈ S then z i else 0) = l i * z i := by
      by_cases hi : i ∈ S <;> simp [hi, hS]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
      Matrix.vecMulVec_apply, act_diag, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    · exact Finset.sum_congr rfl fun j _ => by
        rw [← e2 i, ← e2 j]; ring
  rw [e1]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i * l i)
    fun i => if i ∈ S then z i else 0
  have h2 : ∑ i, (if i ∈ S then z i else 0) ^ 2 = ∑ i ∈ S, z i ^ 2 := by
    simp [ite_pow, Finset.sum_ite_mem]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left hz
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i * l i))
  linarith

/-- (D.3): if `X = diag(λ)` has at most `r` nonzero diagonal entries, with indices `S`, then with
`t = log(4β⋆)` and `A = r + 2√(rt) + 2t`,
`E[(XZ)ᵀ∇²V(Z)(XZ)] ≤ A‖X‖_F² + β⋆‖X‖_F² E[∑_S Z_i²; ∑_S Z_i² > A] ≤ 3(r + √(rt) + t)‖X‖_F²`. -/
theorem weightedHessian_sparse (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {l : Fin d → ℝ} {S : Finset (Fin d)} (hS : ∀ i, i ∈ S ↔ l i ≠ 0) {r : ℕ} (hr : S.card ≤ r)
    {X : Mat d} (hX : X = Matrix.diagonal l) {t A : ℝ} (ht : t = Real.log (4 * betaRel V 1))
    (hA : A = r + 2 * √(r * t) + 2 * t) :
    ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d ≤ A * frobSq X +
        betaRel V 1 * frobSq X *
          ∫ z in {z : Vec d | A < ∑ i ∈ S, z i ^ 2}, ∑ i ∈ S, z i ^ 2 ∂stdG d ∧
      A * frobSq X + betaRel V 1 * frobSq X *
          ∫ z in {z : Vec d | A < ∑ i ∈ S, z i ^ 2}, ∑ i ∈ S, z i ^ 2 ∂stdG d ≤
        3 * (r + √(r * t) + t) * frobSq X := by
  have h := star hV
  obtain ⟨hβ, ht1, he⟩ := log_facts hV ho
  rw [← ht] at ht1 he
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hβ0 : 0 ≤ betaRel V 1 := zero_le_one.trans hβ
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hS0 : ∀ i ∉ S, l i = 0 := fun i hi => not_not.1 fun h => hi ((hS i).2 h)
  have hF0 := frobSq_nonneg X
  constructor
  · subst hX
    set W : Vec d → ℝ := fun z => ∑ i ∈ S, z i ^ 2 with hW
    have hWp : WeightedHessianAux.PG W := .sum _ fun i => by
      simpa only [sq] using (WeightedHessianAux.PG.coord (d := d) i).mul (.coord i)
    have hm : MeasurableSet {z : Vec d | A < W z} :=
      measurableSet_lt measurable_const hWp.1.measurable
    have hD : WeightedHessianAux.PG fun z => ∑ i, l i ^ 2 * hess V z i i :=
      .sum _ fun i => (WeightedHessianAux.PG.const _).mul (WeightedHessianAux.PG.hess h i i)
    have hD0 (z : Vec d) : 0 ≤ ∑ i, l i ^ 2 * hess V z i i := Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (WeightedHessianAux.diag_nonneg h z i)
    have p (z : Vec d) : WeightedHessianAux.quad V l z ≤ A * ∑ i, l i ^ 2 * hess V z i i +
        betaRel V 1 * frobSq (Matrix.diagonal l) * {z : Vec d | A < W z}.indicator W z := by
      by_cases hz : A < W z
      · rw [Set.indicator_of_mem (show z ∈ {z : Vec d | A < W z} from hz), ← form_diag]
        have h1 := (le_abs_self _).trans ((HessianVariationAux.hess_facts h z).1
          (act (Matrix.diagonal l) z) (act (Matrix.diagonal l) z))
        have h2 : ‖act (Matrix.diagonal l) z‖ ^ 2 ≤ frobSq (Matrix.diagonal l) * W z := by
          rw [EuclideanSpace.real_norm_sq_eq, frobSq_diagonal, hW, Finset.mul_sum,
            ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
              rw [act_diag, hS0 i hi]; ring]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [act_diag, mul_pow]
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun i => l i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_left h2 hβ0
        have h4 := mul_nonneg hA0 (hD0 z)
        nlinarith
      · rw [Set.indicator_of_notMem (show z ∉ {z : Vec d | A < W z} from hz), mul_zero, add_zero,
          ← form_diag]
        have h1 := trace_mul_mono (weightedHessian_outer_le hS0 rfl (not_lt.1 hz))
          (WeightedHessianAux.hess_psd h z).nonneg
        rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.diagonal_mul_diagonal, trace_diag_mul,
          smul_eq_mul] at h1
        refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
        · rw [HessianVariationAux.inner_act_sum, HessianVariationAux.trace_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.vecMulVec_apply, show hess V z j i = hess V z i j from
            congrFun (congrFun (h.hess_isSymm z) i) j]
          ring
        · simp only [sq]
    have i1 := (hD.integrable).const_mul A
    have i2 : Integrable (fun z => betaRel V 1 * frobSq (Matrix.diagonal l) *
        {z : Vec d | A < W z}.indicator W z) (stdG d) :=
      (hWp.integrable.indicator hm).const_mul _
    simp only [form_diag]
    refine (integral_mono (WeightedHessianAux.quad_pg h l).integrable (i1.add i2) p).trans
      (le_of_eq ?_)
    rw [integral_add' i1 i2, integral_const_mul, integral_const_mul, integral_indicator hm,
      integral_finsetSum _ fun i _ => ((WeightedHessianAux.PG.const _).mul
        (WeightedHessianAux.PG.hess h i i)).integrable]
    simp only [integral_const_mul, hess_diag_mean hV ho, mul_one, frobSq_diagonal]
    rfl
  · have h1 := chiSq_truncated hr ht1 hA
    have h2 : betaRel V 1 * Real.exp (-t) = 1 / 4 := by
      rw [Real.exp_neg, he]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ0 hF0)
    have h4 : betaRel V 1 * frobSq X * (Real.exp (-t) * (r + 3 * √(r * t) + 4 * t)) =
        1 / 4 * (r + 3 * √(r * t) + 4 * t) * frobSq X := by rw [← h2]; ring
    have h5 : 0 ≤ (1.75 * r + 0.25 * √(r * t)) * frobSq X := by positivity
    rw [h4] at h3
    rw [hA] at h3 ⊢
    linarith

/-- For `‖X‖_F = 1` and `d ≤ 2t`, (D.3) gives `E[(XZ)ᵀ∇²V(Z)(XZ)] ≤ 14 t`. -/
theorem weightedHessian_low_dim (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {l : Fin d → ℝ} {X : Mat d} (hX : X = Matrix.diagonal l) (hF : frobSq X = 1) {t : ℝ}
    (ht : t = Real.log (4 * betaRel V 1)) (hd : (d : ℝ) ≤ 2 * t) :
    ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d ≤ 14 * t := by
  classical
  have ht0 : 0 ≤ t := by rw [ht]; exact zero_le_one.trans (log_facts hV ho).2.1
  obtain ⟨h1, h2⟩ := weightedHessian_sparse hV ho (S := Finset.univ.filter fun i => l i ≠ 0)
    (by simp) (r := d) ((Finset.card_le_univ _).trans (by simp)) hX ht rfl
  refine (h1.trans h2).trans ?_
  rw [hF, mul_one]
  linarith [rt_le hd ht0]

omit [NeZero d] in
/-- The indices of `k ≤ d` largest diagonal entries in absolute value. -/
theorem exists_largest (l : Fin d → ℝ) {k : ℕ} (hk : k ≤ d) :
    ∃ S : Finset (Fin d), S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, |l j| ≤ |l i| := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, h1, h2⟩ := ih (by omega)
    obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Sᶜ (fun i => |l i|)
      (Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin]; omega))
    refine ⟨insert i S, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), h1],
      fun a ha j hj => ?_⟩
    rw [Finset.mem_insert, not_or] at hj
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hm j (Finset.mem_compl.2 hj.2)
    · exact h2 a ha j hj.2

/-- For `‖X‖_F = 1` and `d > 2t`, let `X₁` retain `⌈t⌉` largest diagonal entries of `X = diag(λ)` in
absolute value and `X₂ = X - X₁`. Then `E[(X₁Z)ᵀ∇²V(Z)(X₁Z)] ≤ 14t`, `‖X₂‖_op ≤ t^{-1/2}`,
`tr|X₂| ≤ √d ‖X₂‖_F`,
`E[(X₂Z)ᵀ∇²V(Z)(X₂Z)] ≤ ‖X₂‖_F² + 4√(dt)(‖X₂‖_F² + ‖X₂‖_F) ≤ 9√(dt)`, and
`E[(XZ)ᵀ∇²V(Z)(XZ)] ≤ 2E[(X₁Z)ᵀ∇²V(Z)(X₁Z)] + 2E[(X₂Z)ᵀ∇²V(Z)(X₂Z)] ≤ 28t + 18√(dt)
≤ 32(t + √(dt))`. -/
theorem weightedHessian_split (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {l : Fin d → ℝ} {X X₁ X₂ : Mat d} (hX : X = Matrix.diagonal l) (hF : frobSq X = 1) {t : ℝ}
    (ht : t = Real.log (4 * betaRel V 1)) (hd : 2 * t < d) {S : Finset (Fin d)}
    (hS : S.card = ⌈t⌉₊) (hS' : ∀ i ∈ S, ∀ j ∉ S, |l j| ≤ |l i|)
    (hX₁ : X₁ = Matrix.diagonal fun i => if i ∈ S then l i else 0) (hX₂ : X₂ = X - X₁) :
    ∫ z, inner ℝ (act X₁ z) (act (hess V z) (act X₁ z)) ∂stdG d ≤ 14 * t ∧
      matOpNorm X₂ ≤ (√t)⁻¹ ∧
      ∑ i, |X₂ i i| ≤ √d * √(frobSq X₂) ∧
      ∫ z, inner ℝ (act X₂ z) (act (hess V z) (act X₂ z)) ∂stdG d ≤
        frobSq X₂ + 4 * √(d * t) * (frobSq X₂ + √(frobSq X₂)) ∧
      frobSq X₂ + 4 * √(d * t) * (frobSq X₂ + √(frobSq X₂)) ≤ 9 * √(d * t) ∧
      ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d ≤
        2 * ∫ z, inner ℝ (act X₁ z) (act (hess V z) (act X₁ z)) ∂stdG d +
          2 * ∫ z, inner ℝ (act X₂ z) (act (hess V z) (act X₂ z)) ∂stdG d ∧
      2 * ∫ z, inner ℝ (act X₁ z) (act (hess V z) (act X₁ z)) ∂stdG d +
          2 * ∫ z, inner ℝ (act X₂ z) (act (hess V z) (act X₂ z)) ∂stdG d ≤
        28 * t + 18 * √(d * t) ∧
      28 * t + 18 * √(d * t) ≤ 32 * (t + √(d * t)) := by
  classical
  have h := star hV
  have ht1 : 1 ≤ t := by rw [ht]; exact (log_facts hV ho).2.1
  have ht0 : 0 < t := one_pos.trans_le ht1
  set m : Fin d → ℝ := fun i => if i ∈ S then 0 else l i with hm
  have e2 : X₂ = Matrix.diagonal m := by
    rw [hX₂, hX₁, hX, Matrix.diagonal_sub]
    congr 1; funext i
    by_cases hi : i ∈ S <;> simp [hm, hi]
  have hl2 : ∑ i, l i ^ 2 = 1 := by rw [← frobSq_diagonal, ← hX, hF]
  have hf1 : frobSq X₁ ≤ 1 := by
    rw [hX₁, frobSq_diagonal, ← hl2]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi, sq_nonneg]
  have hf2 : frobSq X₂ ≤ 1 := by
    rw [e2, frobSq_diagonal, ← hl2]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hm, hi, sq_nonneg]
  have hf20 := frobSq_nonneg X₂
  have hs0 := Real.sqrt_nonneg (frobSq X₂)
  have hs1 : √(frobSq X₂) ≤ 1 := Real.sqrt_le_one.2 hf2
  have hdt : 1 ≤ √(d * t) := Real.one_le_sqrt.2 (by nlinarith)
  -- the retained part
  have c1 : ∫ z, inner ℝ (act X₁ z) (act (hess V z) (act X₁ z)) ∂stdG d ≤ 14 * t := by
    have hc : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one ht0.le]
    obtain ⟨h1, h2⟩ := weightedHessian_sparse hV ho (S := S.filter fun i => l i ≠ 0)
      (l := fun i => if i ∈ S then l i else 0) (fun i => by by_cases hi : i ∈ S <;> simp [hi])
      (r := ⌈t⌉₊) ((Finset.card_filter_le _ _).trans hS.le) hX₁ ht rfl
    have h3 : 0 ≤ 3 * (⌈t⌉₊ + √(⌈t⌉₊ * t) + t) := by positivity
    refine (h1.trans h2).trans ((mul_le_mul_of_nonneg_left hf1 h3).trans ?_)
    linarith [rt_le hc ht0.le]
  -- the operator norm of the remainder
  have c2 : matOpNorm X₂ ≤ (√t)⁻¹ := by
    rw [e2, matOpNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    by_cases hj : j ∈ S
    · simp only [hm, hj, if_true, norm_zero]; positivity
    simp only [hm, hj, if_false, Real.norm_eq_abs]
    have h1 : (S.card : ℝ) * l j ^ 2 ≤ 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← hl2]
      refine (Finset.sum_le_sum fun i hi => sq_le_sq.2 (hS' i hi j hj)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun i _ _ => sq_nonneg (l i)
    rw [hS] at h1
    have h2 : t * l j ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.le_ceil t) (sq_nonneg _)).trans h1
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [inv_pow, Real.sq_sqrt ht0.le, ← one_div, le_div_iff₀ ht0]
    linarith
  have c3 : ∑ i, |X₂ i i| ≤ √d * √(frobSq X₂) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) fun i => |X₂ i i|
    rw [e2, frobSq_diagonal]
    rw [e2] at h1
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs, Matrix.diagonal_apply_eq] using h1
  have c4 : ∫ z, inner ℝ (act X₂ z) (act (hess V z) (act X₂ z)) ∂stdG d ≤
      frobSq X₂ + 4 * √(d * t) * (frobSq X₂ + √(frobSq X₂)) := by
    have h1 := weightedHessian_identity hV ho
      (show X₂.IsSymm by rw [e2]; exact Matrix.diagonal_transpose m)
    have h2 := (le_abs_self _).trans (weightedHessian_tail hV ho e2 ht)
    have h3 : ∑ i, |m i| = ∑ i, |X₂ i i| := by rw [e2]; simp only [Matrix.diagonal_apply_eq]
    rw [h3] at h2
    have h4 : matOpNorm X₂ * t ≤ √t := by
      refine (mul_le_mul_of_nonneg_right c2 ht0.le).trans (le_of_eq ?_)
      rw [inv_mul_eq_div, Real.div_sqrt]
    have h5 : √(frobSq X₂) * √t + matOpNorm X₂ * t ≤ (√(frobSq X₂) + 1) * √t := by linarith
    have h6 : 0 ≤ √(frobSq X₂) * √t + matOpNorm X₂ * t := by
      have := matOpNorm_nonneg X₂
      positivity
    have h7 := mul_le_mul c3 h5 h6 (by positivity)
    have h8 : √d * √(frobSq X₂) * ((√(frobSq X₂) + 1) * √t) =
        √(d * t) * (frobSq X₂ + √(frobSq X₂)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d)]
      linear_combination √d * √t * sqrt_frobSq X₂
    rw [h8] at h7
    rw [h1]
    linarith
  have c5 : frobSq X₂ + 4 * √(d * t) * (frobSq X₂ + √(frobSq X₂)) ≤ 9 * √(d * t) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hf2 hs1) (by positivity : 0 ≤ 4 * √(d * t))
    linarith
  have c6 : ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d ≤
      2 * ∫ z, inner ℝ (act X₁ z) (act (hess V z) (act X₁ z)) ∂stdG d +
        2 * ∫ z, inner ℝ (act X₂ z) (act (hess V z) (act X₂ z)) ∂stdG d := by
    have i1 := (WeightedHessianAux.quad_pg h fun i => if i ∈ S then l i else 0).integrable.const_mul 2
    have i2 := (WeightedHessianAux.quad_pg h m).integrable.const_mul 2
    rw [hX₁, e2, hX]
    simp only [form_diag]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (WeightedHessianAux.quad_pg h l).integrable (i1.add i2) fun z => ?_
    have := WeightedHessianAux.quad_add_le h (fun i => if i ∈ S then l i else 0) m z
    refine le_trans (le_of_eq ?_) this
    congr 1; funext i
    by_cases hi : i ∈ S <;> simp [hm, hi]
  exact ⟨c1, c2, c3, c4, c5, c6, by linarith, by linarith⟩

end LemmaD1

/-! ## The proof of Lemma D.4 -/

section LemmaD4

open Filter HessianVariationAux
open scoped Topology

/-- The kernel `𝒦_{ξ,η}(x)` of (D.9) at the base point `a = (m, C)`, with `y = ys a x = C⁻¹(x - m)`,
`ξ = (u, U)` and `η = (v, W)`. -/
noncomputable def kerK (V : Vec d → ℝ) (a ξ η : Tan d) (x : Vec d) : ℝ :=
  inner ℝ ξ.vec (act (hess V x) η.vec) +
    inner ℝ ξ.vec (act (hess V x) (act η.mat (ys a x))) / 2 +
    inner ℝ η.vec (act (hess V x) (act ξ.mat (ys a x))) / 2 +
    (inner ℝ (act ξ.mat (ys a x)) (act (hess V x) (act η.mat (ys a x))) -
      (a.param.2⁻¹ * ξ.mat * hess V x * η.mat).trace) / 4

/-- `Dy[ζ] = -C⁻¹w - C⁻¹Yy` for `ζ = (w, Y)`. -/
noncomputable def dotY (a ζ : Tan d) (x : Vec d) : Vec d :=
  -act a.param.2⁻¹ ζ.vec - act a.param.2⁻¹ (act ζ.mat (ys a x))

/-- The derivative `D𝒦_{ξ,η}[ζ]` of the kernel at fixed `x`. -/
noncomputable def kerD (V : Vec d → ℝ) (a ξ η ζ : Tan d) (x : Vec d) : ℝ :=
  inner ℝ ξ.vec (act (hess V x) (act η.mat (dotY a ζ x))) / 2 +
    inner ℝ η.vec (act (hess V x) (act ξ.mat (dotY a ζ x))) / 2 +
    (inner ℝ (act ξ.mat (dotY a ζ x)) (act (hess V x) (act η.mat (ys a x))) +
      inner ℝ (act ξ.mat (ys a x)) (act (hess V x) (act η.mat (dotY a ζ x))) +
      (a.param.2⁻¹ * ζ.mat * a.param.2⁻¹ * ξ.mat * hess V x * η.mat).trace) / 4

/-- The norm of `L²(ρ_a)`. -/
noncomputable def lawL2 (a : Tan d) (f : Vec d → ℝ) : ℝ := √(∫ x, f x ^ 2 ∂law a.param)

namespace LocalIdentitiesAux

variable {α β : ℝ}

/-! ### Polarization -/

theorem dotY_eq (a ζ : Tan d) (x : Vec d) : dotY a ζ x = yd a ζ x := by
  rw [yd, act_add, neg_add']; rfl

theorem trace_flip {P A H B : Mat d} (hP : Pᵀ = P) (hA : Aᵀ = A) (hH : Hᵀ = H) (hB : Bᵀ = B) :
    (P * (B * H * A)).trace = (P * A * H * B).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    hP, hA, hH, hB, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem kk_add (h : Normalized V α β) (a ξ η : Tan d) (x : Vec d) :
    kk V a (ξ + η) x = kk V a ξ x + kk V a η x + 2 * kerK V a ξ η x := by
  have hs : (hess V x)ᵀ = hess V x := h.hess_isSymm x
  have e1 := trace_flip (prec_symm a) ξ.mat_transpose hs η.mat_transpose
  have e2 : (prec a * ((ξ.mat + η.mat) * hess V x * (ξ.mat + η.mat))).trace =
      (prec a * (ξ.mat * hess V x * ξ.mat)).trace + (prec a * (η.mat * hess V x * η.mat)).trace +
        2 * (a.param.2⁻¹ * ξ.mat * hess V x * η.mat).trace := by
    have e3 : (prec a * (ξ.mat * hess V x * η.mat)).trace =
        (prec a * ξ.mat * hess V x * η.mat).trace := by simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    rw [e1, e3, ← prec]; ring
  simp only [kk, kerK, pp, Tan.vec_add, Tan.mat_add, e2]
  rw [add_act]
  simp only [smul_add, act_add, act_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  rw [inner_symm hs η.vec ξ.vec, inner_symm hs (act ξ.mat (ys a x)) ξ.vec,
    inner_symm hs (act ξ.mat (ys a x)) η.vec, inner_symm hs (act η.mat (ys a x)) ξ.vec,
    inner_symm hs (act η.mat (ys a x)) η.vec,
    inner_symm hs (act η.mat (ys a x)) (act ξ.mat (ys a x))]
  ring

theorem kd_add (h : Normalized V α β) (a ξ η ζ : Tan d) (x : Vec d) :
    kd V a (ξ + η) ζ x = kd V a ξ ζ x + kd V a η ζ x + 2 * kerD V a ξ η ζ x := by
  have hs : (hess V x)ᵀ = hess V x := h.hess_isSymm x
  have hQ : (prec a * ζ.mat * prec a)ᵀ = prec a * ζ.mat * prec a := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, prec_symm, ζ.mat_transpose, Matrix.mul_assoc]
  have e1 := trace_flip hQ ξ.mat_transpose hs η.mat_transpose
  have e2 : (prec a * ζ.mat * prec a * ((ξ.mat + η.mat) * hess V x * (ξ.mat + η.mat))).trace =
      (prec a * ζ.mat * prec a * (ξ.mat * hess V x * ξ.mat)).trace +
        (prec a * ζ.mat * prec a * (η.mat * hess V x * η.mat)).trace +
        2 * (a.param.2⁻¹ * ζ.mat * a.param.2⁻¹ * ξ.mat * hess V x * η.mat).trace := by
    have e3 : (prec a * ζ.mat * prec a * (ξ.mat * hess V x * η.mat)).trace =
        (prec a * ζ.mat * prec a * ξ.mat * hess V x * η.mat).trace := by
      simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at e1 e3 ⊢
    rw [e1, e3, ← prec]; ring
  simp only [kd, kerD, pp, Tan.vec_add, Tan.mat_add, e2, dotY_eq]
  rw [add_act, add_act]
  simp only [smul_add, act_add, act_smul, inner_add_left, inner_add_right, inner_smul_right]
  rw [inner_symm hs (act η.mat (yd a ζ x)) ξ.vec, inner_symm hs (act ξ.mat (yd a ζ x)) η.vec,
    inner_symm hs (act η.mat (yd a ζ x)) (act ξ.mat (ys a x))]
  ring

theorem kerK_eq (h : Normalized V α β) (a ξ η : Tan d) (x : Vec d) :
    kerK V a ξ η x = 2⁻¹ * (kk V a (ξ + η) x - kk V a ξ x - kk V a η x) := by
  rw [kk_add h]; ring

theorem kerD_eq (h : Normalized V α β) (a ξ η ζ : Tan d) (x : Vec d) :
    kerD V a ξ η ζ x = 2⁻¹ * (kd V a (ξ + η) ζ x - kd V a ξ ζ x - kd V a η ζ x) := by
  rw [kd_add h]; ring

theorem pg_kerK (h : Normalized V α β) (a ξ η : Tan d) : PG (kerK V a ξ η) := by
  rw [show kerK V a ξ η = _ from funext (kerK_eq h a ξ η)]
  exact (((pg_kk h _ _).sub (pg_kk h _ _)).sub (pg_kk h _ _)).const_mul _

theorem pg_kerD (h : Normalized V α β) (a ξ η ζ : Tan d) : PG (kerD V a ξ η ζ) := by
  rw [show kerD V a ξ η ζ = _ from funext (kerD_eq h a ξ η ζ)]
  exact (((pg_kd h _ _ _).sub (pg_kd h _ _ _)).sub (pg_kd h _ _ _)).const_mul _

theorem integral_polar {μ : Measure (Vec d)} {f g k : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hk : Integrable k μ) : ∫ x, 2⁻¹ * (f x - g x - k x) ∂μ =
      2⁻¹ * (∫ x, f x ∂μ - ∫ x, g x ∂μ - ∫ x, k x ∂μ) := by
  rw [integral_const_mul, integral_sub (hf.sub' hg) hk, integral_sub hf hg]

/-- The Hessian of the objective, before polarization. -/
theorem second_diag (h : Normalized V α β) {a : Tan d} (ha : a.param.2.PosDef) :
    ∃ D : Tan d →L[ℝ] Tan d →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (objT V)) D a ∧
      (∀ ξ η, D ξ η = D η ξ) ∧ ∀ η, D η η = phi V a η := by
  obtain ⟨D, h1, h2⟩ := JJ_hasFDerivAt h ha
  let T : Tan d →L[ℝ] (Tan d →L[ℝ] ℝ) := innerSL ℝ
  have h3 : fderiv ℝ (objT V) =ᶠ[𝓝 a] fun ξ => T (JJ V ξ) := by
    filter_upwards [posDef_eventually ha] with ξ hξ using (objT_hasGradientAt h hξ).hasFDerivAt.fderiv
  refine ⟨T.comp D, (T.hasFDerivAt.comp a h1).congr_of_eventuallyEq h3,
    deriv_symm h ha h1, fun η => ?_⟩
  change inner ℝ (D η) η = _
  rw [h2, integral_ff_qs h ha, phi]

theorem second_formula (h : Normalized V α β) {a : Tan d} (ha : a.param.2.PosDef) :
    DifferentiableAt ℝ (fderiv ℝ (objT V)) a ∧ ∀ ξ η : Tan d,
      fderiv ℝ (fderiv ℝ (objT V)) a ξ η = ∫ x, kerK V a ξ η x ∂law a.param +
        1 / 2 * (a.param.2⁻¹ * ξ.mat * a.param.2⁻¹ * η.mat).trace := by
  obtain ⟨D, h1, h2, h3⟩ := second_diag h ha
  refine ⟨h1.differentiableAt, fun ξ η => ?_⟩
  rw [h1.fderiv]
  have h4 := h3 (ξ + η)
  simp only [map_add, add_apply] at h4
  rw [h3, h3, h2 η ξ] at h4
  simp only [kerK_eq h]
  rw [integral_polar ((pg_kk h _ _).integrable_law _) ((pg_kk h _ _).integrable_law _)
    ((pg_kk h _ _).integrable_law _)]
  have h5 : (prec a * (ξ + η).mat * prec a * (ξ + η).mat).trace =
      (prec a * ξ.mat * prec a * ξ.mat).trace + (prec a * η.mat * prec a * η.mat).trace +
        2 * (prec a * ξ.mat * prec a * η.mat).trace := by
    have h6 : (prec a * η.mat * prec a * ξ.mat).trace =
        (prec a * ξ.mat * prec a * η.mat).trace := by
      rw [Matrix.mul_assoc (prec a * η.mat), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [Tan.mat_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    rw [h6]; ring
  simp only [phi, h5] at h4
  change _ = _ + 1 / 2 * (prec a * ξ.mat * prec a * η.mat).trace
  linarith

/-! ### Derivatives at a general base point -/

/-- `Tan.vec` as a continuous linear map. -/
noncomputable def vecL (d : ℕ) : Tan d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
  { toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul }

open scoped Matrix.Norms.L2Operator in
theorem ys_hasFDerivAt {a : Tan d} (ha : a.param.2.PosDef) (x : Vec d) :
    ∃ L : Tan d →L[ℝ] Vec d, HasFDerivAt (fun a : Tan d => ys a x) L a ∧
      ∀ ζ, L ζ = yd a ζ x := by
  let T : Mat d →L[ℝ] Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => map_smul _ c A }
  obtain ⟨-, L, h1, h2⟩ := prec_hasFDerivAt ha
  have h4 : HasFDerivAt (fun a : Tan d => T (prec a)) (T.comp L) a := T.hasFDerivAt.comp a h1
  have h5 : HasFDerivAt (fun a : Tan d => x - a.vec) (-vecL d) a :=
    (vecL d).hasFDerivAt.const_sub x
  refine ⟨_, h4.clm_apply h5, fun ζ => ?_⟩
  change act (prec a) (-ζ.vec) + act (L ζ) (x - a.vec) = _
  rw [h2, neg_act, act_mul, act_mul, yd, act_add, act_neg, ys]
  abel

theorem kk_hasFDerivAt (h : Normalized V α β) {a : Tan d} (ha : a.param.2.PosDef) (η : Tan d)
    (x : Vec d) : ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun a : Tan d => kk V a η x) L a ∧
      ∀ ζ, L ζ = kd V a η ζ x := by
  obtain ⟨Y, h0, h0'⟩ := ys_hasFDerivAt ha x
  have h1 := (((Matrix.toEuclideanCLM (𝕜 := ℝ) η.mat : Vec d →L[ℝ] Vec d).hasFDerivAt.comp a
    h0).const_smul (2⁻¹ : ℝ)).const_add η.vec
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess V x) : Vec d →L[ℝ] Vec d).hasFDerivAt.comp a h1
  obtain ⟨L, h3, h4⟩ := trace_prec_hasFDerivAt ha (η.mat * hess V x * η.mat)
  refine ⟨_, (h1.inner ℝ h2).sub (h3.mul_const 4⁻¹) |>.congr_of_eventuallyEq
    (.of_forall fun b => ?_), fun ζ => ?_⟩
  · change kk V b η x = _
    rw [kk, div_eq_mul_inv]; rfl
  · change inner ℝ (pp a η x) (act (hess V x) ((2⁻¹ : ℝ) • act η.mat (Y ζ))) +
      inner ℝ ((2⁻¹ : ℝ) • act η.mat (Y ζ)) (act (hess V x) (pp a η x)) - 4⁻¹ * L ζ = _
    rw [h4, h0', inner_symm (h.hess_isSymm x) (pp a η x), kd, inner_smul_left]
    simp only [conj_trivial]
    ring

/-- Differentiation of `E[𝒦]` on the diagonal, at a general base point. -/
theorem expect_kk_hasFDerivAt (h : Normalized V α β) {a : Tan d} (ha : a.param.2.PosDef)
    (η : Tan d) : ∃ L : Tan d →L[ℝ] ℝ,
      HasFDerivAt (fun a : Tan d => ∫ x, kk V a η x ∂law a.param) L a ∧
      ∀ ζ, L ζ = ∫ x, (kd V a η ζ x + kk V a η x * qs a ζ x) ∂law a.param := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  set M := 2 + β + √(frobSq (prec a) + 1) + (‖a.vec‖ + 1) + √(frobSq η.mat) + ‖η.vec‖ with hM
  have r1 := Real.sqrt_nonneg (frobSq (prec a) + 1)
  have r2 := Real.sqrt_nonneg (frobSq η.mat)
  have r4 := norm_nonneg a.vec
  have r5 := norm_nonneg η.vec
  have hs {a b : ℝ} (ha : 0 ≤ a) (hab : √a ≤ b) : a ≤ b ^ 2 := by
    rw [← Real.sq_sqrt ha]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hab 2
  have h1 : ∀ᶠ b in 𝓝 a, frobSq (prec b) < frobSq (prec a) + 1 :=
    (frobSq_continuous.continuousAt.comp (prec_continuousAt ha)).eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ b in 𝓝 a, ‖b.vec‖ < ‖a.vec‖ + 1 :=
    (vec_continuous.norm.continuousAt).eventually_lt_const (lt_add_one _)
  have hM1 : 1 ≤ M := by linarith
  have hb : ∀ᶠ b in 𝓝 a, ∀ x, |kk V b η x| ≤ 5 * M ^ 9 * (1 + ‖x‖) ^ 2 ∧
      ∀ ζ : Tan d, ‖ζ‖ = 1 → |kd V b η ζ x| ≤ 5 * M ^ 9 * (1 + ‖x‖) ^ 2 := by
    filter_upwards [h1, h2] with b h3 h4 x
    have key (ζ : Tan d) (hζ : ‖ζ‖ ≤ 1) := by
      have h5 := Tan.norm_sq ζ
      have h6 := frobSq_nonneg ζ.mat
      have h7 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
      exact rough_bounds h (ξ := b) (η := η) (ζ := ζ) hM1 (by linarith)
        (h3.le.trans (hs (by have := frobSq_nonneg (prec a); linarith) (by linarith)))
        (by linarith) (hs (frobSq_nonneg _) (by linarith)) (by linarith)
        (by nlinarith [sq_nonneg ‖ζ.vec‖]) (by nlinarith [norm_nonneg ζ.vec]) x
    exact ⟨(key 0 (by simp)).1, fun ζ hζ => (key ζ hζ.le).2⟩
  have hd (x : Vec d) (b : Tan d) (hb : b.param.2.PosDef) :
      HasFDerivAt (fun a : Tan d => kk V a η x) (fderiv ℝ (fun a : Tan d => kk V a η x) b) b ∧
        ∀ ζ, fderiv ℝ (fun a : Tan d => kk V a η x) b ζ = kd V b η ζ x := by
    obtain ⟨L, h3, h4⟩ := kk_hasFDerivAt h hb η x
    rw [h3.fderiv]; exact ⟨h3, h4⟩
  have hc (v : Tan d) :
      Continuous fun x => fderiv ℝ (fun a : Tan d => kk V a η x) a v := by
    simp only [fun x => (hd x a ha).2 v]
    exact (pg_kd h a η v).cont
  obtain ⟨L, h3, h4⟩ := expect_hasFDerivAt (ξ := fun b : Tan d => b) (e₀ := a)
    (F := fun b x => kk V b η x) (F' := fun b x => fderiv ℝ (fun a : Tan d => kk V a η x) b)
    (A := 5 * M ^ 9) (n := 2) ha (by positivity) contDiffAt_id
    (by filter_upwards [hb, posDef_eventually ha] with b h5 h6 x
        refine ⟨(hd x b h6).1, (h5 x).1, ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
          fun ζ hζ => ?_⟩
        rw [(hd x b h6).2, Real.norm_eq_abs]
        exact (h5 x).2 ζ hζ)
    (.of_forall fun b => (pg_kk h _ _).cont) hc
    (continuous_clm_apply.2 hc).aestronglyMeasurable
  refine ⟨L, h3, fun ζ => ?_⟩
  rw [h4]
  simp only [(hd _ a ha).2, fderiv_fun_id, ContinuousLinearMap.id_apply]

open scoped Matrix.Norms.L2Operator in
theorem ent_hasFDerivAt {a : Tan d} (ha : a.param.2.PosDef) (A B : Mat d) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun a : Tan d => (prec a * A * prec a * B).trace) L a ∧
      ∀ ζ, L ζ = -((prec a * ζ.mat * prec a * A * prec a * B).trace +
        (prec a * A * prec a * ζ.mat * prec a * B).trace) := by
  let T : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => A.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c a => by rw [Matrix.trace_smul, RingHom.id_apply] }
  obtain ⟨-, L, h1, h2⟩ := prec_hasFDerivAt ha
  have h4 := T.hasFDerivAt.comp a (((h1.mul_const' A).mul' h1).mul_const' B)
  refine ⟨_, h4, fun ζ => ?_⟩
  change ((prec a * A * L ζ + L ζ * A * prec a) * B).trace = _
  rw [h2]
  simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.mul_assoc]
  ring

/-- The third derivative at a general base point. -/
theorem third_formula (h : Normalized V α β) {a : Tan d} (ha : a.param.2.PosDef) (ξ η : Tan d) :
    ∃ L : Tan d →L[ℝ] ℝ,
      HasFDerivAt (fun b : Tan d => fderiv ℝ (fderiv ℝ (objT V)) b ξ η) L a ∧ ∀ ζ, L ζ =
        ∫ x, kerD V a ξ η ζ x ∂law a.param + ∫ x, kerK V a ξ η x * qs a ζ x ∂law a.param +
        -(1 / 2) * ((prec a * ζ.mat * prec a * ξ.mat * prec a * η.mat).trace +
          (prec a * ξ.mat * prec a * ζ.mat * prec a * η.mat).trace) := by
  obtain ⟨L₁, h1, h1'⟩ := expect_kk_hasFDerivAt h ha (ξ + η)
  obtain ⟨L₂, h2, h2'⟩ := expect_kk_hasFDerivAt h ha ξ
  obtain ⟨L₃, h3, h3'⟩ := expect_kk_hasFDerivAt h ha η
  obtain ⟨L₄, h4, h4'⟩ := ent_hasFDerivAt ha ξ.mat η.mat
  have h5 : (fun b : Tan d => fderiv ℝ (fderiv ℝ (objT V)) b ξ η) =ᶠ[𝓝 a] fun b =>
      ((∫ x, kk V b (ξ + η) x ∂law b.param) - (∫ x, kk V b ξ x ∂law b.param) -
        ∫ x, kk V b η x ∂law b.param) * 2⁻¹ +
        (prec b * ξ.mat * prec b * η.mat).trace * 2⁻¹ := by
    filter_upwards [posDef_eventually ha] with b hb
    rw [(second_formula h hb).2 ξ η]
    simp only [kerK_eq h]
    rw [integral_polar ((pg_kk h _ _).integrable_law _) ((pg_kk h _ _).integrable_law _)
      ((pg_kk h _ _).integrable_law _), ← prec]
    ring
  refine ⟨_, ((((h1.sub h2).sub h3).mul_const 2⁻¹).add (h4.mul_const 2⁻¹)).congr_of_eventuallyEq h5,
    fun ζ => ?_⟩
  have i1 (η : Tan d) := (pg_kd h a η ζ).integrable_law a.param
  have i2 (η : Tan d) := ((pg_kk h a η).mul (PG.qs a ζ)).integrable_law a.param
  have e1 : ∫ x, kerK V a ξ η x * qs a ζ x ∂law a.param =
      2⁻¹ * (∫ x, kk V a (ξ + η) x * qs a ζ x ∂law a.param - ∫ x, kk V a ξ x * qs a ζ x ∂law a.param
        - ∫ x, kk V a η x * qs a ζ x ∂law a.param) := by
    rw [← integral_polar (i2 _) (i2 _) (i2 _)]
    exact integral_congr_ae (.of_forall fun x => by simp only [kerK_eq h]; ring)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, h1', h2', h3', h4']
  rw [integral_add (i1 _) (i2 _), integral_add (i1 _) (i2 _), integral_add (i1 _) (i2 _), e1]
  simp only [kerD_eq h]
  rw [integral_polar (i1 _) (i1 _) (i1 _)]
  ring

/-! ### Norms in `L²(ρ_a)` -/

section Norms

variable {a : Tan d} {f g : Vec d → ℝ}

theorem l2_sq (a : Tan d) (f : Vec d → ℝ) : lawL2 a f ^ 2 = ∫ x, f x ^ 2 ∂law a.param :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem l2_nonneg (a : Tan d) (f : Vec d → ℝ) : 0 ≤ lawL2 a f := Real.sqrt_nonneg _

theorem l2_le {c : ℝ} (hc : 0 ≤ c) (h : ∫ x, f x ^ 2 ∂law a.param ≤ c ^ 2) : lawL2 a f ≤ c :=
  Real.sqrt_le_iff.2 ⟨hc, h⟩

theorem l2_mono (hf : PG f) (hg : PG g) (h : ∀ x, |f x| ≤ g x) : lawL2 a f ≤ lawL2 a g :=
  Real.sqrt_le_sqrt (integral_mono (hf.sq.integrable_law _) (hg.sq.integrable_law _) fun x => by
    have := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    rwa [sq_abs] at this)

theorem l2_mul (hf : PG f) (hg : PG g) :
    |∫ x, f x * g x ∂law a.param| ≤ lawL2 a f * lawL2 a g := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (l2_nonneg _ _) (l2_nonneg _ _))
  rw [mul_pow, l2_sq, l2_sq]
  exact cauchy_schwarz (hf.sq.integrable_law _) (hg.sq.integrable_law _)
    ((hf.mul hg).integrable_law _)

theorem l2_add (hf : PG f) (hg : PG g) :
    lawL2 a (fun x => f x + g x) ≤ lawL2 a f + lawL2 a g := by
  refine l2_le (add_nonneg (l2_nonneg _ _) (l2_nonneg _ _)) ?_
  have h1 := (le_abs_self _).trans (l2_mul (a := a) hf hg)
  have e : ∫ x, (f x + g x) ^ 2 ∂law a.param = lawL2 a f ^ 2 + 2 * ∫ x, f x * g x ∂law a.param +
      lawL2 a g ^ 2 := by
    rw [l2_sq, l2_sq, ← integral_const_mul,
      ← integral_add (hf.sq.integrable_law _) (((hf.mul hg).const_mul 2).integrable_law _),
      ← integral_add ((hf.sq.add ((hf.mul hg).const_mul 2)).integrable_law _)
        (hg.sq.integrable_law _)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e]
  linarith [add_sq (lawL2 a f) (lawL2 a g)]

theorem l2_smul {c : ℝ} (hc : 0 ≤ c) (f : Vec d → ℝ) :
    lawL2 a (fun x => c * f x) = c * lawL2 a f := by
  simp only [lawL2, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem l2_const {c : ℝ} (hc : 0 ≤ c) : lawL2 a (fun _ => c) = c := by
  simp [lawL2, Real.sqrt_sq hc]

theorem int_le_l2 (hf : PG f) : ∫ x, f x ∂law a.param ≤ lawL2 a f := by
  have := (le_abs_self _).trans (l2_mul (a := a) hf (PG.const 1))
  rw [l2_const zero_le_one, mul_one] at this
  simpa only [mul_one] using this

theorem pg_norm_act_ys (a : Tan d) (B : Mat d) : PG fun x => ‖act B (ys a x)‖ :=
  PG.norm fun i => by simpa only [zero_add] using pg_affine a 0 B i

theorem pg_norm_act_dotY (a η ζ : Tan d) : PG fun x => ‖act η.mat (dotY a ζ x)‖ := by
  simp only [dotY_eq]; exact PG.norm (pg_act_yd a η ζ)

end Norms

theorem conj_prec_posSemidef {a : Tan d} (ha : a.param.2.PosDef) (B : Mat d) :
    (B * prec a * Bᵀ).PosSemidef := by
  have hP : (prec a).PosSemidef := ha.inv.posSemidef
  refine (SpectralAux.posSemidef_iff_inner ?_).2 fun v => ?_
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, prec_symm, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · rw [act_mul, act_mul, inner_act]
    exact (SpectralAux.posSemidef_iff_inner (prec_symm a)).1 hP _

theorem frobSq_le_trace_sq {M : Mat d} (hM : M.PosSemidef) : frobSq M ≤ M.trace ^ 2 := by
  have hs : Mᵀ = M := hM.1
  have h1 : M ≤ M.trace • (1 : Mat d) := (le_smul_one_iff hs).2 fun v => by
    have := WeightedHessianAux.psd_le_trace hM v.ofLp
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [act, Matrix.inner_toEuclideanCLM, star_trivial] using this
  have h2 := trace_mul_mono h1 hM.nonneg
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at h2
  rw [frobSq_eq_trace, hs, sq]
  exact h2

/-- `E‖By‖⁴ ≤ 3 [tr(B C⁻¹ Bᵀ)]²`. -/
theorem fourth {a : Tan d} (ha : a.param.2.PosDef) (B : Mat d) :
    ∫ x, ‖act B (ys a x)‖ ^ 4 ∂law a.param ≤ 3 * (B * prec a * Bᵀ).trace ^ 2 := by
  have hs : (Bᵀ * B)ᵀ = Bᵀ * B := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  set N := (B * prec a * Bᵀ).trace with hN
  have hN' : (prec a * (Bᵀ * B)).trace = N := by
    rw [hN, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  set δ : Tan d := Tan.mk 0 ((2 : ℝ) • (Bᵀ * B)) with hδ
  have hδm : δ.mat = (2 : ℝ) • (Bᵀ * B) := Tan.mat_mk (by rw [Matrix.transpose_smul, hs])
  have hδv : δ.vec = 0 := rfl
  have e (x : Vec d) : ‖act B (ys a x)‖ ^ 2 = N + qs a δ x := by
    have h1 : inner ℝ (ys a x) (act (Bᵀ * B) (ys a x)) = ‖act B (ys a x)‖ ^ 2 := by
      rw [act_mul, inner_act, Matrix.transpose_transpose, real_inner_self_eq_norm_sq]
    rw [qs, hδm, hδv, Matrix.mul_smul, Matrix.trace_smul, hN', smul_act, inner_smul_right, h1,
      inner_zero_left, smul_eq_mul]
    ring
  have hq := PG.qs a δ
  have e3 (x : Vec d) : ‖act B (ys a x)‖ ^ 4 = N ^ 2 + 2 * N * qs a δ x + qs a δ x ^ 2 := by
    rw [show ‖act B (ys a x)‖ ^ 4 = (‖act B (ys a x)‖ ^ 2) ^ 2 by ring, e]; ring
  simp only [e3]
  rw [integral_add (((PG.const _).add (hq.const_mul _)).integrable_law _) (hq.sq.integrable_law _),
    integral_add (integrable_const _) ((hq.const_mul _).integrable_law _), integral_const_mul,
    integral_qs ha, integral_qs_sq ha, hδm, hδv]
  have h2 := frobSq_le_trace_sq (conj_prec_posSemidef ha B)
  have h3 : (prec a * (2 : ℝ) • (Bᵀ * B) * prec a * (2 : ℝ) • (Bᵀ * B)).trace =
      4 * frobSq (B * prec a * Bᵀ) := by
    have h4 : (B * prec a * Bᵀ)ᵀ = B * prec a * Bᵀ := (conj_prec_posSemidef ha B).1
    rw [frobSq_eq_trace, h4]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h5 : (prec a * (Bᵀ * B) * prec a * (Bᵀ * B)).trace =
        (B * prec a * Bᵀ * (B * prec a * Bᵀ)).trace := by
      rw [← Matrix.mul_assoc _ Bᵀ B, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h5]; ring
  rw [h3]
  simp only [integral_const, probReal_univ, one_smul, inner_zero_left, mul_zero, add_zero, zero_add]
  linarith

section Band

variable {a : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2)

include h₁

theorem trace_conj_le (B : Mat d) : (B * prec a * Bᵀ).trace ≤ 2 * frobSq B := by
  have := trace_prec_gram_le h₁ B
  rwa [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm] at this

theorem uy_l2 (B : Mat d) : lawL2 a (fun x => ‖act B (ys a x)‖) ≤ √2 * √(frobSq B) := by
  refine l2_le (by positivity) ?_
  have := integral_affine_sq (prec_facts h₁).1 0 B
  simp only [zero_add, norm_zero] at this
  rw [this, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (frobSq_nonneg B)]
  linarith [trace_prec_gram_le h₁ B]

theorem fourth_le (B : Mat d) :
    3 * (B * prec a * Bᵀ).trace ^ 2 ≤ 12 * frobSq B ^ 2 := by
  have h0 := (conj_prec_posSemidef (prec_facts h₁).1 B).trace_nonneg
  have := pow_le_pow_left₀ h0 (trace_conj_le h₁ B) 2
  linarith [mul_pow 2 (frobSq B) 2]

theorem uywy_l2 (A B : Mat d) : lawL2 a (fun x => ‖act A (ys a x)‖ * ‖act B (ys a x)‖) ≤
    2 * √3 * √(frobSq A) * √(frobSq B) := by
  have hA := pg_norm_act_ys a A
  have hB := pg_norm_act_ys a B
  have h1 (M : Mat d) : lawL2 a (fun x => ‖act M (ys a x)‖ ^ 2) ≤ 2 * √3 * frobSq M := by
    refine l2_le (by have := frobSq_nonneg M; positivity) ?_
    have h2 := (fourth (prec_facts h₁).1 M).trans (fourth_le h₁ M)
    have e (x : Vec d) : (‖act M (ys a x)‖ ^ 2) ^ 2 = ‖act M (ys a x)‖ ^ 4 := by ring
    simp only [e, mul_pow, Real.sq_sqrt (zero_le_three)]
    linarith
  refine l2_le (by positivity) ?_
  have h2 := (le_abs_self _).trans (l2_mul (a := a) hA.sq hB.sq)
  have h3 := h2.trans (mul_le_mul (h1 A) (h1 B) (l2_nonneg _ _)
    (by have := frobSq_nonneg A; positivity))
  simp only [mul_pow]
  refine h3.trans (le_of_eq ?_)
  rw [Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
  ring

theorem udy_l2 (η ζ : Tan d) :
    lawL2 a (fun x => ‖act η.mat (dotY a ζ x)‖) ≤ 5 * √(frobSq η.mat) * ‖ζ‖ := by
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have ha2 := Real.sq_sqrt (frobSq_nonneg η.mat)
  have hc2 := Real.sq_sqrt (frobSq_nonneg ζ.mat)
  have hz := Tan.norm_sq ζ
  refine l2_le (by positivity) ?_
  simp only [dotY_eq, act_yd]
  rw [integral_affine_sq hξ]
  have h3 := trace_prec_gram_le h₁ (-(η.mat * (prec a * ζ.mat)))
  have h4 : frobSq (-(η.mat * (prec a * ζ.mat))) ≤
      (√(frobSq η.mat) * (2 * √(frobSq ζ.mat))) ^ 2 := by
    rw [show frobSq (-(η.mat * (prec a * ζ.mat))) = frobSq (η.mat * (prec a * ζ.mat)) by
      simp [frobSq]]
    exact frobSq_mul_le_sq (norm_act_frob (Real.sqrt_nonneg _) ha2.ge) (frobSq_mul_le_sq hP hc2.ge)
  have h5 : ‖-act η.mat (act (prec a) ζ.vec)‖ ^ 2 ≤ (√(frobSq η.mat) * (2 * ‖ζ.vec‖)) ^ 2 := by
    rw [norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_act_frob (Real.sqrt_nonneg _) ha2.ge _).trans
      (mul_le_mul_of_nonneg_left (hP _) (Real.sqrt_nonneg _))) 2
  have h6 : (5 * √(frobSq η.mat) * ‖ζ‖) ^ 2 =
      25 * √(frobSq η.mat) ^ 2 * (‖ζ.vec‖ ^ 2 + √(frobSq ζ.mat) ^ 2 / 2) := by
    rw [hc2, ← hz]; ring
  rw [h6]
  have h7 : 0 ≤ √(frobSq η.mat) ^ 2 * ‖ζ.vec‖ ^ 2 := by positivity
  have h8 : 0 ≤ √(frobSq η.mat) ^ 2 * √(frobSq ζ.mat) ^ 2 := by positivity
  linarith [mul_pow (√(frobSq η.mat)) (2 * √(frobSq ζ.mat)) 2, mul_pow 2 (√(frobSq ζ.mat)) 2,
    mul_pow (√(frobSq η.mat)) (2 * ‖ζ.vec‖) 2, mul_pow 2 ‖ζ.vec‖ 2]

omit h₁ in
theorem frob_le_norm (η : Tan d) : √(frobSq η.mat) ≤ √2 * ‖η‖ := by
  rw [← Real.sqrt_sq (norm_nonneg η), ← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt (frobSq_mat_le η)

theorem kerK_l2 (h : Normalized V α β) (ξ η : Tan d) :
    lawL2 a (kerK V a ξ η) ≤ β * (‖ξ.vec‖ * ‖η.vec‖ +
      (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) / √2 +
      (√3 + 1) / 2 * √(frobSq ξ.mat) * √(frobSq η.mat)) := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have k1 := uy_l2 h₁ ξ.mat
  have k2 := uy_l2 h₁ η.mat
  have k3 := uywy_l2 h₁ ξ.mat η.mat
  have hU := (Real.sq_sqrt (frobSq_nonneg ξ.mat)).ge
  have hW := (Real.sq_sqrt (frobSq_nonneg η.mat)).ge
  have p1 := pg_norm_act_ys a ξ.mat
  have p2 := pg_norm_act_ys a η.mat
  set U := √(frobSq ξ.mat)
  set W := √(frobSq η.mat)
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set c0 := ‖ξ.vec‖ * ‖η.vec‖ + U * W / 2 with hc0
  have q0 : PG fun _ : Vec d => c0 := PG.const _
  have q1 := p2.const_mul (‖ξ.vec‖ / 2)
  have q2 := p1.const_mul (‖η.vec‖ / 2)
  have q3 := (p1.mul p2).const_mul 4⁻¹
  have hp (x : Vec d) : |kerK V a ξ η x| ≤ β * (c0 + ‖ξ.vec‖ / 2 * ‖act η.mat (ys a x)‖ +
      ‖η.vec‖ / 2 * ‖act ξ.mat (ys a x)‖ +
      4⁻¹ * (‖act ξ.mat (ys a x)‖ * ‖act η.mat (ys a x)‖)) := by
    obtain ⟨hG1, hG2⟩ := hess_facts h x
    have t := abs_trace_le (frobSq_mul_le_sq hP hU) (frobSq_mul_le_sq hG2 hW) (by positivity)
      (by positivity)
    rw [← Matrix.mul_assoc] at t
    have t1 := abs_le.1 (hG1 ξ.vec η.vec)
    have t2 := abs_le.1 (hG1 ξ.vec (act η.mat (ys a x)))
    have t3 := abs_le.1 (hG1 η.vec (act ξ.mat (ys a x)))
    have t4 := abs_le.1 (hG1 (act ξ.mat (ys a x)) (act η.mat (ys a x)))
    have t5 := abs_le.1 t
    have e : kerK V a ξ η x = inner ℝ ξ.vec (act (hess V x) η.vec) +
        inner ℝ ξ.vec (act (hess V x) (act η.mat (ys a x))) / 2 +
        inner ℝ η.vec (act (hess V x) (act ξ.mat (ys a x))) / 2 +
        (inner ℝ (act ξ.mat (ys a x)) (act (hess V x) (act η.mat (ys a x))) -
          (prec a * ξ.mat * hess V x * η.mat).trace) / 4 := rfl
    rw [e, hc0, abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]
  refine (l2_mono (pg_kerK h a ξ η) ((((q0.add q1).add q2).add q3).const_mul β) hp).trans ?_
  rw [l2_smul hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  refine (l2_add ((q0.add q1).add q2) q3).trans ?_
  refine (add_le_add_left ((l2_add (q0.add q1) q2).trans
    (add_le_add_left (l2_add q0 q1) _)) _).trans ?_
  rw [l2_const (by positivity), l2_smul (by positivity), l2_smul (by positivity),
    l2_smul (by norm_num)]
  have k1' := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ ‖η.vec‖ / 2)
  have k2' := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ ‖ξ.vec‖ / 2)
  have e : (‖ξ.vec‖ * W + ‖η.vec‖ * U) / √2 = (‖ξ.vec‖ * W + ‖η.vec‖ * U) * (√2 / 2) := by
    rw [Real.sqrt_div_self', mul_one_div]
  rw [e, hc0]
  linarith

theorem kerD_l1 (h : Normalized V α β) (ξ η ζ : Tan d) :
    ∫ x, |kerD V a ξ η ζ x| ∂law a.param ≤ β * ‖ζ‖ *
      (5 / 2 * (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) +
        7 / √2 * √(frobSq ξ.mat) * √(frobSq η.mat)) := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  obtain ⟨hξ, hP, -⟩ := prec_facts h₁
  have k1 := uy_l2 h₁ ξ.mat
  have k2 := uy_l2 h₁ η.mat
  have k3 := udy_l2 h₁ ξ ζ
  have k4 := udy_l2 h₁ η ζ
  have hU := (Real.sq_sqrt (frobSq_nonneg ξ.mat)).ge
  have hW := (Real.sq_sqrt (frobSq_nonneg η.mat)).ge
  have hY := (Real.sq_sqrt (frobSq_nonneg ζ.mat)).ge
  have hYz := frob_le_norm ζ
  have p1 := pg_norm_act_ys a ξ.mat
  have p2 := pg_norm_act_ys a η.mat
  have p3 := pg_norm_act_dotY a ξ ζ
  have p4 := pg_norm_act_dotY a η ζ
  set U := √(frobSq ξ.mat)
  set W := √(frobSq η.mat)
  set Y := √(frobSq ζ.mat)
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hz0 := norm_nonneg ζ
  set c0 := √2 * ‖ζ‖ * U * W with hc0
  have q0 : PG fun _ : Vec d => c0 := PG.const _
  have q1 := p4.const_mul (‖ξ.vec‖ / 2)
  have q2 := p3.const_mul (‖η.vec‖ / 2)
  have q3 := (p3.mul p2).const_mul 4⁻¹
  have q4 := (p1.mul p4).const_mul 4⁻¹
  have hp (x : Vec d) : |kerD V a ξ η ζ x| ≤ β * (c0 + ‖ξ.vec‖ / 2 * ‖act η.mat (dotY a ζ x)‖ +
      ‖η.vec‖ / 2 * ‖act ξ.mat (dotY a ζ x)‖ +
      4⁻¹ * (‖act ξ.mat (dotY a ζ x)‖ * ‖act η.mat (ys a x)‖) +
      4⁻¹ * (‖act ξ.mat (ys a x)‖ * ‖act η.mat (dotY a ζ x)‖)) := by
    obtain ⟨hG1, hG2⟩ := hess_facts h x
    have t0 := frobSq_mul_le_sq' hP (prec_symm a) (frobSq_mul_le_sq hP hY)
    have t' := frobSq_mul_le_sq (norm_act_frob hU0 hU) (frobSq_mul_le_sq hG2 hW)
    have t := abs_trace_le t0 t' (by positivity) (by positivity)
    have t6 : 2 * (2 * Y) * (U * (β * W)) ≤ 4 * β * c0 := by
      have := mul_le_mul_of_nonneg_right hYz (by positivity : 0 ≤ 4 * (U * (β * W)))
      rw [hc0]; linarith
    have t1 := abs_le.1 (hG1 ξ.vec (act η.mat (dotY a ζ x)))
    have t2 := abs_le.1 (hG1 η.vec (act ξ.mat (dotY a ζ x)))
    have t3 := abs_le.1 (hG1 (act ξ.mat (dotY a ζ x)) (act η.mat (ys a x)))
    have t4 := abs_le.1 (hG1 (act ξ.mat (ys a x)) (act η.mat (dotY a ζ x)))
    have t5 := abs_le.1 (t.trans t6)
    have e : kerD V a ξ η ζ x =
        inner ℝ ξ.vec (act (hess V x) (act η.mat (dotY a ζ x))) / 2 +
        inner ℝ η.vec (act (hess V x) (act ξ.mat (dotY a ζ x))) / 2 +
        (inner ℝ (act ξ.mat (dotY a ζ x)) (act (hess V x) (act η.mat (ys a x))) +
          inner ℝ (act ξ.mat (ys a x)) (act (hess V x) (act η.mat (dotY a ζ x))) +
          (prec a * ζ.mat * prec a * (ξ.mat * (hess V x * η.mat))).trace) / 4 := by
      simp only [kerD, prec, Matrix.mul_assoc]
    rw [e, abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]
  have hg := ((((q0.add q1).add q2).add q3).add q4).const_mul β
  refine (integral_mono ((pg_kerD h a ξ η ζ).integrable_law _).abs (hg.integrable_law _) hp).trans ?_
  rw [integral_const_mul, integral_add ((((q0.add q1).add q2).add q3).integrable_law _)
    (q4.integrable_law _), integral_add (((q0.add q1).add q2).integrable_law _)
    (q3.integrable_law _), integral_add ((q0.add q1).integrable_law _) (q2.integrable_law _),
    integral_add (q0.integrable_law _) (q1.integrable_law _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  have j1 := mul_le_mul_of_nonneg_left ((int_le_l2 p4).trans k4) (by positivity : 0 ≤ ‖ξ.vec‖ / 2)
  have j2 := mul_le_mul_of_nonneg_left ((int_le_l2 p3).trans k3) (by positivity : 0 ≤ ‖η.vec‖ / 2)
  have j3 := ((le_abs_self _).trans (l2_mul (a := a) p3 p2)).trans
    (mul_le_mul k3 k2 (l2_nonneg _ _) (by positivity))
  have j4 := ((le_abs_self _).trans (l2_mul (a := a) p1 p4)).trans
    (mul_le_mul k1 k4 (l2_nonneg _ _) (by positivity))
  rw [mul_assoc β]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have e : 7 / √2 = 7 * (√2 / 2) := by rw [Real.sqrt_div_self', mul_one_div]
  rw [e, hc0]
  linarith

theorem ent_le (ξ η ζ : Tan d) :
    |(prec a * ζ.mat * prec a * ξ.mat * prec a * η.mat).trace| ≤ 16 * √2 * ‖ξ‖ * ‖η‖ * ‖ζ‖ := by
  obtain ⟨-, hP, -⟩ := prec_facts h₁
  have hs (η : Tan d) := (Real.sq_sqrt (frobSq_nonneg η.mat)).ge
  have t0 := frobSq_mul_le_sq' hP (prec_symm a) (frobSq_mul_le_sq hP (hs ζ))
  have t' := frobSq_mul_le_sq (norm_act_frob (Real.sqrt_nonneg _) (hs ξ))
    (frobSq_mul_le_sq hP (hs η))
  have t := abs_trace_le t0 t' (by positivity) (by positivity)
  have e : prec a * ζ.mat * prec a * ξ.mat * prec a * η.mat =
      prec a * ζ.mat * prec a * (ξ.mat * (prec a * η.mat)) := by simp only [Matrix.mul_assoc]
  rw [e]
  refine t.trans ?_
  have h2 : √(frobSq ζ.mat) * √(frobSq ξ.mat) * √(frobSq η.mat) ≤
      √2 * ‖ζ‖ * (√2 * ‖ξ‖) * (√2 * ‖η‖) :=
    mul_le_mul (mul_le_mul (frob_le_norm ζ) (frob_le_norm ξ) (Real.sqrt_nonneg _) (by positivity))
      (frob_le_norm η) (Real.sqrt_nonneg _) (by positivity)
  have h3 : √2 * ‖ζ‖ * (√2 * ‖ξ‖) * (√2 * ‖η‖) = 2 * √2 * (‖ξ‖ * ‖η‖ * ‖ζ‖) := by
    linear_combination √2 * (‖ξ‖ * ‖η‖ * ‖ζ‖) * Real.sq_sqrt (zero_le_two (α := ℝ))
  linarith

end Band

/-! ### The two-dimensional quadratic forms -/

theorem bil_le {a b c K p₁ p₂ q₁ q₂ P Q : ℝ} (hK : 0 ≤ K) (h : a ^ 2 + 2 * b ^ 2 + c ^ 2 ≤ K ^ 2)
    (hP : p₁ ^ 2 + p₂ ^ 2 = P ^ 2) (hQ : q₁ ^ 2 + q₂ ^ 2 = Q ^ 2) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) :
    a * (p₁ * q₁) + b * (p₁ * q₂ + p₂ * q₁) + c * (p₂ * q₂) ≤ K * P * Q := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have h1 : (a * (p₁ * q₁) + b * (p₁ * q₂ + p₂ * q₁) + c * (p₂ * q₂)) ^ 2 ≤
      (a ^ 2 + 2 * b ^ 2 + c ^ 2) * ((p₁ ^ 2 + p₂ ^ 2) * (q₁ ^ 2 + q₂ ^ 2)) := by
    nlinarith [sq_nonneg (a * (p₁ * q₂) - b * (p₁ * q₁)), sq_nonneg (a * (p₂ * q₁) - b * (p₁ * q₁)),
      sq_nonneg (a * (p₂ * q₂) - c * (p₁ * q₁)), sq_nonneg (b * (p₂ * q₁) - b * (p₁ * q₂)),
      sq_nonneg (b * (p₂ * q₂) - c * (p₁ * q₂)), sq_nonneg (b * (p₂ * q₂) - c * (p₂ * q₁))]
  rw [hP, hQ] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by ring)))

theorem norm_split (ξ : Tan d) : ‖ξ.vec‖ ^ 2 + (√(frobSq ξ.mat) / √2) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [div_pow, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt zero_le_two, Tan.norm_sq]

theorem kerK_const (ξ η : Tan d) : ‖ξ.vec‖ * ‖η.vec‖ +
      (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) / √2 +
      (√3 + 1) / 2 * √(frobSq ξ.mat) * √(frobSq η.mat) ≤ 4 * ‖ξ‖ * ‖η‖ := by
  have h3 := Real.sq_sqrt (zero_le_three (α := ℝ))
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  have h3' : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have := bil_le (a := 1) (b := 1) (c := 1 + √3) (K := 4) (by norm_num) (by nlinarith)
    (norm_split ξ) (norm_split η) (norm_nonneg _) (norm_nonneg _)
  refine le_trans (le_of_eq ?_) this
  have h4 : √2 ≠ 0 := by positivity
  field_simp
  linear_combination √(frobSq η.mat) * √(frobSq ξ.mat) * (√3 + 1) * h2

theorem kerD_const (ξ η : Tan d) :
    5 / 2 * (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) +
        7 / √2 * √(frobSq ξ.mat) * √(frobSq η.mat) ≤ 12 * ‖ξ‖ * ‖η‖ := by
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  have := bil_le (a := 0) (b := 5 / 2 * √2) (c := 7 * √2) (K := 12) (by norm_num) (by nlinarith)
    (norm_split ξ) (norm_split η) (norm_nonneg _) (norm_nonneg _)
  refine le_trans (le_of_eq ?_) this
  have h4 : √2 ≠ 0 := by positivity
  field_simp
  ring

theorem score_l2 {a : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2) (ζ : Tan d) :
    lawL2 a (qs a ζ) ≤ 2 * ‖ζ‖ := by
  refine l2_le (by positivity) ((qs_sq_le h₁ ζ).trans ?_)
  rw [mul_pow, Tan.norm_sq]
  linarith [sq_nonneg ‖ζ.vec‖]

end LocalIdentitiesAux

open LocalIdentitiesAux

/-- (D.9): `D²ℰ(a)[ξ,η] = E_{ρ_a}[𝒦_{ξ,η}(X)] + ½ tr(C⁻¹UC⁻¹W)`, at every `a = (m, C)` with
`C ≻ 0`. -/
theorem objective_second_derivative (hV : UniformCurvature V) {a : Tan d} (ha : a.param.2.PosDef) :
    DifferentiableAt ℝ (fderiv ℝ (objT V)) a ∧ ∀ ξ η : Tan d,
      fderiv ℝ (fderiv ℝ (objT V)) a ξ η = ∫ x, kerK V a ξ η x ∂law a.param +
        1 / 2 * (a.param.2⁻¹ * ξ.mat * a.param.2⁻¹ * η.mat).trace := by
  obtain ⟨α, β, h⟩ := normalized hV
  exact second_formula h ha

/-- Under `ρ_a`, `y = C⁻¹(X - m)` is a centered Gaussian vector with covariance `C⁻¹`. -/
theorem whitened_law {a : Tan d} (ha : a.param.2.PosDef) :
    (law a.param).map (fun x => act a.param.2⁻¹ (x - a.vec)) = law (0, a.param.2⁻¹) := by
  obtain ⟨R, hR, hRs, hRR, hdet, hRP⟩ := sqrt_facts ha
  have h1 : law a.param = (stdG d).map fun z => a.vec + act R z := by rw [hR]; rfl
  have h2 := law_factor 0 (a.param.2⁻¹ * R)
  have h3 : a.param.2⁻¹ * R * (a.param.2⁻¹ * R)ᵀ = a.param.2⁻¹ := by
    have h4 : (a.param.2⁻¹)ᵀ = a.param.2⁻¹ := prec_symm a
    rw [Matrix.transpose_mul, hRs, h4, Matrix.mul_assoc, ← Matrix.mul_assoc R R, hRR,
      Matrix.mul_nonsing_inv _ ha.det_pos.ne'.isUnit, Matrix.mul_one]
  rw [h3] at h2
  rw [h1, h2, Measure.map_map]
  · congr 1; funext z
    simp only [Function.comp_apply, add_sub_cancel_left, act_mul, zero_add]
  · exact (act_continuous _).measurable.comp (measurable_id.sub_const _)
  · exact (continuous_const.add (act_continuous R)).measurable

/-- `E‖Uy‖⁴ ≤ 3 [tr(UC⁻¹U)]² ≤ 12 ‖U‖_F⁴` when `½I ≼ C`. -/
theorem whitened_fourth_moment {a : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2)
    {U : Mat d} (hU : U.IsSymm) :
    ∫ x, ‖act U (ys a x)‖ ^ 4 ∂law a.param ≤ 3 * (U * a.param.2⁻¹ * U).trace ^ 2 ∧
      3 * (U * a.param.2⁻¹ * U).trace ^ 2 ≤ 12 * √(frobSq U) ^ 4 := by
  have h2 := fourth (prec_facts h₁).1 U
  have h3 := fourth_le h₁ U
  rw [hU.eq] at h2 h3
  refine ⟨h2, h3.trans (le_of_eq ?_)⟩
  rw [show √(frobSq U) ^ 4 = (√(frobSq U) ^ 2) ^ 2 by ring, Real.sq_sqrt (frobSq_nonneg U)]

/-- `‖((1, 1), (1, 1 + √3))‖_op < 4`. -/
theorem kernel_matrix_norm : matOpNorm !![1, 1; 1, 1 + √3] < 4 := by
  have h3 := Real.sq_sqrt (zero_le_three (α := ℝ))
  have h3' : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 7 / 2)
    fun v => norm_act_frob (by norm_num) ?_ v) (by norm_num)
  simp only [frobSq, Fin.sum_univ_two, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, Matrix.empty_val', Matrix.cons_val_fin_one]
  nlinarith

/-- The Gaussian density score: `q_ζ(x) = wᵀy + ½(yᵀYy - tr(C⁻¹Y))` is the derivative in the
direction `ζ = (w, Y)` of the logarithm of the density of `N(m, C)` at `x`. -/
theorem density_score {a : Tan d} (ha : a.param.2.PosDef) (x : Vec d) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun a : Tan d => Real.log
      ((√((2 * Real.pi) ^ d * a.param.2.det))⁻¹ *
        Real.exp (-inner ℝ (x - a.vec) (act a.param.2⁻¹ (x - a.vec)) / 2))) L a ∧
      ∀ ζ, L ζ = inner ℝ ζ.vec (ys a x) +
        1 / 2 * (inner ℝ (ys a x) (act ζ.mat (ys a x)) - (a.param.2⁻¹ * ζ.mat).trace) := by
  obtain ⟨L₁, h1, h1'⟩ := logDet_hasFDerivAt ha
  obtain ⟨L₂, h2, h2'⟩ := ys_hasFDerivAt ha x
  have h3 : HasFDerivAt (fun a : Tan d => x - a.vec) (-vecL d) a :=
    (vecL d).hasFDerivAt.const_sub x
  have e : (fun a : Tan d => Real.log ((√((2 * Real.pi) ^ d * a.param.2.det))⁻¹ *
      Real.exp (-inner ℝ (x - a.vec) (act a.param.2⁻¹ (x - a.vec)) / 2))) =ᶠ[𝓝 a] fun a =>
      -(Real.log ((2 * Real.pi) ^ d) * 2⁻¹) - Real.log a.param.2.det * 2⁻¹ -
        inner ℝ (x - a.vec) (ys a x) * 2⁻¹ := by
    filter_upwards [posDef_eventually ha] with b hb
    have h4 := hb.det_pos
    have h5 : 0 < (2 * Real.pi) ^ d := by positivity
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_mul h5.ne' h4.ne', ys, prec]
    ring
  refine ⟨_, ((h1.mul_const 2⁻¹).const_sub _ |>.sub ((h3.inner ℝ h2).mul_const 2⁻¹)
    ).congr_of_eventuallyEq e, fun ζ => ?_⟩
  change -(2⁻¹ * L₁ ζ) - 2⁻¹ * (inner ℝ (x - a.vec) (L₂ ζ) + inner ℝ (-ζ.vec) (ys a x)) = _
  have h6 : inner ℝ (x - a.vec) (L₂ ζ) =
      -(inner ℝ ζ.vec (ys a x) + inner ℝ (ys a x) (act ζ.mat (ys a x))) := by
    rw [h2', yd, inner_neg_right, inner_act, prec_symm, ← ys, inner_add_right,
      real_inner_comm ζ.vec]
  rw [h6, h1', inner_neg_left, ← prec]
  ring

/-- `‖q_ζ‖_{L²(ρ_a)} ≤ 2‖ζ‖_⋆`. -/
theorem density_score_norm {a : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2) (ζ : Tan d) :
    lawL2 a (fun x => inner ℝ ζ.vec (ys a x) +
      1 / 2 * (inner ℝ (ys a x) (act ζ.mat (ys a x)) - (a.param.2⁻¹ * ζ.mat).trace)) ≤ 2 * ‖ζ‖ := by
  refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (score_l2 h₁ ζ)
  rw [qs, ← prec]; ring

/-- At fixed `x`, `Dy[ζ] = -C⁻¹w - C⁻¹Yy`. -/
theorem whitened_derivative {a : Tan d} (ha : a.param.2.PosDef) (x : Vec d) :
    ∃ L : Tan d →L[ℝ] Vec d, HasFDerivAt (fun a : Tan d => act a.param.2⁻¹ (x - a.vec)) L a ∧
      ∀ ζ, L ζ = -act a.param.2⁻¹ ζ.vec - act a.param.2⁻¹ (act ζ.mat (ys a x)) := by
  obtain ⟨L, h1, h2⟩ := ys_hasFDerivAt ha x
  exact ⟨L, h1, fun ζ => (h2 ζ).trans (dotY_eq a ζ x).symm⟩

/-- `‖U Dy[ζ]‖_{L²(ρ_a)} ≤ 5 ‖U‖_F ‖ζ‖_⋆`. -/
theorem whitened_derivative_norm {a : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2)
    {U : Mat d} (hU : U.IsSymm) (ζ : Tan d) :
    lawL2 a (fun x => ‖act U (dotY a ζ x)‖) ≤ 5 * √(frobSq U) * ‖ζ‖ := by
  have h2 : (Tan.mk 0 U).mat = U := Tan.mat_mk hU
  have := udy_l2 h₁ (Tan.mk 0 U) ζ
  rwa [h2] at this

/-- The derivative of the kernel at fixed `x`, with `∇²V(x)` unchanged, is `D𝒦_{ξ,η}[ζ]`. -/
theorem kernel_derivative (hV : UniformCurvature V) {a : Tan d} (ha : a.param.2.PosDef)
    (ξ η : Tan d) (x : Vec d) : ∃ L : Tan d →L[ℝ] ℝ,
      HasFDerivAt (fun a : Tan d => kerK V a ξ η x) L a ∧ ∀ ζ, L ζ = kerD V a ξ η ζ x := by
  obtain ⟨α, β, h⟩ := normalized hV
  obtain ⟨L₁, h1, h1'⟩ := kk_hasFDerivAt h ha (ξ + η) x
  obtain ⟨L₂, h2, h2'⟩ := kk_hasFDerivAt h ha ξ x
  obtain ⟨L₃, h3, h3'⟩ := kk_hasFDerivAt h ha η x
  refine ⟨_, (((h1.sub h2).sub h3).const_mul 2⁻¹).congr_of_eventuallyEq
    (.of_forall fun b => kerK_eq h b ξ η x), fun ζ => ?_⟩
  simp only [smul_apply, sub_apply, smul_eq_mul, h1', h2', h3', kerD_eq h]

/-- The derivative of the entropy term `½ tr(C⁻¹UC⁻¹W)` is at most `16√2 ‖ξ‖_⋆‖η‖_⋆‖ζ‖_⋆`. -/
theorem entropy_derivative {a : Tan d} (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2)
    (ξ η : Tan d) : ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun a : Tan d =>
      1 / 2 * (a.param.2⁻¹ * ξ.mat * a.param.2⁻¹ * η.mat).trace) L a ∧
      ∀ ζ, |L ζ| ≤ 16 * √2 * ‖ξ‖ * ‖η‖ * ‖ζ‖ := by
  obtain ⟨L, h1, h2⟩ := ent_hasFDerivAt (prec_facts h₁).1 ξ.mat η.mat
  refine ⟨_, h1.const_mul (1 / 2), fun ζ => ?_⟩
  change |1 / 2 * L ζ| ≤ _
  have t1 := abs_le.1 (ent_le h₁ ξ η ζ)
  have t2 := abs_le.1 (ent_le h₁ ζ η ξ)
  rw [h2, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

section Constants

variable [NeZero d] (hV : UniformCurvature V) {a : Tan d}
  (h₁ : (1 / 2 : ℝ) • (1 : Mat d) ≤ a.param.2)

include hV h₁

/-- `‖𝒦_{ξ,η}‖_{L²(ρ_a)} ≤ β⋆[‖u‖‖v‖ + (‖u‖‖W‖_F + ‖v‖‖U‖_F)/√2 + ((√3+1)/2)‖U‖_F‖W‖_F]
≤ 4β⋆‖ξ‖_⋆‖η‖_⋆`. -/
theorem kernel_norm (ξ η : Tan d) :
    lawL2 a (kerK V a ξ η) ≤ betaRel V 1 * (‖ξ.vec‖ * ‖η.vec‖ +
        (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) / √2 +
        (√3 + 1) / 2 * √(frobSq ξ.mat) * √(frobSq η.mat)) ∧
      betaRel V 1 * (‖ξ.vec‖ * ‖η.vec‖ +
        (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) / √2 +
        (√3 + 1) / 2 * √(frobSq ξ.mat) * √(frobSq η.mat)) ≤ 4 * betaRel V 1 * ‖ξ‖ * ‖η‖ := by
  have h := star hV
  refine ⟨kerK_l2 h₁ h ξ η, ?_⟩
  linarith [mul_le_mul_of_nonneg_left (kerK_const ξ η) (h.pos.le.trans h.le)]

/-- `E_{ρ_a}|D𝒦_{ξ,η}[ζ]| ≤ β⋆‖ζ‖_⋆[(5/2)(‖u‖‖W‖_F + ‖v‖‖U‖_F) + (7/√2)‖U‖_F‖W‖_F]
≤ 12β⋆‖ξ‖_⋆‖η‖_⋆‖ζ‖_⋆`. -/
theorem kernel_derivative_norm (ξ η ζ : Tan d) :
    ∫ x, |kerD V a ξ η ζ x| ∂law a.param ≤ betaRel V 1 * ‖ζ‖ *
        (5 / 2 * (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) +
          7 / √2 * √(frobSq ξ.mat) * √(frobSq η.mat)) ∧
      betaRel V 1 * ‖ζ‖ *
        (5 / 2 * (‖ξ.vec‖ * √(frobSq η.mat) + ‖η.vec‖ * √(frobSq ξ.mat)) +
          7 / √2 * √(frobSq ξ.mat) * √(frobSq η.mat)) ≤
        12 * betaRel V 1 * ‖ξ‖ * ‖η‖ * ‖ζ‖ := by
  have h := star hV
  refine ⟨kerD_l1 h₁ h ξ η ζ, ?_⟩
  linarith [mul_le_mul_of_nonneg_left (kerD_const ξ η)
    (mul_nonneg (h.pos.le.trans h.le) (norm_nonneg ζ))]

/-- `|E_{ρ_a}[𝒦_{ξ,η} q_ζ]| ≤ 8β⋆‖ξ‖_⋆‖η‖_⋆‖ζ‖_⋆`. -/
theorem kernel_score_bound (ξ η ζ : Tan d) :
    |∫ x, kerK V a ξ η x * qs a ζ x ∂law a.param| ≤ 8 * betaRel V 1 * ‖ξ‖ * ‖η‖ * ‖ζ‖ := by
  have h := star hV
  have hβ := h.pos.le.trans h.le
  obtain ⟨h2, h3⟩ := kernel_norm hV h₁ ξ η
  refine (l2_mul (pg_kerK h a ξ η) (PG.qs a ζ)).trans ((mul_le_mul (h2.trans h3) (score_l2 h₁ ζ)
    (l2_nonneg _ _) (by positivity)).trans (le_of_eq (by ring)))

/-- The third derivative: `D³ℰ(a)[ξ,η,ζ] = E[D𝒦_{ξ,η}[ζ]] + E[𝒦_{ξ,η} q_ζ] + D(½ tr(C⁻¹UC⁻¹W))[ζ]`
and `|D³ℰ(a)[ξ,η,ζ]| ≤ 64β⋆‖ξ‖_⋆‖η‖_⋆‖ζ‖_⋆`. -/
theorem objective_third_derivative (ho : IsOptimal V (0, 1)) (ξ η : Tan d) :
    ∃ L : Tan d →L[ℝ] ℝ,
      HasFDerivAt (fun b : Tan d => fderiv ℝ (fderiv ℝ (objT V)) b ξ η) L a ∧
      (∀ ζ, L ζ = ∫ x, kerD V a ξ η ζ x ∂law a.param +
        ∫ x, kerK V a ξ η x * qs a ζ x ∂law a.param +
        fderiv ℝ (fun a : Tan d => 1 / 2 * (a.param.2⁻¹ * ξ.mat * a.param.2⁻¹ * η.mat).trace) a ζ) ∧
      ∀ ζ, |L ζ| ≤ 64 * betaRel V 1 * ‖ξ‖ * ‖η‖ * ‖ζ‖ := by
  have h := star hV
  have hβ : 1 ≤ betaRel V 1 := HessianVariationAux.one_le_beta h ho
  have ha := (prec_facts h₁).1
  obtain ⟨L, h1, h2⟩ := third_formula h ha ξ η
  obtain ⟨E, h3, h4⟩ := ent_hasFDerivAt ha ξ.mat η.mat
  obtain ⟨E', h5, h6⟩ := entropy_derivative h₁ ξ η
  have h7 := h3.const_mul (1 / 2)
  have h8 (ζ : Tan d) : L ζ = ∫ x, kerD V a ξ η ζ x ∂law a.param +
      ∫ x, kerK V a ξ η x * qs a ζ x ∂law a.param + E' ζ := by
    rw [h2, h5.unique h7]
    change _ = _ + 1 / 2 * E ζ
    rw [h4]; ring
  refine ⟨L, h1, fun ζ => by rw [h5.fderiv]; exact h8 ζ, fun ζ => ?_⟩
  obtain ⟨b1, b2⟩ := kernel_derivative_norm hV h₁ ξ η ζ
  have b3 := abs_le.1 ((abs_integral_le_integral_abs (f := fun x => kerD V a ξ η ζ x)).trans
    (b1.trans b2))
  have b4 := abs_le.1 (kernel_score_bound hV h₁ ξ η ζ)
  have b5 := abs_le.1 (h6 ζ)
  have hn : 0 ≤ ‖ξ‖ * ‖η‖ * ‖ζ‖ := by positivity
  have h2' : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b6 : 16 * √2 * ‖ξ‖ * ‖η‖ * ‖ζ‖ ≤ 24 * betaRel V 1 * ‖ξ‖ * ‖η‖ * ‖ζ‖ := by
    have := mul_le_mul_of_nonneg_right (h2'.trans (by linarith : 3 / 2 ≤ 3 / 2 * betaRel V 1)) hn
    linarith
  have b7 : 0 ≤ betaRel V 1 * (‖ξ‖ * ‖η‖ * ‖ζ‖) := by positivity
  rw [h8, abs_le]
  constructor <;> linarith [b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

end Constants

end LemmaD4

end FisherRaoGVI
