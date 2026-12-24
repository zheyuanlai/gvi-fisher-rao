module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.FixedStepExample
public import FisherRaoGVI.FixedStepSharp
public import FisherRaoGVI.HessianExample
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.LocalDeficit
public import FisherRaoGVI.Normal
public import FisherRaoGVI.Objective
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-! # Appendix B.4: the estimates in the proof of Theorem 4.3, for the potential `V_κ` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

namespace FixedStepEstimatesAux

open FixedStepSharpAux FixedStepExampleAux

/-! ### Two Gaussian tails -/

/-- `E[(|Z| - t)₊] ≤ √(2/π) e^{-t²/2}`. -/
theorem gauss_abs {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : ℝ => max (|z| - t) 0) (gaussianReal 0 1) ∧
      ∫ z, max (|z| - t) 0 ∂gaussianReal 0 1 ≤ √(2 / Real.pi) * Real.exp (-(t ^ 2 / 2)) := by
  have hi : Integrable (fun z : ℝ => max (|z| - t) 0) (gaussianReal 0 1) := by
    refine ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs.mono' (by fun_prop)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by simpa using ht) (abs_nonneg _)
  refine ⟨hi, ?_⟩
  set b : ℝ := (√(2 * Real.pi))⁻¹ with hb
  have hb0 : 0 ≤ b := by positivity
  have hpdf (z : ℝ) : gaussianPDFReal 0 1 z = b * Real.exp (-(z ^ 2 / 2)) := by
    simp [gaussianPDFReal, hb, neg_div]
  have hd (z : ℝ) : HasDerivAt (fun z => -(b * Real.exp (-(z ^ 2 / 2)))) (b * (z * Real.exp (-(z ^ 2 / 2)))) z := by
    have := (((hasDerivAt_pow 2 z).div_const 2).fun_neg.exp.const_mul b).fun_neg
    exact this.congr_deriv (by push_cast; ring)
  have hlim : Tendsto (fun z : ℝ => -(b * Real.exp (-(z ^ 2 / 2)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => z ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul b).neg
  have hGi : IntegrableOn (fun z => b * (z * Real.exp (-(z ^ 2 / 2)))) (Set.Ioi t) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun z _ => hd z)
      (fun z hz => mul_nonneg hb0 (mul_nonneg (ht.trans (le_of_lt hz)) (Real.exp_pos _).le)) hlim
  have hG := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hd z) hGi hlim
  have hle (z : ℝ) (hz : z ∈ Set.Ioi t) :
      b * Real.exp (-(z ^ 2 / 2)) * max (z - t) 0 ≤ b * (z * Real.exp (-(z ^ 2 / 2))) := by
    have h1 : max (z - t) 0 ≤ z := max_le (by linarith) (ht.trans (le_of_lt hz))
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hb0 (Real.exp_pos (-(z ^ 2 / 2))).le)]
  have hFi : IntegrableOn (fun z => b * Real.exp (-(z ^ 2 / 2)) * max (z - t) 0) (Set.Ioi t) :=
    hGi.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle z hz)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e1 : ∫ z, gaussianPDFReal 0 1 z • max (|z| - t) 0 =
      ∫ z, (fun r => b * Real.exp (-(r ^ 2 / 2)) * max (r - t) 0) |z| := by
    simp only [hpdf, smul_eq_mul, sq_abs]
  have e2 : ∫ z in Set.Ioi 0, b * Real.exp (-(z ^ 2 / 2)) * max (z - t) 0 =
      ∫ z in Set.Ioi t, b * Real.exp (-(z ^ 2 / 2)) * max (z - t) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi ht)
      fun z hz => by
        rw [max_eq_right (sub_nonpos.2 (not_lt.1 (Set.mem_Ioi.not.1 hz.2)) : z - t ≤ 0), mul_zero]
  have e3 : √(2 / Real.pi) = 2 * b := by
    rw [hb, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi)
    field_simp
    nlinarith
  rw [e1, integral_comp_abs (f := fun r => b * Real.exp (-(r ^ 2 / 2)) * max (r - t) 0), e2, e3]
  have := setIntegral_mono_on hFi hGi measurableSet_Ioi hle
  rw [hG] at this
  linarith

/-- `P(|Z| > t) ≤ 2 e^{-t²/2}`, for a function supported on the tail. -/
theorem gauss_tail {f : ℝ → ℝ} {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (h1 : ∀ z, |f z| ≤ K)
    (h0 : ∀ z, |z| ≤ t → f z = 0) :
    |∫ z, f z ∂gaussianReal 0 1| ≤ 2 * K * Real.exp (-(t ^ 2 / 2)) := by
  have hi (s : ℝ) : Integrable (fun z => Real.exp (s * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal s
  have he (s : ℝ) : ∫ z, Real.exp (s * z) ∂gaussianReal 0 1 = Real.exp (s ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
    simpa [mgf] using this
  have hb := norm_integral_le_of_norm_le (f := f)
    (((hi t).add (hi (-t))).const_mul (K * Real.exp (-t ^ 2))) (.of_forall fun z => ?_)
  · refine hb.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hi t) (hi (-t)), he, he, neg_sq, ← two_mul]
    have : Real.exp (-(t ^ 2 / 2)) = Real.exp (-t ^ 2) * Real.exp (t ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · simp only [Pi.add_apply, mul_assoc, mul_add, ← Real.exp_add]
    by_cases hz : |z| ≤ t
    · rw [h0 z hz, norm_zero]; positivity
    · refine (h1 z).trans ?_
      rw [← mul_add]
      refine le_mul_of_one_le_right hK ?_
      rcases lt_abs.1 (not_le.1 hz) with h | h
      · have : 1 ≤ Real.exp (-t ^ 2 + t * z) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-t ^ 2 + -t * z)]
      · have : 1 ≤ Real.exp (-t ^ 2 + -t * z) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-t ^ 2 + t * z)]

/-! ### One step of the covariance recursion -/

/-- The Riemannian step contracts `|u - 1|`, for `u = κ c` and `r = H / κ`. -/
theorem riem_contract {τ u r δ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 4) (hu : |u - 1| ≤ 1 / 8)
    (hr : 1 - δ ≤ r) (hr' : r ≤ 1) (hδ : δ ≤ 1 / 32) :
    |u * Real.exp (τ * (1 - u * r)) - 1| ≤ (1 - τ / 2) * |u - 1| + 2 * τ * δ := by
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hδ0 : 0 ≤ δ := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = |u - 1| := ⟨_, rfl⟩
  rw [← hp] at hu ⊢
  have hp0 : 0 ≤ p := hp ▸ abs_nonneg _
  have p1 : u - 1 ≤ p := hp ▸ le_abs_self _
  have p2 : -p ≤ u - 1 := hp ▸ neg_abs_le _
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - u * r := ⟨_, rfl⟩
  rw [← hy]
  have y1 : 1 - u ≤ y := by rw [hy]; nlinarith
  have y2 : y ≤ 1 - u + 9 / 8 * δ := by rw [hy]; nlinarith
  have hya : |y| ≤ p + 9 / 8 * δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hy3 : y ^ 2 ≤ 1 / 4 * p + 1 / 8 * δ := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y, sq_nonneg (p - 9 / 8 * δ), pow_le_pow_left₀ (abs_nonneg y) hya 2]
  have hτy : |τ * y| ≤ 1 := by rw [abs_mul, abs_of_nonneg hτ]; nlinarith [abs_nonneg y]
  have e1 := Real.add_one_le_exp (τ * y)
  have e2 := Scalar.exp_remainder hτy
  have hτu : τ * u ≤ 9 / 32 := by nlinarith
  have hs1 : (u - 1) * (1 - τ * u) ≤ p * (1 - τ * (7 / 8)) := by
    have : 0 ≤ 1 - τ * u := by linarith
    calc _ ≤ p * (1 - τ * u) := mul_le_mul_of_nonneg_right p1 this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hp0
  have hs2 : -(p * (1 - τ * (7 / 8))) ≤ (u - 1) * (1 - τ * u) := by
    have : 0 ≤ 1 - τ * u := by linarith
    calc _ ≤ -(p * (1 - τ * u)) := neg_le_neg (mul_le_mul_of_nonneg_left (by nlinarith) hp0)
      _ = -p * (1 - τ * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p2 this
  have hτp : 0 ≤ τ * p := mul_nonneg hτ hp0
  have hτδ : 0 ≤ τ * δ := mul_nonneg hτ hδ0
  have hτu0 : 0 ≤ τ * u := mul_nonneg hτ hu0.le
  rw [abs_le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left e1 hu0.le
    have h2 := mul_le_mul_of_nonneg_left y1 hτu0
    nlinarith
  · have h1 : u * Real.exp (τ * y) ≤ u * (1 + τ * y + (τ * y) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hu0.le
    have h2 := mul_le_mul_of_nonneg_left y2 hτu0
    have h3 : u * (τ * y) ^ 2 ≤ 9 / 32 * τ * (1 / 4 * p + 1 / 8 * δ) := by
      calc u * (τ * y) ^ 2 = τ * u * τ * y ^ 2 := by ring
        _ ≤ 9 / 32 * τ * (1 / 4 * p + 1 / 8 * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hτu hτ) hy3 (sq_nonneg y) (by positivity)
    have h4 : τ * u * (9 / 8 * δ) ≤ 9 / 8 * τ * (9 / 8 * δ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith

/-- The Bregman step contracts `|u - 1|`. -/
theorem breg_contract {τ u r δ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 4) (hu : |u - 1| ≤ 1 / 8)
    (hr : 1 - δ ≤ r) (hr' : r ≤ 1) (hδ : δ ≤ 1 / 32) :
    |u * ((1 + τ) / (1 + τ * (u * r))) - 1| ≤ (1 - τ / 2) * |u - 1| + 2 * τ * δ := by
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hδ0 : 0 ≤ δ := by linarith
  have hu0 : 0 < u := by linarith
  have hur : 4 / 5 ≤ u * r := by nlinarith
  have hd : 0 < 1 + τ * (u * r) := by positivity
  have e : u * ((1 + τ) / (1 + τ * (u * r))) - 1 = (u - 1 + τ * (u * (1 - r))) / (1 + τ * (u * r)) := by
    rw [eq_div_iff hd.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']; ring
  have h1 : |u - 1 + τ * (u * (1 - r))| ≤ |u - 1| + τ * (9 / 8 * δ) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (mul_nonneg hτ (mul_nonneg hu0.le (by linarith)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)) hτ
  have h2 : 1 ≤ (1 - τ / 2) * (1 + τ * (u * r)) := by nlinarith [mul_nonneg hτ (sub_nonneg.2 hur)]
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (u - 1))
  have h4 : 0 ≤ τ * δ := mul_nonneg hτ hδ0
  have h5 : 0 ≤ τ * δ * (τ * (u * r)) := by positivity
  nlinarith
/-! ### Averages of `V''` and `V'` near a center -/

section Pot

variable {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ} {v v' h : ℝ → ℝ} (P : Pot κ L₀ w B x₀ N x v v' h)
include P

theorem deriv_near (hκ : 1 ≤ κ) (hw : 0 < w) {j : ℕ} (hj : j ≤ N) (y : ℝ) :
    |v' y - v' (x j) - κ * (y - x j)| ≤ κ * max (|y - x j| - w / 2) 0 := by
  have hd (z : ℝ) : HasDerivAt (fun z => v' z - κ * z) (h z - κ) z :=
    ((P.d2 z).sub ((hasDerivAt_id z).const_mul κ)).congr_deriv (by simp)
  have near (p : ℝ) (hp : |p - x j| ≤ w / 2) : v' p - κ * p = v' (x j) - κ * x j := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (x := x j) (y := p)
      (s := Metric.closedBall (x j) (w / 2)) (fun z _ => (hd z).hasDerivWithinAt)
      (fun z hz => by rw [P.near j hj z (by simpa [Real.dist_eq] using hz)]; simp)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
      (by simpa [Real.dist_eq] using hp)
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have far (p : ℝ) : |(v' y - κ * y) - (v' p - κ * p)| ≤ κ * |y - p| :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
      (fun z _ => (hd z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [P.lo z, P.hi z])
      convex_univ trivial trivial
  obtain ⟨p, hp, hyp⟩ : ∃ p, |p - x j| ≤ w / 2 ∧ |y - p| = max (|y - x j| - w / 2) 0 := by
    by_cases hy : |y - x j| ≤ w / 2
    · exact ⟨y, hy, by rw [sub_self, abs_zero, max_eq_right (by linarith)]⟩
    rcases lt_abs.1 (not_le.1 hy) with h | h
    · refine ⟨x j + w / 2, by rw [add_sub_cancel_left, abs_of_pos (by linarith)], ?_⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_left (by linarith)]; ring
    · refine ⟨x j - w / 2, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)], ?_⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
  have := far p
  rw [near p hp, hyp] at this
  convert this using 2
  ring

variable (hκ : 1 ≤ κ) (hw : 0 < w) {j : ℕ} (hj : j ≤ N) {m c : ℝ} (hm : |m - x j| ≤ w / 8) (hc : 0 < c)
include hκ hw hj hm hc

theorem mean_h_exp : |∫ z, h (m + √c * z) ∂gaussianReal 0 1 - κ| ≤
    2 * κ * Real.exp (-(9 * w ^ 2 / (128 * c))) := by
  have hc' : 0 < √c := Real.sqrt_pos.2 hc
  have hcont : Continuous fun z => h (m + √c * z) := P.smooth_h.continuous.comp (by fun_prop)
  have hi : Integrable (fun z => h (m + √c * z)) (gaussianReal 0 1) :=
    (integrable_const κ).mono' hcont.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (by linarith [P.lo (m + √c * z)])]; exact P.hi _)
  have := gauss_tail (f := fun z => h (m + √c * z) - κ) (K := κ) (t := 3 * w / 8 / √c) (by linarith)
    (by positivity) (fun z => abs_le.2 ⟨by linarith [P.lo (m + √c * z)], by linarith [P.hi (m + √c * z)]⟩)
    (fun z hz => sub_eq_zero.2 (P.near j hj _ ?_))
  · rw [integral_sub hi (integrable_const _)] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    refine this.trans_eq ?_
    rw [div_pow, Real.sq_sqrt hc.le]
    congr 3
    field_simp
    ring
  · rw [le_div_iff₀ hc'] at hz
    have h1 : |√c * z| = |z| * √c := by rw [abs_mul, abs_of_pos hc', mul_comm]
    calc |m + √c * z - x j| = |√c * z + (m - x j)| := by congr 1; ring
      _ ≤ |√c * z| + |m - x j| := abs_add_le _ _
      _ ≤ _ := by rw [h1]; linarith

omit hκ hw hj hm hc in
theorem v'_int (m c : ℝ) : Integrable (fun z => v' (m + √c * z)) (gaussianReal 0 1) := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine ((((integrable_const m).add (hi.const_mul √c)).abs).add (integrable_const x₀)).mono'
    (P.continuous_v'.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z => ?_)
  have h1 := P.grow (m + √c * z)
  have h2 := abs_sub_abs_le_abs_sub (v' (m + √c * z)) (m + √c * z)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

theorem mean_v'_exp : |∫ z, v' (m + √c * z) ∂gaussianReal 0 1 - (v' (x j) + κ * (m - x j))| ≤
    κ * √(2 * c / Real.pi) * Real.exp (-(9 * w ^ 2 / (128 * c))) := by
  have hc' : 0 < √c := Real.sqrt_pos.2 hc
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  obtain ⟨gi, gt⟩ := gauss_abs (t := 3 * w / 8 / √c) (by positivity)
  have hli : Integrable (fun z => v' (x j) + κ * (m - x j) + κ * √c * z) (gaussianReal 0 1) :=
    (integrable_const _).add (hi.const_mul _)
  have hle := norm_integral_le_of_norm_le (f := fun z => v' (m + √c * z) -
    (v' (x j) + κ * (m - x j) + κ * √c * z)) (gi.const_mul (κ * √c)) (.of_forall fun z => ?_)
  · rw [integral_sub (v'_int P m c) hli, integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul, integral_const_mul, integral_id_gaussianReal] at hle
    simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero] at hle
    refine hle.trans ((mul_le_mul_of_nonneg_left gt (by positivity)).trans_eq ?_)
    rw [mul_div_right_comm 2 c, Real.sqrt_mul (by positivity), div_pow, Real.sq_sqrt hc.le]
    have : (3 * w / 8) ^ 2 / c / 2 = 9 * w ^ 2 / (128 * c) := by field_simp; ring
    rw [this]; ring
  · have h1 := deriv_near P hκ hw hj (m + √c * z)
    have h2 : max (|m + √c * z - x j| - w / 2) 0 ≤ √c * max (|z| - 3 * w / 8 / √c) 0 := by
      refine max_le ?_ (by positivity)
      have h3 : |m + √c * z - x j| ≤ √c * |z| + w / 8 := by
        calc |m + √c * z - x j| = |√c * z + (m - x j)| := by congr 1; ring
          _ ≤ |√c * z| + |m - x j| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_of_pos hc']; linarith
      have h4 : √c * (|z| - 3 * w / 8 / √c) = √c * |z| - 3 * w / 8 := by field_simp
      have h5 := mul_le_mul_of_nonneg_left (le_max_left (|z| - 3 * w / 8 / √c) 0) hc'.le
      linarith
    have h6 := h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ κ))
    rw [← mul_assoc] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [Real.norm_eq_abs]
    congr 1; ring

end Pot

section Pot

variable {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ} {v v' h : ℝ → ℝ} (P : Pot κ L₀ w B x₀ N x v v' h)
include P

/-- One step of either update from a point near the `j`-th center: the covariance contraction and the
mean recursion with its remainder `R`. -/
theorem step_facts {η E : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hκ2 : 2 ≤ κ) (hw : 0 < w)
    (hE0 : 0 ≤ E) (hE : ∀ c, 0 < c → |κ * c - 1| ≤ 1 / 8 → Real.exp (-(9 * w ^ 2 / (128 * c))) ≤ E)
    (hE8 : 8 * E ≤ 1 / 8) {j : ℕ} (hj : j ≤ N) (hx : x (j + 1) = x j - η / κ ^ 2 * v' (x j))
    {m c : ℝ} (hc : 0 < c) (hm : |m - x j| ≤ w / 8) (hu : |κ * c - 1| ≤ 1 / 8) (u : Update) :
    ∃ m₁ c₁ R : ℝ, 0 < c₁ ∧ exactUpdate u (pot1 v) (η / κ) (par m c) = par m₁ c₁ ∧
      |κ * c₁ - 1| ≤ (1 - η / κ / 2) * |κ * c - 1| + 4 * (η / κ) * E ∧
      m₁ - x (j + 1) = (1 - η / κ * (κ * c)) * (m - x j) - η / κ / κ * (κ * c - 1) * v' (x j) + R ∧
      |R| ≤ 9 / 8 * (η / κ) * E := by
  have hκ : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hτ : 0 < η / κ := by positivity
  have hτ' : η / κ ≤ 1 / 4 := by rw [div_le_iff₀ hκ0]; linarith
  have hu' := abs_le.1 hu
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ z, h (m + √c * z) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z, v' (m + √c * z) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have h1 := mean_h_exp P hκ hw hj hm hc
  have h1' := (P.mean_h hκ hw hj hm hc.le).2
  have h2 := mean_v'_exp P hκ hw hj hm hc
  have hHe : meanHess (pot1 v) (par m c) = H • 1 := by
    rw [hH]; exact meanHess_par P.d1 P.d2 P.smooth_h.continuous m hc.le
  have hIe : score (pot1 v) (par m c) = cst (-I) := by
    rw [hI]; exact score_par P.d1 P.continuous_v' m hc.le
  rw [← hH] at h1 h1'
  rw [← hI] at h2
  have hEc := hE c hc hu
  have hs : √(2 * c / Real.pi) ≤ 1 := Real.sqrt_le_one.2 (by
    rw [div_le_one Real.pi_pos]
    nlinarith [Real.two_le_pi])
  have hr1 : 1 - 2 * E ≤ H / κ := by
    rw [le_div_iff₀ hκ0]
    have := mul_le_mul_of_nonneg_left hEc (by positivity : 0 ≤ 2 * κ)
    linarith [(abs_le.1 h1).1]
  have hr2 : H / κ ≤ 1 := (div_le_one hκ0).2 h1'
  have hH0 : 0 ≤ H := by
    have : 0 ≤ H / κ := by linarith
    have := mul_nonneg this hκ0.le
    rwa [div_mul_cancel₀ _ hκ0.ne'] at this
  have hM : κ * c * (H / κ) = c * H := by field_simp
  have hE2 : 2 * E ≤ 1 / 32 := by linarith
  have hR : |η / κ * c * (v' (x j) + κ * (m - x j) - I)| ≤ 9 / 8 * (η / κ) * E := by
    rw [abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    calc _ ≤ η / κ * c * (κ * E) := by
          refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul ?_ hEc (Real.exp_pos _).le hκ0.le))
            (by positivity)
          exact mul_le_of_le_one_right hκ0.le hs
      _ = κ * c * (η / κ * E) := by ring
      _ ≤ 9 / 8 * (η / κ * E) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hfin {r : ℝ} (hr : |κ * c * r - 1| ≤ (1 - η / κ / 2) * |κ * c - 1| + 2 * (η / κ) * (2 * E))
      (he : exactUpdate u (pot1 v) (η / κ) (par m c) = par (m + η / κ * (c * -I)) (c * r)) :
      ∃ m₁ c₁ R : ℝ, 0 < c₁ ∧ exactUpdate u (pot1 v) (η / κ) (par m c) = par m₁ c₁ ∧
        |κ * c₁ - 1| ≤ (1 - η / κ / 2) * |κ * c - 1| + 4 * (η / κ) * E ∧
        m₁ - x (j + 1) = (1 - η / κ * (κ * c)) * (m - x j) - η / κ / κ * (κ * c - 1) * v' (x j) + R ∧
        |R| ≤ 9 / 8 * (η / κ) * E := by
    refine ⟨_, _, _, ?_, he, by rw [← mul_assoc]; linarith, ?_, hR⟩
    · have h3 : |κ * c * r - 1| ≤ 1 / 2 := by
        refine hr.trans ?_
        nlinarith [abs_nonneg (κ * c - 1), mul_le_mul hτ' hE2 (by positivity) (by norm_num)]
      have h4 : 0 < κ * (c * r) := by rw [← mul_assoc]; linarith [(abs_le.1 h3).1]
      exact pos_of_mul_pos_right h4 hκ0.le
    · rw [hx]; field_simp; ring
  cases u
  · refine hfin (r := Real.exp (η / κ * (1 - c * H))) ?_ ?_
    · rw [← hM]; exact riem_contract hτ.le hτ' hu hr1 hr2 hE2
    · change riemUpdate (pot1 v) (η / κ) (par m c) = _
      rw [riemUpdate, hHe, hIe, riem_par hc.le]
  · refine hfin (r := (1 + η / κ) / (1 + η / κ * (c * H))) ?_ ?_
    · rw [← hM]; exact breg_contract hτ.le hτ' hu hr1 hr2 hE2
    · change bregUpdate (pot1 v) (η / κ) (par m c) = _
      rw [bregUpdate, hHe, hIe, breg_par hc hτ.le hH0]

omit P in
/-- `|m - x_j|` after one step, once `|κ c - 1| ≤ 8 E`. -/
theorem mean_contract {η E G D D₁ R u V : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hκ2 : 2 ≤ κ)
    (hE8 : 8 * E ≤ 1 / 8) (hu : |u - 1| ≤ 8 * E) (hV : |V| ≤ G)
    (h1 : D₁ = (1 - η / κ * u) * D - η / κ / κ * (u - 1) * V + R) (hR : |R| ≤ 9 / 8 * (η / κ) * E) :
    |D₁| ≤ (1 - 7 * (η / κ) / 8) * |D| + η / κ / κ * (8 * E * G) + 9 / 8 * (η / κ) * E := by
  have hκ0 : 0 < κ := by linarith
  have hτ : 0 < η / κ := by positivity
  have hτ' : η / κ ≤ 1 / 4 := by rw [div_le_iff₀ hκ0]; linarith
  have hu' := abs_le.1 (hu.trans hE8)
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hR)
  · rw [abs_mul, abs_of_nonneg (by nlinarith)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  · rw [mul_assoc, abs_mul, abs_of_pos (by positivity), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hV (abs_nonneg _) ((abs_nonneg _).trans hu)) (by positivity)

theorem step_aux {η E ρ G : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hκ2 : 2 ≤ κ) (hw : 0 < w)
    (hE0 : 0 ≤ E) (hE : ∀ c, 0 < c → |κ * c - 1| ≤ 1 / 8 → Real.exp (-(9 * w ^ 2 / (128 * c))) ≤ E)
    (hE8 : 8 * E ≤ 1 / 8) (hρ : ρ ≤ w / 8) (hG : 8 * E * G + 9 / 8 * (κ * E) ≤ 7 / 8 * (κ * ρ))
    {j : ℕ} (hj : j ≤ N) (hxG : |v' (x j)| ≤ G) (hx : x (j + 1) = x j - η / κ ^ 2 * v' (x j))
    {a : Param 1} (ha : Near κ (8 * ρ) (8 * E) (x j) a) (u : Update) :
    Near κ (8 * ρ) (8 * E) (x (j + 1)) (exactUpdate u (pot1 v) (η / κ) a) := by
  obtain ⟨m, c, hc, rfl, hm, hu⟩ := ha
  have hκ0 : 0 < κ := by linarith
  have hτ : 0 < η / κ := by positivity
  have hτ' : η / κ ≤ 1 / 4 := by rw [div_le_iff₀ hκ0]; linarith
  rw [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] at hm
  obtain ⟨m₁, c₁, R, hc₁, he, h1, h2, h3⟩ :=
    step_facts P hη hη' hκ2 hw hE0 hE hE8 hj hx hc (hm.trans hρ) (hu.trans hE8) u
  refine ⟨m₁, c₁, hc₁, he, ?_, by nlinarith⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
  have h4 := mean_contract hη hη' hκ2 hE8 hu hxG h2 h3
  have h5 := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ η / κ / κ)
  have e1 : η / κ / κ * (8 * E * G + 9 / 8 * (κ * E)) = η / κ / κ * (8 * E * G) + 9 / 8 * (η / κ) * E := by
    field_simp
  have e2 : η / κ / κ * (7 / 8 * (κ * ρ)) = 7 * (η / κ) / 8 * ρ := by field_simp
  rw [e1, e2] at h5
  have h6 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1 - 7 * (η / κ) / 8)
  linarith

variable (hκ : 1 ≤ κ) {c : ℝ} (hc : 0 < c)
include hκ hc

/-! ### Energies on the mean axis -/

omit hκ hc in
theorem v'_odd (y : ℝ) : v' (-y) = -v' y := by
  have h1 := (P.d1 (-y)).comp y (hasDerivAt_neg y)
  have h2 : v ∘ Neg.neg = v := funext fun y => P.even y
  rw [h2] at h1
  linarith [h1.unique (P.d1 y)]

omit hc in
theorem v_int (m c : ℝ) : Integrable (fun z => v (m + √c * z)) (gaussianReal 0 1) := by
  have hi : Integrable (fun z : ℝ => (m + √c * z) ^ 2) (gaussianReal 0 1) :=
    ((memLp_const m).add ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul √c)).integrable_sq
  refine (hi.add (integrable_const (x₀ ^ 2 / 2))).mono'
    (P.smooth_v.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (le_trans (by positivity) (P.v_lower hκ _))]
  exact P.v_upper _

/-- The equality in (B.16), for the energy. -/
theorem energy_ftc (X : ℝ) : energy (pot1 v) (par X c) = energy (pot1 v) (par 0 c) +
    ∫ s in (0 : ℝ)..X, ∫ z, v' (s + √c * z) ∂gaussianReal 0 1 := by
  have hz (z : ℝ) : ∫ s in (0 : ℝ)..X, v' (s + √c * z) = v (X + √c * z) - v (0 + √c * z) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (P.d1 (s + √c * z)).comp_add_const s (√c * z))
      ((P.continuous_v'.comp (by fun_prop)).intervalIntegrable _ _)
  rw [intervalIntegral_integral_swap (f := fun s z => v' (s + √c * z))]
  · simp only [hz]
    rw [integral_sub (v_int P hκ X c) (v_int P hκ 0 c), energy_par P.smooth_v.continuous X hc.le,
      energy_par P.smooth_v.continuous 0 hc.le]
    ring
  · have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 X)) := by
      unfold Set.uIoc; infer_instance
    have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have h1 : Integrable (fun s : ℝ => |s|) (volume.restrict (Set.uIoc 0 X)) :=
      continuous_abs.integrableOn_uIoc
    refine ((h1.comp_fst (gaussianReal 0 1)).add
      ((((hi.const_mul √c).abs).add (integrable_const x₀)).comp_snd _)).mono'
      (P.continuous_v'.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => ?_)
    have h2 := P.grow (p.1 + √c * p.2)
    have h3 := abs_sub_abs_le_abs_sub (v' (p.1 + √c * p.2)) (p.1 + √c * p.2)
    have h4 := abs_add_le p.1 (√c * p.2)
    simp only [Pi.add_apply, Real.norm_eq_abs, Function.uncurry]
    linarith

omit hκ hc in
theorem mean_v'_zero (c : ℝ) : ∫ z, v' (0 + √c * z) ∂gaussianReal 0 1 = 0 :=
  HessianExampleAux.gauss_odd fun z => by rw [← v'_odd P]; congr 1; ring

theorem energy_lower' (X : ℝ) :
    energy (pot1 v) (par 0 c) + X ^ 2 / 2 ≤ energy (pot1 v) (par X c) := by
  have hp (z : ℝ) : v (0 + √c * z) + v' (0 + √c * z) * X + X ^ 2 / 2 ≤ v (X + √c * z) := by
    have := (P.normalized hκ).taylor_lower (cst (0 + √c * z)) (cst (X + √c * z))
    rw [pot1_gradient P.d1, EuclideanSpace.norm_sq_eq] at this
    simp [pot1, cst, PiLp.inner_apply] at this
    simp only [zero_add]
    linarith
  have i1 := (v'_int P 0 c).mul_const X
  have i2 : Integrable (fun z => v (0 + √c * z) + v' (0 + √c * z) * X) (gaussianReal 0 1) :=
    (v_int P hκ 0 c).add i1
  have := integral_mono (i2.add (integrable_const (X ^ 2 / 2))) (v_int P hκ X c) hp
  simp only [Pi.add_apply] at this
  rw [integral_add i2 (integrable_const _), integral_add (v_int P hκ 0 c) i1, integral_mul_const, mean_v'_zero P] at this
  rw [energy_par P.smooth_v.continuous X hc.le, energy_par P.smooth_v.continuous 0 hc.le]
  simp only [integral_const, probReal_univ, one_smul] at this
  linarith

theorem energy_upper' {K X : ℝ} (hK : ∀ y, |v' y| ≤ |y| + K) (hX : 0 ≤ X) :
    energy (pot1 v) (par X c) ≤
      energy (pot1 v) (par 0 c) + X ^ 2 / 2 + (K + √(2 * c / Real.pi)) * X := by
  have hp (z : ℝ) : v (X + √c * z) ≤ v (0 + √c * z) + (X ^ 2 / 2 + K * X) + √c * X * |z| := by
    have hz : ∫ s in (0 : ℝ)..X, v' (s + √c * z) = v (X + √c * z) - v (0 + √c * z) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (P.d1 (s + √c * z)).comp_add_const s (√c * z))
        ((P.continuous_v'.comp (by fun_prop)).intervalIntegrable _ _)
    have h1 := intervalIntegral.integral_mono_on (g := fun s => s + (√c * |z| + K)) (μ := volume) hX
      ((P.continuous_v'.comp (by fun_prop : Continuous fun s => s + √c * z)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => s + (√c * |z| + K)).intervalIntegrable _ _)
      fun s hs => (le_abs_self _).trans ((hK _).trans (by
        have := abs_add_le s (√c * z)
        rw [abs_of_nonneg hs.1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)] at this
        linarith))
    simp only [Function.comp_apply] at h1
    rw [hz, intervalIntegral.integral_add (by simp) (by simp), integral_id,
      intervalIntegral.integral_const] at h1
    simp only [smul_eq_mul] at h1
    linarith
  obtain ⟨gi, gt⟩ := gauss_abs le_rfl
  have e (z : ℝ) : max |z| 0 = |z| := max_eq_left (abs_nonneg z)
  simp only [sub_zero, e] at gi gt
  have i1 : Integrable (fun z => v (0 + √c * z) + (X ^ 2 / 2 + K * X)) (gaussianReal 0 1) :=
    (v_int P hκ 0 c).add (integrable_const _)
  have := integral_mono (v_int P hκ X c) (i1.add (gi.const_mul (√c * X))) hp
  simp only [Pi.add_apply] at this
  rw [integral_add i1 (gi.const_mul _), integral_add (v_int P hκ 0 c) (integrable_const _),
    integral_const_mul] at this
  simp only [integral_const, probReal_univ, one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left gt (by positivity : 0 ≤ √c * X)
  have h3 : √c * X * (√(2 / Real.pi) * Real.exp (-((0 : ℝ) ^ 2 / 2))) = √(2 * c / Real.pi) * X := by
    rw [mul_div_right_comm 2 c, Real.sqrt_mul (by positivity)]
    simp; ring
  rw [h3] at h2
  rw [energy_par P.smooth_v.continuous X hc.le, energy_par P.smooth_v.continuous 0 hc.le]
  linarith

end Pot

/-! ### The choice of constants -/

variable {φ : ℝ → ℝ} {η L₀ T Y κ : ℝ}

/-- `V_κ'(y) = y + (κ - 1) w_κ ∑ (Φ + Φ)`, hence `|V_κ'(y)| ≤ |y| + J_κ (N_κ + 1)`. -/
theorem deriv_grow (hφ : IsFixedStepBump φ) (hκ : 1 ≤ κ) (hw : 0 < fixedStepWidth φ L₀ κ) (y : ℝ) :
    |deriv (fixedStepV φ η L₀ T Y κ) y| ≤ |y| + fixedStepMass φ L₀ κ * (fixedStepCount η T κ + 1) := by
  have hb := bump hφ
  have hc : ContDiff ℝ ∞ (fixedStepCurv φ η L₀ T Y κ) :=
    contDiff_const.add (contDiff_const.mul (S_contDiff hφ.smooth))
  have h1 := hasDerivAt_prim (contDiff_prim hc (hasDerivAt_prim hc.continuous)).continuous
  set Φ : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, φ s with hΦ
  set x := fixedStepCenter φ η L₀ T Y κ with hx
  set w := fixedStepWidth φ L₀ κ with hw'
  set N := fixedStepCount η T κ with hN
  have hd2 (y : ℝ) : HasDerivAt (fun y => y + (κ - 1) * w * S w N x Φ y) (fixedStepCurv φ η L₀ T Y κ y) y := by
    refine ((hasDerivAt_id y).add ((S_hasDerivAt hb.prim y).const_mul ((κ - 1) * w))).congr_deriv ?_
    rw [fixedStepCurv, ← hx, ← hw', ← hN, ← S]
    field_simp
  have h0 : S w N x Φ 0 = 0 := by
    have := S_odd (w := w) (N := N) (x := x) hb.odd 0
    rw [neg_zero] at this
    linarith
  have e : deriv (fixedStepV φ η L₀ T Y κ) y = y + (κ - 1) * w * S w N x Φ y := by
    refine (h1 y).deriv.trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd2 y)
      (hc.continuous.intervalIntegrable _ _), h0]
    ring
  have hle (u : ℝ) : |Φ u| ≤ (∫ u, φ u) / 2 := by
    have hm : Monotone Φ := monotone_of_hasDerivAt_nonneg hb.prim hb.nonneg
    have h2 (u : ℝ) : Φ u ≤ (∫ u, φ u) / 2 :=
      (hm (le_max_left u 1)).trans_eq (hb.right _ (le_max_right u 1))
    exact abs_le.2 ⟨by linarith [h2 (-u), hb.odd u], h2 u⟩
  have hS : |S w N x Φ y| ≤ (N + 1) * ∫ u, φ u := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (∫ u, φ u) fun i _ => ?_).trans ?_)
    · exact (abs_add_le _ _).trans (by linarith [hle ((y - x i) / w), hle ((y + x i) / w)])
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hκw : 0 ≤ (κ - 1) * w := mul_nonneg (by linarith) hw.le
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hκw, fixedStepMass, ← hw', mul_assoc _ (∫ u, φ u), mul_comm (∫ u, φ u)]
  exact mul_le_mul_of_nonneg_left hS hκw

/-- What the estimates use about the parameters, with `E = e^{-γκ³}`. -/
structure Good (φ : ℝ → ℝ) (η L₀ T Y κ γ D : ℝ) : Prop where
  two_le : 2 ≤ κ
  w_pos : 0 < fixedStepWidth φ L₀ κ
  pot : Pot κ L₀ (fixedStepWidth φ L₀ κ) (fixedStepMass φ L₀ κ / 2) (Y * κ ^ 4 / η)
    (fixedStepCount η T κ) (fixedStepCenter φ η L₀ T Y κ) (fixedStepV φ η L₀ T Y κ)
    (deriv (fixedStepV φ η L₀ T Y κ)) (iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ))
  Y_pos : 0 < Y
  w_le : fixedStepWidth φ L₀ κ ≤ Y * κ / 4
  sep : ∀ j < fixedStepCount η T κ, 3 * Y / 4 * κ ^ 2 ≤
    fixedStepCenter φ η L₀ T Y κ j - fixedStepCenter φ η L₀ T Y κ (j + 1)
  two_le_start : 2 ≤ Y * κ ^ 4 / η
  lo : ∀ j ≤ fixedStepCount η T κ, 3 / 4 * (Y * κ ^ 4 / η) ≤ fixedStepCenter φ η L₀ T Y κ j
  hi : ∀ j ≤ fixedStepCount η T κ, fixedStepCenter φ η L₀ T Y κ j ≤ Y * κ ^ 4 / η
  step : ∀ j ≤ fixedStepCount η T κ, fixedStepCenter φ η L₀ T Y κ (j + 1) =
    fixedStepCenter φ η L₀ T Y κ j -
      η / κ ^ 2 * deriv (fixedStepV φ η L₀ T Y κ) (fixedStepCenter φ η L₀ T Y κ j)
  total : fixedStepMass φ L₀ κ * (fixedStepCount η T κ + 1) ≤ Y * κ ^ 4 / η
  tail : ∀ c, 0 < c → |κ * c - 1| ≤ 1 / 8 →
    Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) ≤ Real.exp (-(γ * κ ^ 3))
  small : D * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) ≤ 1 / 8
  small' : D * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) ≤ fixedStepWidth φ L₀ κ / 8

theorem setup (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T)
    (hT' : T ≤ 1 / 8) : ∃ γ : ℝ, 0 < γ ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∀ D, 0 ≤ D →
      ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → Good φ η L₀ T Y κ γ D := by
  obtain ⟨a, ha⟩ : ∃ a, a = (⨆ u, |deriv φ u|) / L₀ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos (bump hφ).A_pos hL
  obtain ⟨Y₀, hY₀, H⟩ := exists_large hφ hη hL
  refine ⟨a ^ 2 / 64, by positivity, Y₀, hY₀, fun Y hY D hD => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = a ^ 2 / 64 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  rw [← hγ]
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY
  have k1 : 0 ≤ 16 * D / γ ^ 2 := by positivity
  have k2 : 0 ≤ 32 * D / (γ ^ 2 * a) := by positivity
  refine ⟨κ₀ + 16 * D / γ ^ 2 + 32 * D / (γ ^ 2 * a), by linarith, fun κ hκ => ?_⟩
  obtain ⟨a', ha', hY, hκ2, h1, h2⟩ := H κ (by linarith)
  obtain rfl : a' = a := ha'.trans ha.symm
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hw, ⟨v', h, P⟩, h7, hx0, hx1, hx2, -⟩ := main_aux hφ hη hη' hL hT hT' ha hY hκ2 h1 h2
  have hd1 : v' = deriv (fixedStepV φ η L₀ T Y κ) := funext fun y => (P.d1 y).deriv.symm
  have hi2 : h = iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hd1]; exact funext fun y => (P.d2 y).deriv.symm
  rw [hd1, hi2] at P
  have hwa : fixedStepWidth φ L₀ κ = (κ - 1) * a' := by rw [fixedStepWidth, ha, mul_div_assoc]
  have hw1 : a' * κ / 2 ≤ fixedStepWidth φ L₀ κ := by rw [hwa]; nlinarith
  have hN : (fixedStepCount η T κ : ℝ) ≤ 1 / 8 * (κ ^ 2 / η) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hT' (by positivity)
  have hb := bump hφ
  have hs : κ ≤ κ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = κ ^ 3 * Real.exp (-(γ * κ ^ 3)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq2 : γ ^ 2 * κ ^ 3 * q ≤ 2 := by
    have e1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ γ * κ ^ 3)
    have e2 : Real.exp (γ * κ ^ 3) * Real.exp (-(γ * κ ^ 3)) = 1 := by rw [← Real.exp_add]; simp
    have e3 : (γ * κ ^ 3) ^ 2 / 2 * Real.exp (-(γ * κ ^ 3)) ≤ 1 := by
      rw [← e2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have : 0 ≤ γ * κ ^ 3 := by positivity
      linarith
    rw [hq]; linarith
  have hDq : D * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) = D * q := by rw [hq, mul_assoc]
  refine ⟨hκ2, hw, P, by linarith, by rw [hwa]; nlinarith, hx2, ?_, hx1, fun j => ?_, fun j hj => ?_, ?_, fun c hc hu => ?_, ?_, ?_⟩
  · nlinarith
  · induction j with
    | zero => intro _; rw [fixedStepCenter]
    | succ j ih =>
      intro hj
      have : 0 ≤ 3 * Y / 4 * κ ^ 2 := by
        have : 0 < Y := by linarith
        positivity
      linarith [ih (by omega), hx2 j hj]
  · rw [P.center j hj, fixedStepCenter]; ring
  · have s1 := (sizes hη hη' ha0 hY hκ2 h1 h2 hwa rfl hN).1
    refine le_trans ?_ s1
    rw [fixedStepMass, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hw.le)
    exact mul_le_mul_of_nonneg_right (by linarith [hb.b_le]) (by positivity)
  · rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity), hγ]
    have e1 : (a' * κ / 2) ^ 2 ≤ fixedStepWidth φ L₀ κ ^ 2 := pow_le_pow_left₀ (by positivity) hw1 2
    have e2 : a' ^ 2 * κ ^ 2 * (κ * c) ≤ a' ^ 2 * κ ^ 2 * (9 / 8) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu).2]) (by positivity)
    linarith
  · have e1 : 16 * D ≤ κ ^ 3 * γ ^ 2 := (div_le_iff₀ (by positivity)).1 (by linarith)
    rw [hDq]
    nlinarith [mul_le_mul_of_nonneg_right e1 hq0]
  · have e1 : 32 * D ≤ κ ^ 3 * (γ ^ 2 * a') := (div_le_iff₀ (by positivity)).1 (by linarith)
    have e2 := mul_le_mul_of_nonneg_right e1 hq0
    have e3 := mul_le_mul_of_nonneg_left hq2 ha0.le
    rw [hDq]
    nlinarith

/-- The shadowing bounds along the iteration, with explicit constants. -/
theorem shadow_good {γ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (G : Good φ η L₀ T Y κ γ (20 * Y / η + 10))
    (u : Update) {j : ℕ} (hj : j ≤ fixedStepCount η T κ) : ∃ m c : ℝ, 0 < c ∧
      (exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j] (par (Y * κ ^ 4 / η) κ⁻¹) = par m c ∧
      |m - fixedStepCenter φ η L₀ T Y κ j| ≤ (20 * Y / η + 2) * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) ∧
      |κ * c - 1| ≤ 8 * Real.exp (-(γ * κ ^ 3)) := by
  have hY0 := G.Y_pos
  have hκ1 : 1 ≤ κ := by linarith [G.two_le]
  have hκ0 : 0 < κ := by linarith
  have hκ3 : 1 ≤ κ ^ 3 := one_le_pow₀ hκ1
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(γ * κ ^ 3)) := ⟨_, rfl⟩
  have s1 := G.small
  have s2 := G.small'
  have ht := G.tail
  rw [← hE] at s1 s2 ⊢
  simp only [← hE] at ht
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hEκ : E ≤ κ ^ 3 * E := le_mul_of_one_le_left hE0.le hκ3
  have hYE : 0 ≤ 20 * Y / η * κ ^ 3 * E := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (20 * Y / η + 2) * κ ^ 3 * E := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hstep (j : ℕ) (hj : j ≤ fixedStepCount η T κ) (a : Param 1)
      (ha : Near κ (8 * ρ) (8 * E) (fixedStepCenter φ η L₀ T Y κ j) a) :=
    step_aux G.pot (η := η) (E := E) (ρ := ρ) (G := 2 * (Y * κ ^ 4 / η)) hη hη' G.two_le G.w_pos hE0.le ht
      (by linarith) (by rw [hρ]; linarith) (by
        have e : 8 * E * (2 * (Y * κ ^ 4 / η)) = 4 / 5 * (κ * (20 * Y / η * κ ^ 3 * E)) := by ring
        have e2 := mul_le_mul_of_nonneg_left hEκ hκ0.le
        have e3 : 0 ≤ κ * (20 * Y / η * κ ^ 3 * E) := by positivity
        have e4 : 0 ≤ κ * E := by positivity
        rw [e, hρ]
        linarith) hj (by
        have h1 := abs_le.1 (G.pot.grow (fixedStepCenter φ η L₀ T Y κ j))
        have h2 := G.lo j hj
        have h3 := G.hi j hj
        exact abs_le.2 ⟨by linarith [G.two_le_start], by linarith⟩) (G.step j hj) ha u
  obtain ⟨m', c', hc', he, hm', hu'⟩ := iterate_near hstep (a := par (Y * κ ^ 4 / η) κ⁻¹)
    ⟨_, κ⁻¹, inv_pos.2 hκ0, rfl, by rw [fixedStepCenter, sub_self, abs_zero]; positivity, by
      rw [mul_inv_cancel₀ hκ0.ne', sub_self, abs_zero]; positivity⟩ j hj
  rw [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), hρ] at hm'
  exact ⟨m', c', hc', he, hm', hu'⟩

/-! ### The objective near a center -/

/-- The partial derivatives of the objective in one dimension: `∂_m ℰ = -g`, `∂_c ℰ = ½ (H - c⁻¹)`. -/
theorem objective_partial {V : Vec 1 → ℝ} (hV : UniformCurvature V) (m : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun s => objective V (par s c)) (-score V (par m c) 0) m ∧
      HasDerivAt (fun s => objective V (par m s)) ((meanHess V (par m c) 0 0 - c⁻¹) / 2) c := by
  obtain ⟨L, hL, hL'⟩ := objective_differential hV (a := par m c) (posDef_smul_one hc)
  have line (r : ℝ) (ξ : Tan 1) :
      HasDerivAt (fun s => objective V ((par m c).shift ((s - r) • ξ))) (L ξ) r := by
    have h1 : HasDerivAt (fun s : ℝ => (s - r) • ξ) ξ r := by
      simpa using ((hasDerivAt_id r).sub_const r).smul_const ξ
    exact HasFDerivAt.comp_hasDerivAt r (by simpa using hL) h1
  constructor
  · refine ((line m (Tan.mk (cst 1) 0)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · rw [hL', Tan.mat_mk (by simp)]
      simp [PiLp.inner_apply, cst]
    · refine congrArg (objective V) (Prod.ext ?_ ?_)
      · ext i; simp [Param.shift, par, cst]
      · simp [Param.shift, par, Tan.mat_mk (M := (0 : Mat 1)) Matrix.transpose_zero]
  · refine ((line c (Tan.mk 0 1)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · have hi : (c • (1 : Mat 1))⁻¹ = c⁻¹ • 1 := Matrix.inv_eq_left_inv (by simp [smul_smul, hc.ne'])
      rw [hL', Tan.mat_mk (by simp)]
      simp [Matrix.trace, par, hi]
    · refine congrArg (objective V) (Prod.ext ?_ ?_)
      · ext i; simp [Param.shift, par, cst]
      · simp only [Param.shift, par, Tan.mat_smul, Tan.mat_mk Matrix.transpose_one, ← add_smul]
        congr 1; ring

variable {γ D : ℝ}

/-- `g` and `H` near a center: `|g| ≤ C_η κ⁴` and `½ |H - c⁻¹| ≤ κ`. -/
theorem nbhd_bounds (G : Good φ η L₀ T Y κ γ D) {j : ℕ} (hj : j ≤ fixedStepCount η T κ)
    {m c : ℝ} (hm : |m - fixedStepCenter φ η L₀ T Y κ j| ≤ fixedStepWidth φ L₀ κ / 8)
    (hu : |κ * c - 1| ≤ 1 / 8) :
    0 < c ∧ |-score (pot1 (fixedStepV φ η L₀ T Y κ)) (par m c) 0| ≤ (2 * Y / η + Y + 1) * κ ^ 4 ∧
      |(meanHess (pot1 (fixedStepV φ η L₀ T Y κ)) (par m c) 0 0 - c⁻¹) / 2| ≤ 1 * κ := by
  have P := G.pot
  have hκ2 := G.two_le
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hY := G.Y_pos
  have hu' := abs_le.1 hu
  have hc : 0 < c := pos_of_mul_pos_right (by linarith : 0 < κ * c) hκ0.le
  refine ⟨hc, ?_, ?_⟩
  · rw [score_par P.d1 P.continuous_v' m hc.le]
    change |-(-∫ z, _ ∂_)| ≤ _
    rw [neg_neg]
    have h1 := mean_v'_exp P hκ1 G.w_pos hj hm hc
    have hs : √(2 * c / Real.pi) ≤ 1 := Real.sqrt_le_one.2 (by
      rw [div_le_one Real.pi_pos]; nlinarith [Real.two_le_pi])
    have he : Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h2 : κ * √(2 * c / Real.pi) * Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) ≤ κ * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hκ0.le) he (Real.exp_pos _).le (by positivity)
    have h3 := abs_le.1 (P.grow (fixedStepCenter φ η L₀ T Y κ j))
    have h4 := mul_le_mul_of_nonneg_left (abs_le.1 (hm.trans (div_le_div_of_nonneg_right G.w_le (by norm_num)))).1 hκ0.le
    have h5 := mul_le_mul_of_nonneg_left (abs_le.1 (hm.trans (div_le_div_of_nonneg_right G.w_le (by norm_num)))).2 hκ0.le
    have k1 : κ ≤ κ ^ 4 := le_self_pow₀ hκ1 (by norm_num)
    have k2 : κ ^ 2 ≤ κ ^ 4 := pow_le_pow_right₀ hκ1 (by norm_num)
    have k3 := mul_le_mul_of_nonneg_left k2 hY.le
    have k4 : (2 * Y / η + Y + 1) * κ ^ 4 = 2 * (Y * κ ^ 4 / η) + Y * κ ^ 4 + κ ^ 4 := by ring
    have h6 := abs_le.1 (h1.trans h2)
    have h7 := G.lo j hj
    have h8 := G.hi j hj
    have h9 : 0 ≤ Y * κ ^ 4 := by positivity
    rw [k4]
    exact abs_le.2 ⟨by linarith [G.two_le_start], by linarith⟩
  · have hH : meanHess (pot1 (fixedStepV φ η L₀ T Y κ)) (par m c) 0 0 =
        ∫ z, iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ) (m + √c * z) ∂gaussianReal 0 1 := by
      rw [meanHess_par P.d1 P.d2 P.smooth_h.continuous m hc.le]; simp
    have h1 := gauss_sandwich P.smooth_h.continuous (m := m) (a₁ := 1) (b₁ := 0) (c₁ := 0) (a₂ := κ)
      (b₂ := 0) (c₂ := 0) hc.le (fun y => by linarith [P.lo y]) (fun y => by linarith [P.hi y])
    rw [← hH] at h1
    have h2 : c⁻¹ ≤ 2 * κ := by
      rw [inv_le_iff_one_le_mul₀ hc]; linarith
    have h3 : 0 < c⁻¹ := inv_pos.2 hc
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The objective varies by at most `C_η κ⁴ |m - x_j| + |κ c - 1|` near the `j`-th center. -/
theorem objective_near (G : Good φ η L₀ T Y κ γ D) {j : ℕ} (hj : j ≤ fixedStepCount η T κ)
    {m c : ℝ} (hm : |m - fixedStepCenter φ η L₀ T Y κ j| ≤ fixedStepWidth φ L₀ κ / 8)
    (hu : |κ * c - 1| ≤ 1 / 8) :
    |objective (pot1 (fixedStepV φ η L₀ T Y κ)) (par m c) -
        objective (pot1 (fixedStepV φ η L₀ T Y κ)) (par (fixedStepCenter φ η L₀ T Y κ j) κ⁻¹)| ≤
      (2 * Y / η + Y + 1) * κ ^ 4 * |m - fixedStepCenter φ η L₀ T Y κ j| + 1 * |κ * c - 1| := by
  have hκ0 : 0 < κ := by linarith [G.two_le]
  have hV := G.pot.uniformCurvature (by linarith [G.two_le])
  have hw := G.w_pos
  have hc := (nbhd_bounds G hj hm hu).1
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := fixedStepCenter φ η L₀ T Y κ j) (y := m)
    (s := Metric.closedBall (fixedStepCenter φ η L₀ T Y κ j) (fixedStepWidth φ L₀ κ / 8))
    (fun s _ => ((objective_partial hV s hc).1).hasDerivWithinAt)
    (fun s hs => (nbhd_bounds G hj (by simpa [Real.dist_eq] using hs) hu).2.1)
    (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity)) (by simpa [Real.dist_eq] using hm)
  have h0 : |fixedStepCenter φ η L₀ T Y κ j - fixedStepCenter φ η L₀ T Y κ j| ≤ fixedStepWidth φ L₀ κ / 8 := by
    rw [sub_self, abs_zero]; positivity
  have hball (s : ℝ) (hs : s ∈ Metric.closedBall κ⁻¹ (1 / 8 / κ)) : |κ * s - 1| ≤ 1 / 8 := by
    rw [Metric.mem_closedBall, Real.dist_eq, le_div_iff₀ hκ0] at hs
    rwa [show κ * s - 1 = (s - κ⁻¹) * κ by field_simp, abs_mul, abs_of_pos hκ0]
  have e : |κ * c - 1| = κ * |c - κ⁻¹| := by
    rw [show κ * c - 1 = κ * (c - κ⁻¹) by field_simp, abs_mul, abs_of_pos hκ0]
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := κ⁻¹) (y := c)
    (s := Metric.closedBall κ⁻¹ (1 / 8 / κ))
    (fun s hs => ((objective_partial hV (fixedStepCenter φ η L₀ T Y κ j)
      (nbhd_bounds G hj h0 (hball s hs)).1).2).hasDerivWithinAt)
    (fun s hs => (nbhd_bounds G hj h0 (hball s hs)).2.2)
    (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
    (by rw [Metric.mem_closedBall, Real.dist_eq, le_div_iff₀ hκ0]; linarith)
  simp only [Real.norm_eq_abs] at h1 h2
  rw [e]
  refine (abs_sub_le _ (objective (pot1 (fixedStepV φ η L₀ T Y κ))
    (par (fixedStepCenter φ η L₀ T Y κ j) c)) _).trans ?_
  linarith

end FixedStepEstimatesAux

open FixedStepEstimatesAux FixedStepSharpAux

variable {φ : ℝ → ℝ} {η L₀ T : ℝ}

/-- Proof of Theorem 4.3: `|V_κ'(x) - V_κ'(x_j) - κ (x - x_j)| ≤ κ (|x - x_j| - w_κ / 2)₊` for all `x`. -/
theorem fixedStepV_deriv_near (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ xj, (∃ j ≤ fixedStepCount η T κ, xj = fixedStepCenter φ η L₀ T Y κ j) →
        ∀ x, |deriv V x - deriv V xj - κ * (x - xj)| ≤
          κ * max (|x - xj| - fixedStepWidth φ L₀ κ / 2) 0 := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl _ ⟨j, hj, rfl⟩ x
  have G := H κ hκ
  exact deriv_near G.pot (by linarith [G.two_le]) G.w_pos hj x

/-- Proof of Theorem 4.3, the Gaussian averages near a center, and (B.13) with `C`, `γ` independent of
`Y`, `κ`, `j`. -/
theorem fixedStepV_average_error (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ xj, (∃ j ≤ fixedStepCount η T κ, xj = fixedStepCenter φ η L₀ T Y κ j) →
      ∀ w, w = fixedStepWidth φ L₀ κ → ∀ m c : ℝ, |m - xj| ≤ w / 8 → |κ * c - 1| ≤ 1 / 8 →
      ∀ g H, g = score (pot1 V) (WithLp.toLp 2 fun _ => m, c • 1) 0 →
        H = meanHess (pot1 V) (WithLp.toLp 2 fun _ => m, c • 1) 0 0 →
        |H - κ| ≤ 2 * κ * Real.exp (-(9 * w ^ 2 / (128 * c))) ∧
        |g + deriv V xj + κ * (m - xj)| ≤
          κ * √(2 * c / Real.pi) * Real.exp (-(9 * w ^ 2 / (128 * c))) ∧
        |H - κ| + |g + deriv V xj + κ * (m - xj)| ≤ C * κ * Real.exp (-(γ * κ ^ 3)) := by
  obtain ⟨γ, hγ, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨3, γ, by norm_num, hγ, Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl _ ⟨j, hj, rfl⟩ _ rfl m c hm hu g H' hg hH
  have G := H κ hκ
  have P := G.pot
  have hκ1 : 1 ≤ κ := by linarith [G.two_le]
  have hκ0 : 0 < κ := by linarith
  have hc : 0 < c := pos_of_mul_pos_right (by linarith [(abs_le.1 hu).1] : 0 < κ * c) hκ0.le
  have h1 := mean_h_exp P hκ1 G.w_pos hj hm hc
  have h2 := mean_v'_exp P hκ1 G.w_pos hj hm hc
  have hHe : H' = ∫ z, iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ) (m + √c * z) ∂gaussianReal 0 1 := by
    rw [hH]
    change meanHess _ (par m c) 0 0 = _
    rw [meanHess_par P.d1 P.d2 P.smooth_h.continuous m hc.le]; simp
  have hge : g = -∫ z, deriv (fixedStepV φ η L₀ T Y κ) (m + √c * z) ∂gaussianReal 0 1 := by
    rw [hg]
    change score _ (par m c) 0 = _
    rw [score_par P.d1 P.continuous_v' m hc.le]; rfl
  rw [← hHe] at h1
  have h2' : |g + deriv (fixedStepV φ η L₀ T Y κ) (fixedStepCenter φ η L₀ T Y κ j) +
      κ * (m - fixedStepCenter φ η L₀ T Y κ j)| ≤
      κ * √(2 * c / Real.pi) * Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) := by
    rw [← abs_neg, hge]
    convert h2 using 2
    ring
  refine ⟨h1, h2', ?_⟩
  have hs : √(2 * c / Real.pi) ≤ 1 := Real.sqrt_le_one.2 (by
    rw [div_le_one Real.pi_pos]
    nlinarith [Real.two_le_pi, (abs_le.1 hu).2, G.two_le])
  have hE := G.tail c hc hu
  have e1 := mul_le_mul_of_nonneg_left hE hκ0.le
  have e2 : κ * √(2 * c / Real.pi) * Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) ≤
      κ * Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hκ0.le hs) (Real.exp_pos _).le
  linarith

/-- (B.14) and (B.15): `|κ c_j - 1| ≤ C e^{-γκ³}` and `|m_j - x_j| + |κ c_j - 1| ≤ C_η κ³ e^{-γκ³}` for
`0 ≤ j ≤ N_κ` and both updates, so that the neighborhood assumptions hold along the iteration. -/
theorem fixedStepV_shadow (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ Cη κ₀ : ℝ, 0 < Cη ∧ 1 < κ₀ ∧
      ∀ κ, κ₀ ≤ κ → ∀ (u : Update), ∀ j ≤ fixedStepCount η T κ, ∀ m c : ℝ,
        m = ((exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)).1 0 →
        c = ((exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)).2 0 0 →
        |κ * c - 1| ≤ C * Real.exp (-(γ * κ ^ 3)) ∧
        |m - fixedStepCenter φ η L₀ T Y κ j| + |κ * c - 1| ≤ Cη * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) ∧
        |m - fixedStepCenter φ η L₀ T Y κ j| ≤ fixedStepWidth φ L₀ κ / 8 ∧ |κ * c - 1| ≤ 1 / 8 := by
  obtain ⟨γ, hγ, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨8, γ, by norm_num, hγ, Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY (20 * Y / η + 10) (by positivity)
  refine ⟨20 * Y / η + 10, κ₀, by positivity, hκ₀, fun κ hκ u j hj m c hm hc => ?_⟩
  have G := H κ hκ
  obtain ⟨m', c', -, he, hm', hu'⟩ := shadow_good hη hη' G u hj
  obtain rfl : m = m' := by rw [hm]; exact congrFun (congrArg (fun a => a.1.ofLp) he) 0
  obtain rfl : c = c' := by
    rw [hc]; exact (congrFun (congrFun (congrArg Prod.snd he) 0) 0).trans (by simp [par])
  have s1 := G.small
  have s2 := G.small'
  have hκ3 : 1 ≤ κ ^ 3 := one_le_pow₀ (by linarith)
  have hE0 := Real.exp_pos (-(γ * κ ^ 3))
  have hEκ := le_mul_of_one_le_left hE0.le hκ3
  have hYE : 0 ≤ 20 * Y / η * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) := by positivity
  exact ⟨hu', by linarith, by linarith, by linarith⟩

/-- (B.16), and the comparison of the gaps on the line `c = κ⁻¹`: `|V_κ'(x)| ≤ |x| + J_κ (N_κ + 1)`,
`J_κ (N_κ + 1) ≤ x₀`, `g(0, κ⁻¹) = 0`, `Δ(x_j, κ⁻¹) = Δ(0, κ⁻¹) - ∫₀^{x_j} g(u, κ⁻¹) du`
`≥ Δ(0, κ⁻¹) + x_j² / 2 ≥ Δ(0, κ⁻¹) + (9/32) x₀²`, the upper bounds for `Δ(x₀, κ⁻¹)`, and
`Δ(x_j, κ⁻¹) ≥ (9/64) Δ(x₀, κ⁻¹)`. -/
theorem fixedStepV_gap (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ x, x = fixedStepCenter φ η L₀ T Y κ →
      ∀ K, K = fixedStepMass φ L₀ κ * (fixedStepCount η T κ + 1) →
      ∀ p : ℝ → Param 1, (∀ m, p m = (WithLp.toLp 2 fun _ => m, κ⁻¹ • 1)) →
      ∀ opt, IsOptimal (pot1 V) opt →
        (∀ y, |deriv V y| ≤ |y| + K) ∧ K ≤ x 0 ∧ score (pot1 V) (p 0) 0 = 0 ∧
        (∀ j ≤ fixedStepCount η T κ,
          gap (pot1 V) opt (p (x j)) =
            gap (pot1 V) opt (p 0) - ∫ u in (0 : ℝ)..x j, score (pot1 V) (p u) 0 ∧
          gap (pot1 V) opt (p 0) + x j ^ 2 / 2 ≤ gap (pot1 V) opt (p (x j)) ∧
          gap (pot1 V) opt (p 0) + 9 / 32 * x 0 ^ 2 ≤ gap (pot1 V) opt (p 0) + x j ^ 2 / 2 ∧
          9 / 64 * gap (pot1 V) opt (p (x 0)) ≤ gap (pot1 V) opt (p (x j))) ∧
        gap (pot1 V) opt (p (x 0)) ≤
          gap (pot1 V) opt (p 0) + x 0 ^ 2 / 2 + (K + √(2 / (Real.pi * κ))) * x 0 ∧
        gap (pot1 V) opt (p 0) + x 0 ^ 2 / 2 + (K + √(2 / (Real.pi * κ))) * x 0 ≤
          gap (pot1 V) opt (p 0) + 2 * x 0 ^ 2 := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl x hx _ rfl p hp opt ho
  have G := H κ hκ
  have P := G.pot
  have hκ1 : 1 ≤ κ := by linarith [G.two_le]
  have hκ0 : 0 < κ := by linarith
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ0
  have hx0 : x 0 = Y * κ ^ 4 / η := by rw [hx, fixedStepCenter]
  have h2x := G.two_le_start
  have htot := G.total
  have hlo := G.lo
  rw [← hx0] at h2x htot hlo
  rw [← hx] at hlo
  have hp' (m : ℝ) : p m = par m κ⁻¹ := hp m
  have hs (m : ℝ) : score (pot1 (fixedStepV φ η L₀ T Y κ)) (p m) 0 =
      -∫ z, deriv (fixedStepV φ η L₀ T Y κ) (m + √κ⁻¹ * z) ∂gaussianReal 0 1 := by
    rw [hp', score_par P.d1 P.continuous_v' m hκi.le]; rfl
  obtain ⟨C, hC⟩ := objective_eq_energy (P.normalized hκ1)
  have hg (m : ℝ) : gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p m) =
      energy (pot1 (fixedStepV φ η L₀ T Y κ)) (par m κ⁻¹) + C - objective (pot1 (fixedStepV φ η L₀ T Y κ)) opt := by
    rw [gap, hp', hC _ (posDef_smul_one hκi)]
  have hg0 : 0 ≤ gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p 0) :=
    sub_nonneg.2 (ho.le _ (by rw [hp']; exact posDef_smul_one hκi))
  have hgr := deriv_grow (η := η) (T := T) (Y := Y) hφ hκ1 G.w_pos
  have hup := energy_upper' P hκ1 hκi hgr (X := x 0) (by linarith)
  have e1 : 2 * κ⁻¹ / Real.pi = 2 / (Real.pi * κ) := by field_simp
  rw [e1] at hup
  have hs1 : √(2 / (Real.pi * κ)) ≤ 1 := Real.sqrt_le_one.2 (by
    rw [div_le_one (by positivity)]; nlinarith [Real.two_le_pi])
  have hup' : gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p (x 0)) ≤
      gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p 0) + x 0 ^ 2 / 2 +
        (fixedStepMass φ L₀ κ * (fixedStepCount η T κ + 1) + √(2 / (Real.pi * κ))) * x 0 := by
    rw [hg, hg]; linarith
  have h2 : gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p 0) + x 0 ^ 2 / 2 +
        (fixedStepMass φ L₀ κ * (fixedStepCount η T κ + 1) + √(2 / (Real.pi * κ))) * x 0 ≤
      gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p 0) + 2 * x 0 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add htot (hs1.trans (by linarith : 1 ≤ x 0 / 2)))
      (by linarith : 0 ≤ x 0)]
  refine ⟨hgr, htot, by rw [hs, mean_v'_zero P, neg_zero], fun j hj => ?_, hup', h2⟩
  have hxj := hlo j hj
  have h3 : gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p 0) + x j ^ 2 / 2 ≤
      gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (p (x j)) := by
    rw [hg, hg]; linarith [energy_lower' P hκ1 hκi (x j)]
  have h4 : 9 / 32 * x 0 ^ 2 ≤ x j ^ 2 / 2 := by nlinarith
  refine ⟨?_, h3, by linarith, by linarith⟩
  simp only [hs, intervalIntegral.integral_neg, sub_neg_eq_add]
  rw [hg, hg, energy_ftc P hκ1 hκi (x j)]
  ring

/-- `V_κ` is even, for all parameters. -/
theorem fixedStepV_even (hφ : ∀ u, φ (-u) = φ u) (η L₀ T Y κ x : ℝ) :
    fixedStepV φ η L₀ T Y κ (-x) = fixedStepV φ η L₀ T Y κ x :=
  HessianExampleAux.prim_even (HessianExampleAux.prim_odd fun y =>
    congrArg (fun s => 1 + (κ - 1) * s) (S_even hφ y)) x

/-- The regions of `V_κ` for large `κ`: the bumps of radius `w_κ` around `± x_j` have disjoint supports,
`V_κ'' = 1` between them, in particular at `0`, and `V_κ'' = κ` for `|x - x_j| ≤ w_κ / 2`; both extreme
curvatures are attained. -/
theorem fixedStepV_regions (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ N, N = fixedStepCount η T κ →
      ∀ x, x = fixedStepCenter φ η L₀ T Y κ → ∀ w, w = fixedStepWidth φ L₀ κ →
        (∀ i j, i < j → j ≤ N → 2 * w < x i - x j) ∧ (∀ j ≤ N, w < x j) ∧
        (∀ y, (∀ j ≤ N, w ≤ |y - x j| ∧ w ≤ |y + x j|) → iteratedDeriv 2 V y = 1) ∧
        iteratedDeriv 2 V 0 = 1 ∧ (∀ j ≤ N, ∀ y, |y - x j| ≤ w / 2 → iteratedDeriv 2 V y = κ) := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl _ rfl x rfl _ rfl
  have G := H κ hκ
  have hY0 := G.Y_pos
  have hw := G.w_pos
  have hκ2 := G.two_le
  have hstep : 2 * fixedStepWidth φ L₀ κ < 3 * Y / 4 * κ ^ 2 := by
    have := G.w_le
    nlinarith [mul_pos hY0 (by linarith : 0 < κ)]
  refine ⟨fun i j hij => ?_, fun j hj => ?_, fun y hy => ?_, G.pot.h0, fun j hj y hy => G.pot.near j hj y hy⟩
  · induction j, hij using Nat.le_induction with
    | base => exact fun hj => hstep.trans_le (G.sep i hj)
    | succ j hij ih =>
      intro hj
      linarith [ih (by omega), G.sep j hj]
  · have h1 : 3 / 4 * (Y * κ) ≤ 3 / 4 * (Y * κ ^ 4 / η) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [le_div_iff₀ hη]
      have : κ * η ≤ κ ^ 4 := (mul_le_of_le_one_right (by linarith) (by linarith)).trans
        (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    linarith [G.lo j hj, G.w_le, mul_pos hY0 (by linarith : 0 < κ)]
  · rw [(fixedStepV_spec hφ η L₀ T Y κ).2.2.2, Finset.sum_eq_zero fun j hj => ?_, mul_zero, add_zero]
    obtain ⟨h1, h2⟩ := hy j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [hφ.zero _ (by rwa [abs_div, abs_of_pos hw, one_le_div hw]),
      hφ.zero _ (by rwa [abs_div, abs_of_pos hw, one_le_div hw]), add_zero]

/-- The lower bounds for the centers that open the proof of Theorem 4.3, with `C` depending on `φ`, `L₀`
only: `x_j ≥ (1 - j η / κ²) x₀ - (η J_κ / κ²) ∑_{i<j} (N_κ - i + 1/2) ≥ (1 - T) x₀ - C T² κ⁴ / η`. -/
theorem fixedStepV_center_lower (hφ : IsFixedStepBump φ) (hL : 0 < L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ η, 0 < η → η ≤ 1 / 2 → ∀ T, 0 < T → T ≤ 1 / 8 →
      ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ N, N = fixedStepCount η T κ → ∀ x, x = fixedStepCenter φ η L₀ T Y κ → ∀ j ≤ N,
        (1 - j * η / κ ^ 2) * x 0 - η * fixedStepMass φ L₀ κ / κ ^ 2 *
          ∑ i ∈ Finset.range j, ((N : ℝ) - i + 1 / 2) ≤ x j ∧
        (1 - T) * x 0 - C * (T ^ 2 * κ ^ 4 / η) ≤
          (1 - j * η / κ ^ 2) * x 0 - η * fixedStepMass φ L₀ κ / κ ^ 2 *
            ∑ i ∈ Finset.range j, ((N : ℝ) - i + 1 / 2) := by
  have hb := FixedStepExampleAux.bump hφ
  obtain ⟨A, hA⟩ : ∃ A, A = (⨆ u, |deriv φ u|) / L₀ * ∫ u, φ u := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]; exact mul_nonneg (div_pos hb.A_pos hL).le (by linarith [hb.b_nonneg])
  refine ⟨3 / 2 * A + 1, by positivity, fun η hη hη' T hT hT' => ?_⟩
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl x rfl j hj
  have G := H κ hκ
  have hκ1 : 1 ≤ κ := by linarith [G.two_le]
  have hκ0 : 0 < κ := by linarith
  have hx0 : fixedStepCenter φ η L₀ T Y κ 0 = Y * κ ^ 4 / η := by rw [fixedStepCenter]
  have hx0' : 0 ≤ Y * κ ^ 4 / η := by linarith [G.two_le_start]
  have hJ : fixedStepMass φ L₀ κ = (κ - 1) ^ 2 * A := by rw [fixedStepMass, fixedStepWidth, hA]; ring
  have hJ0 : 0 ≤ fixedStepMass φ L₀ κ := by rw [hJ]; positivity
  have hJ1 : fixedStepMass φ L₀ κ ≤ κ ^ 2 * A := by
    rw [hJ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hA0
  constructor
  · induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_left (G.hi j (by omega)) (by positivity : 0 ≤ η / κ ^ 2)
      rw [← hx0] at h2
      have h3 : fixedStepCenter φ η L₀ T Y κ (j + 1) = fixedStepCenter φ η L₀ T Y κ j - η / κ ^ 2 *
          (fixedStepCenter φ η L₀ T Y κ j +
            fixedStepMass φ L₀ κ * (fixedStepCount η T κ - j + 1 / 2)) := by rw [fixedStepCenter]
      rw [Finset.sum_range_succ, h3]
      push_cast
      have e1 : (1 - ((j : ℝ) + 1) * η / κ ^ 2) * fixedStepCenter φ η L₀ T Y κ 0 =
        (1 - j * η / κ ^ 2) * fixedStepCenter φ η L₀ T Y κ 0 -
          η / κ ^ 2 * fixedStepCenter φ η L₀ T Y κ 0 := by ring
      have e2 (s t : ℝ) : η * fixedStepMass φ L₀ κ / κ ^ 2 * (s + t) =
        η * fixedStepMass φ L₀ κ / κ ^ 2 * s + η / κ ^ 2 * (fixedStepMass φ L₀ κ * t) := by ring
      rw [e1, e2, mul_add (η / κ ^ 2)]
      linarith
  · have hN : (fixedStepCount η T κ : ℝ) ≤ T * κ ^ 2 / η := Nat.floor_le (by positivity)
    have hjN : (j : ℝ) ≤ fixedStepCount η T κ := by exact_mod_cast hj
    have h1 : j * η / κ ^ 2 ≤ T := by
      rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hη]; exact hjN.trans hN
    have h2 : ∑ i ∈ Finset.range j, ((fixedStepCount η T κ : ℝ) - i + 1 / 2) ≤
        3 / 2 * (T * κ ^ 2 / η) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp; positivity
      have hN1 : (1 : ℝ) ≤ fixedStepCount η T κ := by exact_mod_cast hj0.trans_le hj
      refine (Finset.sum_le_card_nsmul _ _ ((fixedStepCount η T κ : ℝ) + 1 / 2) fun i _ => ?_).trans ?_
      · linarith [Nat.cast_nonneg (α := ℝ) i]
      · rw [Finset.card_range, nsmul_eq_mul]
        nlinarith [mul_le_mul hN hN (by positivity) (by positivity)]
    have h3 : η * fixedStepMass φ L₀ κ / κ ^ 2 * ∑ i ∈ Finset.range j, ((fixedStepCount η T κ : ℝ) - i + 1 / 2) ≤
        η * (κ ^ 2 * A) / κ ^ 2 * (3 / 2 * (T * κ ^ 2 / η) ^ 2) := by
      refine mul_le_mul ?_ h2 (Finset.sum_nonneg fun i hi => ?_) (by positivity)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ1 hη.le) (by positivity)
      · have : (i : ℝ) ≤ j := by exact_mod_cast (Finset.mem_range.1 hi).le
        linarith
    have e : η * (κ ^ 2 * A) / κ ^ 2 * (3 / 2 * (T * κ ^ 2 / η) ^ 2) = 3 / 2 * A * (T ^ 2 * κ ^ 4 / η) := by
      field_simp
    have h4 : 0 ≤ T ^ 2 * κ ^ 4 / η := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 (hx0 ▸ hx0' : 0 ≤ fixedStepCenter φ η L₀ T Y κ 0)
    rw [e] at h3
    linarith

/-- One step of either update from any state in the neighborhood of the `j`-th center: the covariance
contraction and the mean recursion, with remainders `C Δt e^{-γκ³}` and `Δt = η / κ`. -/
theorem fixedStepV_step (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ x, x = fixedStepCenter φ η L₀ T Y κ →
      ∀ (u : Update), ∀ j ≤ fixedStepCount η T κ, ∀ m c : ℝ,
        |m - x j| ≤ fixedStepWidth φ L₀ κ / 8 → |κ * c - 1| ≤ 1 / 8 →
      ∀ a, a = exactUpdate u (pot1 V) (η / κ) (WithLp.toLp 2 fun _ => m, c • 1) →
        |κ * a.2 0 0 - 1| ≤
          (1 - η / κ / 2) * |κ * c - 1| + C * (η / κ) * Real.exp (-(γ * κ ^ 3)) ∧
        |a.1 0 - x (j + 1) - ((1 - η / κ * (κ * c)) * (m - x j) -
          η / κ / κ * (κ * c - 1) * deriv V (x j))| ≤ C * (η / κ) * Real.exp (-(γ * κ ^ 3)) := by
  obtain ⟨γ, hγ, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨4, γ, by norm_num, hγ, Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 8 (by norm_num)
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl x rfl u j hj m c hm hu _ rfl
  have G := H κ hκ
  have hκ0 : 0 < κ := by linarith [G.two_le]
  have hc : 0 < c := pos_of_mul_pos_right (by linarith [(abs_le.1 hu).1] : 0 < κ * c) hκ0.le
  have hE0 := Real.exp_pos (-(γ * κ ^ 3))
  have hκ3 : 1 ≤ κ ^ 3 := one_le_pow₀ (by linarith [G.two_le])
  obtain ⟨m₁, c₁, R, -, he, h1, h2, h3⟩ := step_facts G.pot hη hη' G.two_le G.w_pos hE0.le G.tail
    (by nlinarith [G.small, mul_le_mul_of_nonneg_right hκ3 hE0.le]) hj (G.step j hj) hc hm hu u
  change |κ * (exactUpdate u _ _ (par m c)).2 0 0 - 1| ≤ _ ∧ |(exactUpdate u _ _ (par m c)).1 0 - _ - _| ≤ _
  rw [he]
  have e1 : (par m₁ c₁).2 0 0 = c₁ := by simp [par]
  have e2 : (par m₁ c₁).1 0 = m₁ := rfl
  rw [e1, e2, h2, add_sub_cancel_left]
  exact ⟨h1, h3.trans (by have := mul_pos (div_pos hη hκ0) hE0; linarith)⟩

/-- The recursions for the iterates `a_j = (m_j, c_j)` in the proof of Theorem 4.3, `0 ≤ j < N_κ`:
`|κ c_{j+1} - 1| ≤ (1 - Δt/2) |κ c_j - 1| + C Δt e^{-γκ³}`,
`m_{j+1} - x_{j+1} = (1 - Δt κ c_j) (m_j - x_j) - (Δt/κ) (κ c_j - 1) V_κ'(x_j) + O(Δt e^{-γκ³})`,
`|m_{j+1} - x_{j+1}| ≤ (1 - 7Δt/8) |m_j - x_j| + C_Y κ² e^{-γκ³}`, with `Δt = η / κ`. -/
theorem fixedStepV_recursions (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ CY κ₀ : ℝ, 0 < CY ∧ 1 < κ₀ ∧
      ∀ κ, κ₀ ≤ κ → ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ x, x = fixedStepCenter φ η L₀ T Y κ →
      ∀ (u : Update) (a : ℕ → Param 1), (∀ j, a j = (exactUpdate u (pot1 V) (η / κ))^[j]
        (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)) → ∀ j < fixedStepCount η T κ,
        |κ * (a (j + 1)).2 0 0 - 1| ≤
          (1 - η / κ / 2) * |κ * (a j).2 0 0 - 1| + C * (η / κ) * Real.exp (-(γ * κ ^ 3)) ∧
        |(a (j + 1)).1 0 - x (j + 1) - ((1 - η / κ * (κ * (a j).2 0 0)) * ((a j).1 0 - x j) -
          η / κ / κ * (κ * (a j).2 0 0 - 1) * deriv V (x j))| ≤
            C * (η / κ) * Real.exp (-(γ * κ ^ 3)) ∧
        |(a (j + 1)).1 0 - x (j + 1)| ≤
          (1 - 7 * (η / κ) / 8) * |(a j).1 0 - x j| + CY * κ ^ 2 * Real.exp (-(γ * κ ^ 3)) := by
  obtain ⟨γ, hγ, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨4, γ, by norm_num, hγ, Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY (20 * Y / η + 10) (by positivity)
  refine ⟨16 * Y + 1, κ₀, by positivity, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl x rfl u a ha j hj
  have G := H κ hκ
  have hκ2 := G.two_le
  have hκ0 : 0 < κ := by linarith
  have hτ : 0 < η / κ := by positivity
  obtain ⟨m, c, hc, he, hm, hu⟩ := shadow_good hη hη' G u hj.le
  have ha0 : a j = par m c := (ha j).trans he
  have hE0 := Real.exp_pos (-(γ * κ ^ 3))
  have hEκ := le_mul_of_one_le_left hE0.le (one_le_pow₀ (by linarith) : 1 ≤ κ ^ 3)
  have hYE : 0 ≤ 20 * Y / η * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) := by positivity
  have hE8 : 8 * Real.exp (-(γ * κ ^ 3)) ≤ 1 / 8 := by linarith [G.small]
  obtain ⟨m₁, c₁, R, -, he', h1, h2, h3⟩ := step_facts G.pot hη hη' hκ2 G.w_pos hE0.le G.tail
    hE8 hj.le (G.step j hj.le) hc (hm.trans (by linarith [G.small'])) (hu.trans hE8) u
  have ha1 : a (j + 1) = par m₁ c₁ := by
    rw [ha, Function.iterate_succ_apply', ← ha j, ha0, he']
  have e1 (m c : ℝ) : (par m c).2 0 0 = c := by simp [par]
  have e2 (m c : ℝ) : (par m c).1 0 = m := rfl
  simp only [ha0, ha1, e1, e2]
  have h4 := abs_le.1 (G.pot.grow (fixedStepCenter φ η L₀ T Y κ j))
  have h5 := mean_contract hη hη' hκ2 hE8 hu (G := 2 * (Y * κ ^ 4 / η))
    (abs_le.2 ⟨by linarith [G.lo j hj.le, G.two_le_start], by linarith [G.hi j hj.le]⟩) h2 h3
  refine ⟨h1, ?_, h5.trans ?_⟩
  · rw [h2, add_sub_cancel_left]
    exact h3.trans (by have := mul_pos hτ hE0; linarith)
  · have e3 : η / κ / κ * (8 * Real.exp (-(γ * κ ^ 3)) * (2 * (Y * κ ^ 4 / η))) =
        16 * Y * κ ^ 2 * Real.exp (-(γ * κ ^ 3)) := by field_simp; ring
    have h6 : 9 / 8 * (η / κ) ≤ κ ^ 2 := by
      have : η / κ ≤ 1 / 4 := by rw [div_le_iff₀ hκ0]; linarith
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 hE0.le
    rw [e3]
    linarith

/-- `-∂_m g(m, κ⁻¹) = H(m, κ⁻¹) ≥ 1` for every `m`. -/
theorem fixedStepV_score_deriv (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ m : ℝ,
        HasDerivAt (fun s => -score (pot1 V) (WithLp.toLp 2 fun _ => s, κ⁻¹ • 1) 0)
          (meanHess (pot1 V) (WithLp.toLp 2 fun _ => m, κ⁻¹ • 1) 0 0) m ∧
        1 ≤ meanHess (pot1 V) (WithLp.toLp 2 fun _ => m, κ⁻¹ • 1) 0 0 := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl m
  have G := H κ hκ
  have P := G.pot
  have hκi : 0 < κ⁻¹ := inv_pos.2 (by linarith [G.two_le])
  have hs (m : ℝ) : -score (pot1 (fixedStepV φ η L₀ T Y κ)) (par m κ⁻¹) 0 =
      ∫ z, deriv (fixedStepV φ η L₀ T Y κ) (m + √κ⁻¹ * z) ∂gaussianReal 0 1 := by
    rw [score_par P.d1 P.continuous_v' m hκi.le]; exact neg_neg _
  have hH : meanHess (pot1 (fixedStepV φ η L₀ T Y κ)) (par m κ⁻¹) 0 0 =
      ∫ z, iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ) (m + √κ⁻¹ * z) ∂gaussianReal 0 1 := by
    rw [meanHess_par P.d1 P.d2 P.smooth_h.continuous m hκi.le]; simp
  change HasDerivAt (fun s => -score (pot1 (fixedStepV φ η L₀ T Y κ)) (par s κ⁻¹) 0)
    (meanHess (pot1 (fixedStepV φ η L₀ T Y κ)) (par m κ⁻¹) 0 0) m ∧
      1 ≤ meanHess (pot1 (fixedStepV φ η L₀ T Y κ)) (par m κ⁻¹) 0 0
  simp only [hs, hH]
  constructor
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => κ) univ_mem
      (.of_forall fun s => (v'_int P s κ⁻¹).aestronglyMeasurable) (v'_int P m κ⁻¹)
      (P.smooth_h.continuous.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun z s _ => by
        rw [Real.norm_of_nonneg (by linarith [P.lo (s + √κ⁻¹ * z)])]; exact P.hi _)
      (integrable_const _)
      (.of_forall fun z s _ => (P.d2 (s + √κ⁻¹ * z)).comp_add_const s (√κ⁻¹ * z))).2
  · have := (gauss_sandwich P.smooth_h.continuous (m := m) (a₁ := 1) (b₁ := 0) (c₁ := 0) (a₂ := κ)
      (b₂ := 0) (c₂ := 0) hκi.le (fun y => by linarith [P.lo y]) (fun y => by linarith [P.hi y])).1
    linarith

/-- On the neighborhoods `|m - x_j| ≤ w_κ / 8`, `|κ c - 1| ≤ 1/8`: `∂_m ℰ = -g` with
`|∂_m ℰ| ≤ C_η κ⁴`, and `∂_c ℰ = ½ (H - c⁻¹)` with `|∂_c ℰ| ≤ C κ`. -/
theorem fixedStepV_energy_deriv (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ Cη κ₀ : ℝ, 0 < Cη ∧ 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ j ≤ fixedStepCount η T κ, ∀ m c : ℝ,
        |m - fixedStepCenter φ η L₀ T Y κ j| ≤ fixedStepWidth φ L₀ κ / 8 → |κ * c - 1| ≤ 1 / 8 →
      ∀ g H, g = score (pot1 V) (WithLp.toLp 2 fun _ => m, c • 1) 0 →
        H = meanHess (pot1 V) (WithLp.toLp 2 fun _ => m, c • 1) 0 0 →
        HasDerivAt (fun s => objective (pot1 V) (WithLp.toLp 2 fun _ => s, c • 1)) (-g) m ∧
        |-g| ≤ Cη * κ ^ 4 ∧
        HasDerivAt (fun s : ℝ => objective (pot1 V) (WithLp.toLp 2 fun _ => m, s • 1)) ((H - c⁻¹) / 2) c ∧
        |(H - c⁻¹) / 2| ≤ C * κ := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨1, one_pos, Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY 0 le_rfl
  refine ⟨2 * Y / η + Y + 1, κ₀, by positivity, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl j hj m c hm hu _ _ rfl rfl
  have G := H κ hκ
  obtain ⟨hc, h1, h2⟩ := nbhd_bounds G hj hm hu
  obtain ⟨h3, h4⟩ := objective_partial (G.pot.uniformCurvature (by linarith [G.two_le])) m hc
  exact ⟨h3, h1, h4, h2⟩

/-- The comparison of the gaps at `a_j` and `(x_j, κ⁻¹)`, uniformly for `0 ≤ j ≤ N_κ` and both updates:
`|Δ(a_j) - Δ(x_j, κ⁻¹)| ≤ C_η κ⁴ |m_j - x_j| + C |κ c_j - 1| = o(x₀²)` as `κ → ∞`. -/
theorem fixedStepV_gap_error (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀)
    (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ Cη κ₀ : ℝ, 0 < Cη ∧ 1 < κ₀ ∧
      ∀ err : ℝ → Update → ℕ → Param 1 → ℝ, (∀ κ u j opt, err κ u j opt =
        |gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt ((exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
            (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)) -
          gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt
            (WithLp.toLp 2 fun _ => fixedStepCenter φ η L₀ T Y κ j, κ⁻¹ • 1)|) →
      (∀ κ, κ₀ ≤ κ → ∀ u, ∀ j ≤ fixedStepCount η T κ, ∀ opt a,
        a = (exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1) →
        err κ u j opt ≤
          Cη * κ ^ 4 * |a.1 0 - fixedStepCenter φ η L₀ T Y κ j| + C * |κ * a.2 0 0 - 1|) ∧
      ∀ ε, 0 < ε → ∃ κ₁, ∀ κ, κ₁ ≤ κ → ∀ u, ∀ j ≤ fixedStepCount η T κ, ∀ opt,
        err κ u j opt ≤ ε * (Y * κ ^ 4 / η) ^ 2 := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := setup hφ hη hη' hL hT hT'
  refine ⟨1, one_pos, Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY (20 * Y / η + 10) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Y / η + Y + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have key (κ : ℝ) (hκ : κ₀ ≤ κ) (u : Update) (j : ℕ) (hj : j ≤ fixedStepCount η T κ) (opt : Param 1) :
      ∃ m c, (exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1) = par m c ∧
        |m - fixedStepCenter φ η L₀ T Y κ j| ≤ 1 / 8 ∧ |κ * c - 1| ≤ 1 / 8 ∧
        |gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt (par m c) - gap (pot1 (fixedStepV φ η L₀ T Y κ)) opt
          (par (fixedStepCenter φ η L₀ T Y κ j) κ⁻¹)| ≤
          K * κ ^ 4 * |m - fixedStepCenter φ η L₀ T Y κ j| + 1 * |κ * c - 1| := by
    have G := H κ hκ
    have hκ0 : 0 < κ := by linarith [G.two_le]
    obtain ⟨m, c, -, he, hm, hu⟩ := shadow_good hη hη' G u hj
    have hE0 := Real.exp_pos (-(γ * κ ^ 3))
    have hEκ := le_mul_of_one_le_left hE0.le (one_le_pow₀ (by linarith [G.two_le]) : 1 ≤ κ ^ 3)
    have hYE : 0 ≤ 20 * Y / η * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) := by positivity
    have hu8 : |κ * c - 1| ≤ 1 / 8 := by linarith [G.small]
    refine ⟨m, c, he, by linarith [G.small], hu8, ?_⟩
    rw [gap, gap, sub_sub_sub_cancel_right, hK]
    exact objective_near G hj (by linarith [G.small']) hu8
  refine ⟨K, κ₀, hK0, hκ₀, fun err herr => ⟨fun κ hκ u j hj opt a ha => ?_, fun ε hε => ?_⟩⟩
  · obtain ⟨m, c, he, -, -, h1⟩ := key κ hκ u j hj opt
    have e1 : (par m c).2 0 0 = c := by simp [par]
    rw [herr, ha, he, e1]
    exact h1
  · refine ⟨κ₀ + 2 * K * η ^ 2 / (ε * Y ^ 2), fun κ hκ u j hj opt => ?_⟩
    have k1 : 0 ≤ 2 * K * η ^ 2 / (ε * Y ^ 2) := by positivity
    obtain ⟨m, c, he, hm, hu, h1⟩ := key κ (by linarith) u j hj opt
    have hκ1 : 1 ≤ κ := by linarith
    have hκ4 : 1 ≤ κ ^ 4 := one_le_pow₀ hκ1
    have h2 : 2 * K * η ^ 2 ≤ κ ^ 4 * (ε * Y ^ 2) := by
      rw [← div_le_iff₀ (by positivity)]
      linarith [le_self_pow₀ hκ1 (by norm_num : 4 ≠ 0)]
    have hK1 : 1 ≤ K := by rw [hK]; linarith [(by positivity : 0 ≤ 2 * Y / η)]
    rw [herr, he]
    refine h1.trans ?_
    have h3 : K * κ ^ 4 * |m - fixedStepCenter φ η L₀ T Y κ j| ≤ K * κ ^ 4 * (1 / 8) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h4 : 1 ≤ K * κ ^ 4 := one_le_mul_of_one_le_of_one_le hK1 hκ4
    have h5 : 2 * K * κ ^ 4 ≤ ε * (Y * κ ^ 4 / η) ^ 2 := by
      have e : ε * (Y * κ ^ 4 / η) ^ 2 = κ ^ 4 * (ε * Y ^ 2) * κ ^ 4 / η ^ 2 := by field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ κ ^ 4)]
    linarith

namespace FixedStepEstimatesAux

open FixedStepSharpAux FixedStepExampleAux

/-- `∫ φ ≥ 1`, since `φ = 1` on `[-1/2, 1/2]`. -/
theorem one_le_integral {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) : Integrable φ ∧ 1 ≤ ∫ u, φ u := by
  have hi : Integrable φ := hφ.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => hφ.zero x (by
      by_contra h
      exact hx ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], (abs_lt.1 (not_le.1 h)).2.le⟩))
  refine ⟨hi, ?_⟩
  have h1 : ∫ u in Set.Icc (-(1 / 2) : ℝ) (1 / 2), φ u = 1 := by
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Icc fun u hu => hφ.one u (abs_le.2 hu)]
    simp; norm_num
  rw [← h1]
  exact setIntegral_le_integral hi (.of_forall hφ.nonneg)

/-- `C κ³ e^{-γκ³} < min {w_κ / 8, 1 / 8}` for large `κ`, for all constants `C` and `γ > 0`. -/
theorem error_small {φ : ℝ → ℝ} {L₀ : ℝ} (hφ : IsFixedStepBump φ) (hL : 0 < L₀) (C : ℝ) {γ : ℝ}
    (hγ : 0 < γ) : ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      C * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) < min (fixedStepWidth φ L₀ κ / 8) (1 / 8) := by
  have hA := (bump hφ).A_pos
  have h1 : Tendsto (fun x : ℝ => C * (x * Real.exp (-(γ * x)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 γ hγ).const_mul C
  have h2 := h1.comp (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num))
  have hr : 0 < min ((⨆ u, |deriv φ u|) / L₀ / 8) (1 / 8) := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hr))
  refine ⟨max K 2, by simp, fun κ hκ => ?_⟩
  have h3 := hK κ ((le_max_left _ _).trans hκ)
  have h4 : 2 ≤ κ := (le_max_right _ _).trans hκ
  simp only [Function.comp_apply] at h3
  refine lt_of_lt_of_le (by linarith : _ < min ((⨆ u, |deriv φ u|) / L₀ / 8) (1 / 8)) ?_
  refine min_le_min_right _ ?_
  rw [fixedStepWidth, mul_div_assoc]
  have : 0 < (⨆ u, |deriv φ u|) / L₀ := by positivity
  nlinarith

/-- Both updates in the scalar variables, `d = 1`. -/
theorem update_scalar {V : Vec 1 → ℝ} (hV : UniformCurvature V) {τ : ℝ} (hτ : 0 < τ) {a : Param 1}
    (ha : a.2.PosDef) :
    (∀ u, (exactUpdate u V τ a).1 0 = a.1 0 + τ * (a.2 0 0 * score V a 0)) ∧
      (riemUpdate V τ a).2 0 0 = a.2 0 0 * Real.exp (τ * (1 - a.2 0 0 * meanHess V a 0 0)) ∧
      (bregUpdate V τ a).2 0 0 = a.2 0 0 * ((1 + τ) / (1 + τ * (a.2 0 0 * meanHess V a 0 0))) ∧
      0 < a.2 0 0 ∧ 0 ≤ meanHess V a 0 0 := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hc : 0 < a.2 0 0 := ha.diag_pos
  have hH0 : 0 ≤ meanHess V a 0 0 :=
    (Matrix.nonneg_iff_posSemidef.1 (NormalAux.meanHess_nonneg h a)).diag_nonneg
  have e : a = par (a.1 0) (a.2 0 0) := Prod.ext (cst_eq _) (mat_eq _)
  have h1 : riemUpdate V τ a = par (a.1 0 + τ * (a.2 0 0 * score V a 0))
      (a.2 0 0 * Real.exp (τ * (1 - a.2 0 0 * meanHess V a 0 0))) := by
    rw [← riem_par hc.le, ← cst_eq, ← mat_eq, ← e]; rfl
  have h2 : bregUpdate V τ a = par (a.1 0 + τ * (a.2 0 0 * score V a 0))
      (a.2 0 0 * ((1 + τ) / (1 + τ * (a.2 0 0 * meanHess V a 0 0)))) := by
    rw [← breg_par hc hτ.le hH0, ← cst_eq, ← mat_eq, ← e]; rfl
  refine ⟨fun u => ?_, by rw [h1]; simp [par], by rw [h2]; simp [par], hc, hH0⟩
  cases u
  · exact congrFun (congrArg (fun a => a.1.ofLp) h1) 0
  · exact congrFun (congrArg (fun a => a.1.ofLp) h2) 0

/-- `x_j ≤ V_κ'(x_j) ≤ (7/3) x_j`, by (B.12) and `J_κ (N_κ + 1) ≤ x₀ ≤ (4/3) x_j`. -/
theorem center_gradient {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T Y κ γ D : ℝ}
    (G : Good φ η L₀ T Y κ γ D) {j : ℕ} (hj : j ≤ fixedStepCount η T κ) {y : ℝ}
    (hy : y = fixedStepCenter φ η L₀ T Y κ j) :
    0 < y ∧ y ≤ deriv (fixedStepV φ η L₀ T Y κ) y ∧ deriv (fixedStepV φ η L₀ T Y κ) y ≤ 7 / 3 * y := by
  have hκ2 := G.two_le
  have hJ : 0 ≤ fixedStepMass φ L₀ κ :=
    mul_nonneg (mul_nonneg (by linarith) G.w_pos.le) (integral_nonneg hφ.nonneg)
  have hj' : (j : ℝ) ≤ fixedStepCount η T κ := by exact_mod_cast hj
  have b1 := mul_nonneg hJ (show (0 : ℝ) ≤ 2 * fixedStepCount η T κ + 1 - 2 * j by linarith)
  have b2 := (le_abs_self _).trans
    (deriv_grow (η := η) (T := T) (Y := Y) hφ (by linarith) G.w_pos y)
  have h1 := G.lo j hj
  have h2 := G.pot.center j hj
  have h3 := G.two_le_start
  rw [← hy] at h1 h2
  rw [abs_of_nonneg (by linarith)] at b2
  exact ⟨by linarith, by rw [h2]; linarith, by linarith [G.total]⟩

/-- Along the iteration the averaged gradient stays comparable to the mean. -/
theorem iterate_gradient {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T Y κ γ : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (G : Good φ η L₀ T Y κ γ (20 * Y / η + 10)) (u : Update) {j : ℕ}
    (hj : j ≤ fixedStepCount η T κ) : ∃ m c g : ℝ, 0 < c ∧ 0 < m ∧
      (exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j] (par (Y * κ ^ 4 / η) κ⁻¹) = par m c ∧
      |κ * c - 1| ≤ 1 / 8 ∧ score (pot1 (fixedStepV φ η L₀ T Y κ)) (par m c) 0 = -g ∧
      9 / 10 * m ≤ g ∧ g ≤ 5 / 2 * m := by
  obtain ⟨m, c, hc0, he, hm, hu⟩ := shadow_good hη hη' G u hj
  obtain ⟨y, hy⟩ : ∃ y, y = fixedStepCenter φ η L₀ T Y κ j := ⟨_, rfl⟩
  obtain ⟨hy0, hy1, hy2⟩ := center_gradient hφ G hj hy
  have hY0 := G.Y_pos
  have hκ2 := G.two_le
  have hκ0 : 0 < κ := by linarith
  have hlo := G.lo j hj
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(γ * κ ^ 3)) := ⟨_, rfl⟩
  have s1 := G.small
  have s2 := G.small'
  have ht := G.tail c hc0
  rw [← hE] at hm hu s1 s2 ht
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hEκ : κ * E ≤ κ ^ 3 * E :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) hE0.le
  have hE1 : E ≤ κ * E := le_mul_of_one_le_left hE0.le (by linarith)
  have hYE : 0 ≤ 20 * Y / η * κ ^ 3 * E := by positivity
  have hu8 : |κ * c - 1| ≤ 1 / 8 := by linarith
  have hYκ : 6 * (Y * κ ^ 2) ≤ y := by
    have h1 : 8 * (Y * κ ^ 2) ≤ Y * κ ^ 4 / η := by
      rw [le_div_iff₀ hη]
      have h2 : 8 * η ≤ κ ^ 2 := by nlinarith
      calc _ = Y * κ ^ 2 * (8 * η) := by ring
        _ ≤ Y * κ ^ 2 * κ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    rw [hy]; linarith
  have hYκ' : 2 * (Y * κ) ≤ Y * κ ^ 2 := by
    calc _ = Y * κ * 2 := by ring
      _ ≤ Y * κ * κ := mul_le_mul_of_nonneg_left hκ2 (by positivity)
      _ = _ := by ring
  have hw := G.w_le
  have hI := mean_v'_exp G.pot (by linarith) G.w_pos hj (m := m) (c := c) (by linarith) hc0
  rw [← hy] at hI hm
  have hs : √(2 * c / Real.pi) ≤ 1 := Real.sqrt_le_one.2 (by
    rw [div_le_one Real.pi_pos]
    nlinarith [Real.two_le_pi, (abs_le.1 hu8).2])
  have hR : κ * √(2 * c / Real.pi) * Real.exp (-(9 * fixedStepWidth φ L₀ κ ^ 2 / (128 * c))) ≤
      κ * E := mul_le_mul (mul_le_of_le_one_right hκ0.le hs) (ht hu8) (Real.exp_pos _).le hκ0.le
  have hm1 : |m - y| ≤ Y * κ / 32 := by linarith
  have hm2 : |κ * (m - y)| ≤ Y * κ ^ 2 / 32 := by
    rw [abs_mul, abs_of_pos hκ0]
    exact (mul_le_mul_of_nonneg_left hm1 hκ0.le).trans_eq (by ring)
  have hI' := abs_le.1 (hI.trans hR)
  have hm1' := abs_le.1 hm1
  have hm2' := abs_le.1 hm2
  refine ⟨m, c, ∫ z, deriv (fixedStepV φ η L₀ T Y κ) (m + √c * z) ∂gaussianReal 0 1, hc0, by linarith, he, hu8, ?_, ?_, ?_⟩
  · rw [score_par G.pot.d1 G.pot.continuous_v' m hc0.le]; rfl
  · linarith
  · linarith

end FixedStepEstimatesAux

/-- The profile `φ` of Appendix B.4 exists: `fixedStepBump` is an even function in `C_c^∞(ℝ)` with
`0 ≤ φ ≤ 1`, `φ = 1` on `|u| ≤ 1/2` and `φ = 0` on `|u| ≥ 1`. -/
theorem fixedStepBump_spec : IsFixedStepBump fixedStepBump ∧ HasCompactSupport fixedStepBump :=
  ⟨FixedStepExampleAux.isBump,
    (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).hasCompactSupport⟩

/-- Proof of Theorem 4.3, the scalar recursions at a state `a = (m, c)` in dimension one, with `g`, `H`
the Gaussian averages at `a`: `m₊ = m + Δt c g` for both updates, `κ c₊ = κ c exp (Δt [1 - c H])` for the
Riemannian update, `κ c₊ = (1 + Δt) κ c / (1 + Δt c H)` for the Bregman update, and both right-hand
sides equal one when `κ c = 1` and `H = κ`. -/
theorem cov_update_scalar {V : Vec 1 → ℝ} (hV : UniformCurvature V) {τ : ℝ} (hτ : 0 < τ) {a : Param 1}
    (ha : a.2.PosDef) {m c g H : ℝ} (hm : m = a.1 0) (hc : c = a.2 0 0) (hg : g = score V a 0)
    (hH : H = meanHess V a 0 0) (κ : ℝ) :
    (riemUpdate V τ a).1 0 = m + τ * c * g ∧ (bregUpdate V τ a).1 0 = m + τ * c * g ∧
      κ * (riemUpdate V τ a).2 0 0 = κ * c * Real.exp (τ * (1 - c * H)) ∧
      κ * (bregUpdate V τ a).2 0 0 = (1 + τ) * (κ * c) / (1 + τ * (c * H)) ∧
      (κ * c = 1 → H = κ → κ * c * Real.exp (τ * (1 - c * H)) = 1 ∧
        (1 + τ) * (κ * c) / (1 + τ * (c * H)) = 1) := by
  obtain ⟨h1, h2, h3, -, -⟩ := FixedStepEstimatesAux.update_scalar hV hτ ha
  subst hm hc hg hH
  refine ⟨(h1 .riemannian).trans (by ring), (h1 .bregman).trans (by ring), by rw [h2]; ring,
    by rw [h3]; ring, fun e1 e2 => ?_⟩
  have e3 : a.2 0 0 * meanHess V a 0 0 = 1 := by rw [e2, mul_comm]; exact e1
  rw [e1, e3]
  exact ⟨by simp, by rw [mul_one, mul_one, div_self (by positivity)]⟩

/-- The scales of the construction in Appendix B.4: `0 < ‖φ'‖_∞ < ∞`, `φ` is integrable, and
`w_κ = Θ(κ)`, `J_κ = Θ(κ²)` with constants depending on `φ` and `L₀` only. -/
theorem fixedStep_scales {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {L₀ : ℝ} (hL : 0 < L₀) :
    0 < (⨆ u, |deriv φ u|) ∧ (∀ u, |deriv φ u| ≤ ⨆ u, |deriv φ u|) ∧ Integrable φ ∧
      ∃ c : ℝ, 1 ≤ c ∧ ∀ κ : ℝ, 2 ≤ κ →
        Comparable c (fixedStepWidth φ L₀ κ) κ ∧ Comparable c (fixedStepMass φ L₀ κ) (κ ^ 2) := by
  have hb := FixedStepExampleAux.bump hφ
  obtain ⟨hi, hI⟩ := FixedStepEstimatesAux.one_le_integral hφ
  refine ⟨hb.A_pos, hb.deriv_le, hi, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (⨆ u, |deriv φ u|) / L₀ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos hb.A_pos hL
  have hJ (κ : ℝ) : fixedStepMass φ L₀ κ = (κ - 1) ^ 2 * (a * ∫ u, φ u) := by
    rw [fixedStepMass, fixedStepWidth, ha]; ring
  have hw (κ : ℝ) : fixedStepWidth φ L₀ κ = (κ - 1) * a := by rw [fixedStepWidth, ha, mul_div_assoc]
  obtain ⟨I, hI'⟩ : ∃ I, I = ∫ u, φ u := ⟨_, rfl⟩
  rw [← hI'] at hI
  simp only [← hI'] at hJ
  have haI : a ≤ a * I := le_mul_of_one_le_right ha0.le hI
  have h4 : 0 < 4 / a := by positivity
  have hc4 : 4 ≤ (1 + 4 / a + a * I) * a := by
    have : 4 / a * a = 4 := div_mul_cancel₀ _ ha0.ne'
    nlinarith [mul_pos (ha0.trans_le haI) ha0]
  refine ⟨1 + 4 / a + a * I, by linarith, fun κ hκ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 4 / a + a * I := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  have hca : a * I ≤ c := by linarith
  rw [← hc] at hc4 ⊢
  have h2 : κ ^ 2 ≤ 4 * (κ - 1) ^ 2 := by nlinarith
  refine ⟨⟨(div_le_iff₀ hc0).2 ?_, ?_⟩, ⟨(div_le_iff₀ hc0).2 ?_, ?_⟩⟩
  · rw [hw]; nlinarith
  · rw [hw]; nlinarith
  · rw [hJ]
    have h3 : 4 ≤ a * I * c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (κ - 1))]
  · rw [hJ, mul_comm]
    exact mul_le_mul hca (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) hc0.le

/-- Proof of Theorem 4.3: `|V_κ'''(x)| ≤ (κ - 1) ‖φ'‖_∞ / w_κ = L₀` for all `x` and large `κ`. -/
theorem fixedStepV_third {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      (∀ x, |iteratedDeriv 3 (fixedStepV φ η L₀ T Y κ) x| ≤
        (κ - 1) * (⨆ u, |deriv φ u|) / fixedStepWidth φ L₀ κ) ∧
      (κ - 1) * (⨆ u, |deriv φ u|) / fixedStepWidth φ L₀ κ = L₀ := by
  obtain ⟨Y₀, hY₀, H⟩ := fixedStepV_sharp hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  have h1 : κ - 1 ≠ 0 := by linarith
  have h2 := (FixedStepExampleAux.bump hφ).A_pos
  have e : (κ - 1) * (⨆ u, |deriv φ u|) / fixedStepWidth φ L₀ κ = L₀ := by
    rw [fixedStepWidth]; field_simp
  exact ⟨fun x => ((H κ hκ).third x).trans_eq e.symm, e⟩

/-- Proof of Theorem 4.3, the bound that closes the first-exit argument: with `C_η` and `γ` as in (B.15),
`|m_j - x_j| + |κ c_j - 1| ≤ C_η κ³ e^{-γκ³} < min {w_κ / 8, 1 / 8}` for `0 ≤ j ≤ N_κ`, both updates and
large `κ`. -/
theorem fixedStepV_shadow_lt {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ Cη κ₀ : ℝ, 0 < Cη ∧ 1 < κ₀ ∧
      ∀ κ, κ₀ ≤ κ → ∀ (u : Update), ∀ j ≤ fixedStepCount η T κ, ∀ m c : ℝ,
        m = ((exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)).1 0 →
        c = ((exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)).2 0 0 →
        |m - fixedStepCenter φ η L₀ T Y κ j| + |κ * c - 1| ≤ Cη * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) ∧
        Cη * κ ^ 3 * Real.exp (-(γ * κ ^ 3)) < min (fixedStepWidth φ L₀ κ / 8) (1 / 8) := by
  obtain ⟨_, γ, -, hγ, Y₀, hY₀, H⟩ := fixedStepV_shadow hφ hη hη' hL hT hT'
  refine ⟨γ, hγ, Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨Cη, κ₀, hC, hκ₀, H⟩ := H Y hY
  obtain ⟨κ₁, -, H'⟩ := FixedStepEstimatesAux.error_small hφ hL Cη hγ
  exact ⟨Cη, max κ₀ κ₁, hC, hκ₀.trans_le (le_max_left _ _), fun κ hκ u j hj m c hm hc =>
    ⟨(H κ ((le_max_left _ _).trans hκ) u j hj m c hm hc).2.1, H' κ ((le_max_right _ _).trans hκ)⟩⟩

/-- The remark after Theorem 4.3: the gradient stays of the order of the mean, and the relative
displacement of the mean per iteration is of order `η / κ²`, with absolute constants. For the centers,
`x_j ≤ V_κ'(x_j) ≤ (7/3) x_j` and `η / κ² ≤ (x_j - x_{j+1}) / x_j ≤ (7/3) η / κ²`; for the iterates
`a_j = (m_j, c_j)` of both updates, `m_j / 2 ≤ -g(a_j) ≤ 3 m_j` and
`η / (2 κ²) ≤ (m_j - m_{j+1}) / m_j ≤ 3 η / κ²`. -/
theorem fixedStepV_relative_step {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ N, N = fixedStepCount η T κ →
      ∀ x, x = fixedStepCenter φ η L₀ T Y κ →
        (∀ j ≤ N, x j ≤ deriv V (x j) ∧ deriv V (x j) ≤ 7 / 3 * x j) ∧
        (∀ j < N, η / κ ^ 2 ≤ (x j - x (j + 1)) / x j ∧
          (x j - x (j + 1)) / x j ≤ 7 / 3 * (η / κ ^ 2)) ∧
        ∀ (u : Update) (a : ℕ → Param 1), (∀ j, a j = (exactUpdate u (pot1 V) (η / κ))^[j]
          (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1)) → ∀ j ≤ N,
          1 / 2 * (a j).1 0 ≤ -score (pot1 V) (a j) 0 ∧ -score (pot1 V) (a j) 0 ≤ 3 * (a j).1 0 ∧
          1 / 2 * (η / κ ^ 2) ≤ ((a j).1 0 - (a (j + 1)).1 0) / (a j).1 0 ∧
          ((a j).1 0 - (a (j + 1)).1 0) / (a j).1 0 ≤ 3 * (η / κ ^ 2) := by
  obtain ⟨γ, -, Y₀, hY₀, H⟩ := FixedStepEstimatesAux.setup hφ hη hη' hL hT hT'
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY (20 * Y / η + 10) (by positivity)
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  rintro _ rfl _ rfl x hx
  have G := H κ hκ
  have hκ2 := G.two_le
  have hκ0 : 0 < κ := by linarith
  have hθ : 0 < η / κ ^ 2 := by positivity
  have hc (j : ℕ) (hj : j ≤ fixedStepCount η T κ) :=
    FixedStepEstimatesAux.center_gradient hφ G hj (congrFun hx j)
  refine ⟨fun j hj => (hc j hj).2, fun j hj => ?_, fun u a ha j hj => ?_⟩
  · obtain ⟨hxj, h1, h2⟩ := hc j hj.le
    have hst := G.step j hj.le
    rw [← hx] at hst
    have e : (x j - x (j + 1)) / x j =
        η / κ ^ 2 * (deriv (fixedStepV φ η L₀ T Y κ) (x j) / x j) := by rw [hst]; ring
    rw [e, mul_comm (7 / 3 : ℝ)]
    exact ⟨le_mul_of_one_le_right hθ.le ((one_le_div hxj).2 h1),
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hxj).2 h2) hθ.le⟩
  · obtain ⟨m, c, g, hc0, hm, he, hu, hg, g1, g2⟩ :=
      FixedStepEstimatesAux.iterate_gradient hφ hη hη' G u hj
    have ha0 : a j = FixedStepSharpAux.par m c := (ha j).trans he
    have h1 := (FixedStepEstimatesAux.update_scalar (G.pot.uniformCurvature (by linarith))
      (by positivity : 0 < η / κ) (a := a j)
      (by rw [ha0]; exact FixedStepSharpAux.posDef_smul_one hc0)).1 u
    have h2 : a (j + 1) = exactUpdate u (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ) (a j) := by
      rw [ha, ha, Function.iterate_succ_apply']
    have h3 : (a j).2 0 0 = c := by rw [ha0]; simp [FixedStepSharpAux.par]
    have h4 : (a j).1 0 = m := by rw [ha0]; rfl
    rw [← ha0] at hg
    rw [← h2, h3, hg, h4] at h1
    have h5 : (m - (a (j + 1)).1 0) / m = η / κ ^ 2 * (κ * c * (g / m)) := by
      rw [h1]; field_simp; ring
    have g3 : 9 / 10 ≤ g / m := (le_div_iff₀ hm).2 g1
    have g4 : g / m ≤ 5 / 2 := (div_le_iff₀ hm).2 g2
    have hu' := abs_le.1 hu
    rw [hg, h4, h5, neg_neg, mul_comm (1 / 2 : ℝ) (η / κ ^ 2), mul_comm (3 : ℝ) (η / κ ^ 2)]
    exact ⟨by linarith, by linarith, mul_le_mul_of_nonneg_left (by nlinarith) hθ.le,
      mul_le_mul_of_nonneg_left (by nlinarith) hθ.le⟩

end FisherRaoGVI
