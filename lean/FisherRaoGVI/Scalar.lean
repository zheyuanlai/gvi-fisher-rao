module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

/-! # Scalar inequalities used in Appendices A and B -/

@[expose] public section

namespace FisherRaoGVI.Scalar

open Real

/-- Used in Lemma B.2: `e^w - 1 - w ≤ w²` for `|w| ≤ 1`. -/
theorem exp_remainder {w : ℝ} (hw : |w| ≤ 1) : exp w - 1 - w ≤ w ^ 2 := by
  exact (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hw)

/-- Used in (B.3): `e^x ≤ 1 + (e - 1) x` on `[0, 1]`. -/
theorem exp_chord {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + (exp 1 - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, exp_zero] at h
  linarith

/-- Used in Lemma B.5: `r - 1 - log r ≥ (r-1)² / (2 max r 1)`. -/
theorem sub_log_lower {r : ℝ} (hr : 0 < r) :
    (r - 1) ^ 2 / (2 * max r 1) ≤ r - 1 - log r := by
  rcases le_total 1 r with h | h
  · rw [max_eq_left h]
    have h1 : log r ≤ (r - r⁻¹) / 2 := by
      have hq := quadratic_le_exp_of_nonneg (log_nonneg h)
      rw [exp_log hr] at hq
      have hsq : (1 + log r ^ 2 / 2) ^ 2 ≤ (r - log r) ^ 2 := by
        gcongr
        linarith
      have h3 : (r - r⁻¹) / 2 = (r ^ 2 - 1) / (2 * r) := by field_simp
      rw [h3, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (log r ^ 2)]
    have h2 : (r - 1) ^ 2 / (2 * r) = r - 1 - (r - r⁻¹) / 2 := by field_simp; ring
    linarith
  · rw [max_eq_right h]
    have h1 := hasSum_pow_div_log_of_abs_lt_one (x := 1 - r) (by rw [abs_lt]; constructor <;> linarith)
    have h2 := sum_le_hasSum (Finset.range 2)
      (fun n _ => div_nonneg (pow_nonneg (sub_nonneg.2 h) _) (by positivity)) h1
    norm_num [Finset.sum_range_succ] at h2
    linarith

/-- Inequality (B.5), the scalar Bregman descent inequality. -/
theorem bregman_descent {τ L μ : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L) (hτL : τ * L ≤ 1)
    (h0 : 0 ≤ μ) (h1 : μ ≤ L) :
    let b := √((1 + τ) / (1 + τ * μ))
    μ * (b - 1) - log b + L / 2 * (b - 1) ^ 2 ≤ -(1 / (2 * τ)) * (b ^ 2 - 1 - 2 * log b) := by
  intro b
  have hd : 0 < 1 + τ * μ := by positivity
  have hb : 0 < b := sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 * (1 + τ * μ) = 1 + τ := by
    rw [sq_sqrt (by positivity)]; field_simp
  have hl : 1 - b⁻¹ ≤ log b := one_sub_inv_le_log_of_pos hb
  generalize log b = l at *
  generalize b = b at *
  have hm : (1 + τ) * (1 - b⁻¹) = b * (b - 1) * (1 + τ * μ) := by
    rw [← hb2]; field_simp
  have hl' := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 1 + τ)
  rw [hm] at hl'
  have hs : τ * L * (b - 1) ^ 2 ≤ 1 * (b - 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hτL (sq_nonneg _)
  have hq : 0 ≤ τ * μ * (b - 1) ^ 2 := by positivity
  have key : 2 * τ * (μ * (b - 1) - l + L / 2 * (b - 1) ^ 2) ≤ -(b ^ 2 - 1 - 2 * l) := by
    nlinarith
  rw [show -(1 / (2 * τ)) * (b ^ 2 - 1 - 2 * l) = -(b ^ 2 - 1 - 2 * l) / (2 * τ) by ring,
    le_div_iff₀ (by positivity)]
  linarith

/-- The eigenvalue bound closing Lemma B.5. -/
theorem bregman_step_size {τ L μ : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L) (h0 : 0 ≤ μ) (h1 : μ ≤ L) :
    let r := (1 + τ) / (1 + τ * μ)
    τ ^ 2 * (1 - μ) ^ 2 / (2 * (1 + τ * L) ^ 2) ≤ r - 1 - log r := by
  intro r
  have hd : 0 < 1 + τ * μ := by positivity
  have hr : 0 < r := by positivity
  refine le_trans ?_ (sub_log_lower hr)
  have hr1 : r - 1 = τ * (1 - μ) / (1 + τ * μ) := by simp only [r]; field_simp; ring
  have hμL : 1 + τ * μ ≤ 1 + τ * L := by gcongr
  have hτL : 1 + τ ≤ 1 + τ * L := by nlinarith
  rw [hr1, div_pow, mul_pow, div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have : (1 + τ * μ) * max r 1 ≤ 1 + τ * L := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_one, mul_div_cancel₀ _ hd.ne']
    exact max_le hτL hμL
  calc (1 + τ * μ) ^ 2 * (2 * max r 1) = 2 * ((1 + τ * μ) * ((1 + τ * μ) * max r 1)) := by ring
    _ ≤ 2 * ((1 + τ * L) * (1 + τ * L)) := by gcongr
    _ = _ := by ring

end FisherRaoGVI.Scalar

namespace FisherRaoGVI.ScalarAux

open Real

theorem log_div_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ log (a / b) ∧ log (a / b) ≤ (a - b) / b := by
  constructor
  · have h := one_sub_inv_le_log_of_pos (div_pos ha hb)
    rwa [inv_div, one_sub_div ha.ne'] at h
  · have h := log_le_sub_one_of_pos (div_pos ha hb)
    rwa [div_sub_one hb.ne'] at h

theorem div_remainder {c a : ℝ} (ha : 1 ≤ a) : |c / a - c| ≤ (a - 1) * |c| := by
  have h0 : 0 < a := by linarith
  have : c / a - c = -((a - 1) / a * c) := by field_simp; ring
  rw [this, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (by linarith) h0.le)]
  gcongr
  exact div_le_self (by linarith) ha

end FisherRaoGVI.ScalarAux

namespace FisherRaoGVI.Scalar

open Real

/-- First log-ratio bound in the proof of Lemma C.2. -/
theorem log_ratio_bound {τ κ x : ℝ} (hτ : 0 < τ) (h0 : 0 ≤ x) (h1 : x ≤ κ) (hκ : 1 ≤ κ) :
    |log ((1 + τ) / (1 + τ * x))| ≤ τ * |1 - x| := by
  have hx : 0 ≤ τ * x := by positivity
  obtain ⟨hl, hu⟩ := ScalarAux.log_div_bounds (a := 1 + τ) (b := 1 + τ * x)
    (by linarith) (by linarith)
  have e : 1 + τ - (1 + τ * x) = τ * (1 - x) := by ring
  rw [e] at hl hu
  have h2 : ∀ a : ℝ, 1 ≤ a → |τ * (1 - x) / a| ≤ τ * |1 - x| := fun a ha => by
    rw [abs_div, abs_mul, abs_of_pos hτ, abs_of_pos (by linarith : 0 < a)]
    exact div_le_self (by positivity) ha
  exact abs_le.2 ⟨(abs_le.1 (h2 _ (by linarith))).1.trans hl,
    hu.trans (abs_le.1 (h2 _ (by linarith))).2⟩

/-- Second log-ratio bound in the proof of Lemma C.2. -/
theorem log_ratio_remainder {τ κ x : ℝ} (hτ : 0 < τ) (h0 : 0 ≤ x) (h1 : x ≤ κ) (hκ : 1 ≤ κ) :
    |log ((1 + τ) / (1 + τ * x)) - τ * (1 - x)| ≤ κ * τ ^ 2 * |1 - x| := by
  have hx : 0 ≤ τ * x := by positivity
  obtain ⟨hl, hu⟩ := ScalarAux.log_div_bounds (a := 1 + τ) (b := 1 + τ * x)
    (by linarith) (by linarith)
  have e : 1 + τ - (1 + τ * x) = τ * (1 - x) := by ring
  rw [e] at hl hu
  have h2 : ∀ a : ℝ, 1 ≤ a → a - 1 ≤ κ * τ →
      |τ * (1 - x) / a - τ * (1 - x)| ≤ κ * τ ^ 2 * |1 - x| := fun a ha h => by
    refine (ScalarAux.div_remainder ha).trans ?_
    rw [abs_mul, abs_of_pos hτ]
    calc (a - 1) * (τ * |1 - x|) ≤ κ * τ * (τ * |1 - x|) := by gcongr
      _ = _ := by ring
  have hA := abs_le.1 (h2 (1 + τ) (by linarith) (by nlinarith))
  have hB := abs_le.1 (h2 (1 + τ * x) (by linarith) (by nlinarith))
  exact abs_le.2 ⟨by linarith [hA.1], by linarith [hB.2]⟩

end FisherRaoGVI.Scalar
