module

public import FisherRaoGVI.LocalDeficit
public import FisherRaoGVI.SharpExtend
public import FisherRaoGVI.SharpBump
public import FisherRaoGVI.ShellExample
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Theorem 6.5: arithmetic of the sharp rates, used in `SharpRates` -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

namespace LocalSharpAux

theorem one_le_kappa {d : ℕ} [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V) :
    1 ≤ kappaRel V 1 :=
  (one_le_kappaAff hV).trans (kappaAff_le hV Matrix.PosDef.one)

theorem log_exp_mul {x : ℝ} (hx : 0 < x) : Real.log (Real.exp 1 * x) = 1 + Real.log x := by
  rw [Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp]

theorem scale_eq {L : ℝ} (hL : 0 ≤ L) (d : ℕ) : L + √(d * L) = √L * (√L + √d) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg d), mul_add, Real.mul_self_sqrt hL]; ring

/-- The upper bounds of Theorem 6.1 turn lower bounds of the scale `T` into Theorem 6.5 (i). -/
theorem finish (c₁ : ℝ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (K : ℝ) (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → kappaRel V 1 ≤ K →
      Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K)) ≤ c₁ * (gammaStar V)⁻¹ →
      Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K)) ≤ c₁ * lambdaStar V →
        Comparable c (gammaStar V)⁻¹
          (Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K))) ∧
        Comparable c (lambdaStar V)
          (Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K))) ∧
        Comparable c (logKappa V) (Real.log (Real.exp 1 * K)) := by
  obtain ⟨c₀, hc₀, hb⟩ := local_spectral_bounds
  have h1 : 1 ≤ 1 + c₀ := by linarith
  have h2 : 1 ≤ c₁ * (1 + c₀) := one_le_mul_of_one_le_of_one_le hc₁ h1
  refine ⟨(c₁ * (1 + c₀)) ^ 2, one_le_pow₀ h2, fun K d _ V hV ho hK hg hl => ?_⟩
  obtain ⟨b1, b2⟩ := hb d V hV ho
  have hk := one_le_kappa hV
  have hL1 : 1 ≤ logKappa V := by
    rw [logKappa, log_exp_mul (by linarith)]; linarith [Real.log_nonneg hk]
  have hLL : logKappa V ≤ Real.log (Real.exp 1 * K) := by
    rw [logKappa]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hK (Real.exp_pos 1).le)
  set L := Real.log (Real.exp 1 * K)
  set ℓ := logKappa V
  have b1' := b1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le)
  have b2' := b2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le)
  have hmono : ℓ + √(d * ℓ) ≤ L + √(d * L) :=
    add_le_add hLL (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLL (Nat.cast_nonneg d)))
  have hT : 0 < L + √(d * L) := by have := Real.sqrt_nonneg (d * L); linarith
  have hsq : c₁ * (1 + c₀) ≤ (c₁ * (1 + c₀)) ^ 2 := by nlinarith
  have hA : c₁ ≤ (c₁ * (1 + c₀)) ^ 2 := by nlinarith
  have hB : c₀ ≤ (c₁ * (1 + c₀)) ^ 2 := by nlinarith
  have hc : 0 < (c₁ * (1 + c₀)) ^ 2 := by positivity
  have hγ := inv_pos.2 (gammaStar_le_one hV ho).1
  have hΛ := (gammaStar_le_one hV ho).2.2
  simp only [Comparable]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hc]; nlinarith
  · nlinarith
  · rw [div_le_iff₀ hc]; nlinarith
  · nlinarith
  · rw [div_le_iff₀ hc]
    have h3 : L + √(d * L) ≤ c₁ * (c₀ * (ℓ + √(d * ℓ))) :=
      hl.trans (mul_le_mul_of_nonneg_left b2' (by linarith))
    rw [scale_eq (by linarith), scale_eq (by linarith)] at h3
    have h4 : 0 < √L := Real.sqrt_pos.2 (by linarith)
    have h5 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
    have h6 : √ℓ ≤ √L := Real.sqrt_le_sqrt hLL
    have h7 : 0 ≤ √ℓ := Real.sqrt_nonneg _
    have h8 : √L * (√L + √d) ≤ (c₁ * c₀ * √ℓ) * (√L + √d) := by
      refine h3.trans ?_
      rw [show c₁ * (c₀ * (√ℓ * (√ℓ + √d))) = c₁ * c₀ * √ℓ * (√ℓ + √d) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : √L ≤ c₁ * c₀ * √ℓ := le_of_mul_le_mul_right h8 (by linarith)
    have h10 : √L ≤ c₁ * (1 + c₀) * √ℓ := by nlinarith [mul_nonneg (by linarith : 0 ≤ c₁) h7]
    calc L = √L ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (c₁ * (1 + c₀) * √ℓ) ^ 2 := pow_le_pow_left₀ h4.le h10 2
      _ = ℓ * (c₁ * (1 + c₀)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  · nlinarith

section
variable {q k κ : ℝ}

theorem q_pow (hq : 1 ≤ q) : q ^ 2 ≤ 2 * q ^ 4 ∧ q ^ 3 ≤ q ^ 4 ∧ 0 ≤ q ^ 4 := by
  have h1 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq (by norm_num)
  have h2 : 0 ≤ q ^ 4 := by positivity
  exact ⟨by linarith, pow_le_pow_right₀ hq (by norm_num), h2⟩

/-- Every quantity between `√k / q` and `q √k` is comparable to `√κ`. -/
theorem cond_arith (hq : 1 ≤ q) (hk : 0 ≤ k) (h1 : κ ≤ q * k) (h2 : k ≤ q ^ 2 * κ) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : √k ≤ q * x) (hx2 : x ≤ q * √k) : Comparable (2 * q ^ 4) x √κ := by
  have hq0 : 0 ≤ q := by linarith
  have r1 : √κ ≤ q * √k := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt hk]
    exact mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left hq0 hq) hk
  have r2 : √k ≤ q * √κ := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq0] at this
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    calc √κ ≤ q * (q * x) := r1.trans (mul_le_mul_of_nonneg_left hx1 hq0)
      _ = q ^ 2 * x := by ring
      _ ≤ 2 * q ^ 4 * x := mul_le_mul_of_nonneg_right (q_pow hq).1 hx
      _ = _ := mul_comm _ _
  · calc x ≤ q * (q * √κ) := hx2.trans (mul_le_mul_of_nonneg_left r2 hq0)
      _ = q ^ 2 * √κ := by ring
      _ ≤ 2 * q ^ 4 * √κ := mul_le_mul_of_nonneg_right (q_pow hq).1 (Real.sqrt_nonneg _)

theorem cond_arith' (hq : 1 ≤ q) (hk : 0 ≤ k) {y : ℝ} (hy : 0 ≤ y) (h2 : k ≤ q ^ 2 * κ)
    (h3 : y ≤ q * √k) (h4 : κ ≤ y ^ 2) : Comparable (2 * q ^ 4) κ (y ^ 2) := by
  obtain ⟨p1, -, p3⟩ := q_pow hq
  have hκ : 0 ≤ κ := by
    by_contra h
    have := mul_neg_of_pos_of_neg (by positivity : 0 < q ^ 2) (not_le.1 h)
    linarith
  refine ⟨?_, h4.trans (le_mul_of_one_le_left (sq_nonneg _) ?_)⟩
  · rw [div_le_iff₀ (by positivity)]
    calc y ^ 2 ≤ (q * √k) ^ 2 := pow_le_pow_left₀ hy h3 2
      _ = q ^ 2 * k := by rw [mul_pow, Real.sq_sqrt hk]
      _ ≤ q ^ 2 * (q ^ 2 * κ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = q ^ 4 * κ := by ring
      _ ≤ _ := by linarith [mul_nonneg p3 hκ]
  · linarith [one_le_pow₀ (n := 2) hq]

theorem cond_arith'' {K : ℝ} (hq : 1 ≤ q) (hκ : 0 ≤ κ) (h1 : κ ≤ K) (h2 : K ≤ 2 * q * k)
    (h3 : k ≤ q ^ 2 * κ) : Comparable (2 * q ^ 4) κ K := by
  obtain ⟨p1, p2, p3⟩ := q_pow hq
  refine ⟨?_, h1.trans (le_mul_of_one_le_left (hκ.trans h1) ?_)⟩
  · rw [div_le_iff₀ (by positivity)]
    calc K ≤ 2 * q * (q ^ 2 * κ) := h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
      _ = 2 * (q ^ 3 * κ) := by ring
      _ ≤ 2 * (q ^ 4 * κ) := by linarith [mul_le_mul_of_nonneg_right p2 hκ]
      _ = _ := by ring
  · linarith [one_le_pow₀ (n := 2) hq]

end

end LocalSharpAux

end FisherRaoGVI
