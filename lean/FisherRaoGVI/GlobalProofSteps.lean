module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Complements
public import FisherRaoGVI.ConvergenceComplements
public import FisherRaoGVI.Covariance
public import FisherRaoGVI.Descent
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Flow
public import FisherRaoGVI.KL
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.Main
public import FisherRaoGVI.Normal
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Remarks
public import FisherRaoGVI.Retraction
public import FisherRaoGVI.RetractionGeometry
public import FisherRaoGVI.Sampling
public import FisherRaoGVI.Scalar
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Stein
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! # The displays in the proofs of Appendices A and B, up to the fixed-step construction -/

@[expose] public section

open Set MeasureTheory InformationTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

/-! ## Scalar steps -/

/-- `q(t) = ζ eᵗ / (1 + ζ (eᵗ - 1))` in the proof of Theorem 3.4. -/
noncomputable def recoveryRate (ζ t : ℝ) : ℝ := ζ * Real.exp t / (1 + ζ * (Real.exp t - 1))

namespace GlobalProofStepsAux

theorem one_le_den {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 ≤ t) : 1 ≤ 1 + ζ * (Real.exp t - 1) := by
  have := mul_nonneg hζ.le (sub_nonneg.2 (Real.one_le_exp ht))
  linarith

theorem rate_continuousOn {ζ : ℝ} (hζ : 0 < ζ) : ContinuousOn (recoveryRate ζ) (Ici 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by linarith [one_le_den hζ ht]

end GlobalProofStepsAux

open GlobalProofStepsAux

/-- Proof of Theorem 3.4: `q(t) = d/dt log[1 + ζ (eᵗ - 1)]` and `0 < q(t) ≤ 1`. -/
theorem recoveryRate_deriv {ζ t : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (fun t => Real.log (1 + ζ * (Real.exp t - 1))) (recoveryRate ζ t) t ∧
      0 < recoveryRate ζ t ∧ recoveryRate ζ t ≤ 1 := by
  have hw := one_le_den hζ ht
  have hw0 : 0 < 1 + ζ * (Real.exp t - 1) := by linarith
  refine ⟨((((Real.hasDerivAt_exp t).sub_const 1).const_mul ζ).const_add 1).log hw0.ne',
    div_pos (by positivity) hw0, (div_le_one hw0).2 (by linarith)⟩

/-- Proof of Theorem 3.4: the integral of the decay rate. -/
theorem recoveryRate_integral {ζ t : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (2 - Real.exp (-s)) * recoveryRate ζ s =
        2 * Real.log (1 + ζ * (Real.exp t - 1))
          - ∫ s in (0 : ℝ)..t, Real.exp (-s) * recoveryRate ζ s ∧
      2 * Real.log (1 + ζ * (Real.exp t - 1)) - 1 ≤
        ∫ s in (0 : ℝ)..t, (2 - Real.exp (-s)) * recoveryRate ζ s := by
  have hu : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hc := (rate_continuousOn hζ).mono hu
  have i1 : IntervalIntegrable (recoveryRate ζ) volume 0 t := hc.intervalIntegrable
  have i2 : IntervalIntegrable (fun s => Real.exp (-s) * recoveryRate ζ s) volume 0 t :=
    ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) hc)
  have i3 : IntervalIntegrable (fun s => Real.exp (-s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => (recoveryRate_deriv hζ hζ' (hu hs)).1) i1
  have h2 : ∫ s in (0 : ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) := by
    simp [sub_eq_add_neg]
  have h3 : ∫ s in (0 : ℝ)..t, Real.exp (-s) * recoveryRate ζ s ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-s) :=
    intervalIntegral.integral_mono_on ht i2 i3 fun s hs =>
      mul_le_of_le_one_right (Real.exp_pos _).le (recoveryRate_deriv hζ hζ' hs.1).2.2
  have e : ∫ s in (0 : ℝ)..t, (2 - Real.exp (-s)) * recoveryRate ζ s =
      2 * Real.log (1 + ζ * (Real.exp t - 1))
        - ∫ s in (0 : ℝ)..t, Real.exp (-s) * recoveryRate ζ s := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (i1.const_mul 2) i2, intervalIntegral.integral_const_mul, h1]
    simp
  refine ⟨e, ?_⟩
  rw [e]
  linarith [Real.exp_pos (-t)]

/-- Proof of Theorem 3.4: `log(1/ζ₀) = log₊(1/λ₀)` for `ζ₀ = min {1, λ₀}`. -/
theorem log_inv_min {l : ℝ} (hl : 0 < l) :
    Real.log (1 / min 1 l) = max 0 (Real.log (1 / l)) := by
  rcases le_total 1 l with h | h
  · rw [min_eq_left h, div_one, Real.log_one, max_eq_left]
    exact Real.log_nonpos (by positivity) ((div_le_one hl).2 h)
  · rw [min_eq_right h, max_eq_right]
    exact Real.log_nonneg ((one_le_div hl).2 h)

/-- Proof of Theorem 4.2: `log(1 + Δt) ≥ Δt/2` for `Δt ≤ 1`. -/
theorem half_le_log_one_add {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : τ / 2 ≤ Real.log (1 + τ) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Scalar.exp_chord (x := τ / 2) (by linarith) (by linarith)
  nlinarith [Real.exp_one_lt_three]

/-- `F(b) = (b - 1)² + (1 + Δt) ((b - 1)/b² - log b)` in the proof of Lemma B.4. -/
noncomputable def descentF (τ b : ℝ) : ℝ :=
  (b - 1) ^ 2 + (1 + τ) * ((b - 1) / b ^ 2 - Real.log b)

/-- `p(b) = 2 b³ - (1 + Δt) (b + 2)` in the proof of Lemma B.4. -/
noncomputable def descentP (τ b : ℝ) : ℝ := 2 * b ^ 3 - (1 + τ) * (b + 2)

/-- Proof of Lemma B.4: with `Δt μ = (1 + Δt) b⁻² - 1`, the difference of the two sides of (B.5)
with `L` replaced by `1/Δt` is `F(b)/Δt`, and this replacement is sufficient. -/
theorem descentF_reduction {τ μ b L : ℝ} (hτ : 0 < τ) (hb : 0 < b)
    (hμ : τ * μ = (1 + τ) * (b ^ 2)⁻¹ - 1) (hL : L * τ ≤ 1) :
    μ * (b - 1) - Real.log b + 1 / τ / 2 * (b - 1) ^ 2
        - -(1 / (2 * τ)) * (b ^ 2 - 1 - 2 * Real.log b) = descentF τ b / τ ∧
      μ * (b - 1) - Real.log b + L / 2 * (b - 1) ^ 2 ≤
        μ * (b - 1) - Real.log b + 1 / τ / 2 * (b - 1) ^ 2 := by
  constructor
  · obtain rfl : μ = ((1 + τ) * (b ^ 2)⁻¹ - 1) / τ := by rw [← hμ]; field_simp
    rw [descentF]
    field_simp
    ring
  · have : L ≤ 1 / τ := (le_div_iff₀ hτ).2 hL
    gcongr

/-- Proof of Lemma B.4: the range of `b`. -/
theorem descent_b_range {τ μ : ℝ} (hτ : 0 < τ) (h0 : 0 ≤ τ * μ) (h1 : τ * μ ≤ 1) :
    √((1 + τ) / 2) ≤ √((1 + τ) / (1 + τ * μ)) ∧ √((1 + τ) / (1 + τ * μ)) ≤ √(1 + τ) := by
  constructor <;> refine Real.sqrt_le_sqrt ?_
  · gcongr; linarith
  · exact div_le_self (by linarith) (by linarith)

/-- Proof of Lemma B.4: `F'(b) = (b - 1)/b³ p(b)` and `p''(b) = 12 b`. -/
theorem descentF_deriv {τ b : ℝ} (hb : 0 < b) :
    HasDerivAt (descentF τ) ((b - 1) / b ^ 3 * descentP τ b) b ∧
      HasDerivAt (descentP τ) (6 * b ^ 2 - (1 + τ)) b ∧
      HasDerivAt (fun b => 6 * b ^ 2 - (1 + τ)) (12 * b) b := by
  have hi := (hasDerivAt_id b).sub_const 1
  refine ⟨((hi.pow 2).fun_add (((hi.div (hasDerivAt_pow 2 b) (by positivity)).fun_sub
    (Real.hasDerivAt_log hb.ne')).const_mul (1 + τ))).congr_deriv ?_,
    (((hasDerivAt_pow 3 b).const_mul 2).fun_sub (((hasDerivAt_id b).add_const 2).const_mul
      (1 + τ))).congr_deriv ?_,
    (((hasDerivAt_pow 2 b).const_mul 6).sub_const (1 + τ)).congr_deriv ?_⟩
  · simp only [descentP, id]; field_simp; push_cast; ring
  · push_cast; ring
  · push_cast; ring

/-- Proof of Lemma B.4: `p` is negative at both ends of the range of `b`, hence on all of it. -/
theorem descentP_neg {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    descentP τ √((1 + τ) / 2) = -2 * (1 + τ) ∧ -2 * (1 + τ) < 0 ∧
      descentP τ √(1 + τ) = (1 + τ) * (√(1 + τ) - 2) ∧ (1 + τ) * (√(1 + τ) - 2) < 0 ∧
      ∀ b, √((1 + τ) / 2) ≤ b → b ≤ √(1 + τ) → descentP τ b < 0 := by
  have h1 : √((1 + τ) / 2) ^ 2 = (1 + τ) / 2 := Real.sq_sqrt (by linarith)
  have h2 : √(1 + τ) ^ 2 = 1 + τ := Real.sq_sqrt (by linarith)
  have h3 : √(1 + τ) < 2 := by rw [Real.sqrt_lt' two_pos]; linarith
  have h4 : (1 + τ) * (√(1 + τ) - 2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨?_, by linarith, ?_, h4, fun b hb hb' => ?_⟩
  · rw [descentP]; linear_combination 2 * √((1 + τ) / 2) * h1
  · rw [descentP]; linear_combination 2 * √(1 + τ) * h2
  · have h0 : 0 ≤ b := (Real.sqrt_nonneg _).trans hb
    have h5 : b ^ 2 ≤ 1 + τ := h2 ▸ pow_le_pow_left₀ h0 hb' 2
    have h6 := mul_le_mul_of_nonneg_left h5 h0
    rw [descentP]
    nlinarith

/-- Proof of Lemma B.4: `F` attains its maximum over the range of `b` at `b = 1`, and `F(1) = 0`. -/
theorem descentF_le {τ b : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : √((1 + τ) / 2) ≤ b)
    (hb' : b ≤ √(1 + τ)) : descentF τ b ≤ descentF τ 1 ∧ descentF τ 1 = 0 := by
  have hs : 0 < √((1 + τ) / 2) := Real.sqrt_pos.2 (by linarith)
  have h1 : √((1 + τ) / 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h2 : 1 ≤ √(1 + τ) := Real.one_le_sqrt.2 (by linarith)
  have hp := (descentP_neg hτ hτ').2.2.2.2
  have hd : ∀ x, √((1 + τ) / 2) ≤ x → HasDerivWithinAt (descentF τ)
      ((x - 1) / x ^ 3 * descentP τ x) univ x := fun x hx =>
    (descentF_deriv (hs.trans_le hx)).1.hasDerivWithinAt
  refine ⟨?_, by simp [descentF]⟩
  rcases le_total b 1 with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc √((1 + τ) / 2) 1)
      (fun x hx => (hd x hx.1).continuousWithinAt.mono (subset_univ _))
      (fun x hx => (hd x (interior_subset hx).1).mono (subset_univ _)) (fun x hx => ?_)
      ⟨hb, h⟩ ⟨h1, le_rfl⟩ h
    have hx := interior_subset hx
    exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
      (pow_nonneg (hs.trans_le hx.1).le 3)) (hp x hx.1 (hx.2.trans h2)).le
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 √(1 + τ))
      (fun x hx => (hd x (h1.trans hx.1)).continuousWithinAt.mono (subset_univ _))
      (fun x hx => (hd x (h1.trans (interior_subset hx).1)).mono (subset_univ _)) (fun x hx => ?_)
      ⟨le_rfl, h2⟩ ⟨h, hb'⟩ h
    have hx := interior_subset hx
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [hx.1])
      (pow_nonneg (zero_le_one.trans hx.1) 3)) (hp x (h1.trans hx.1) hx.2).le

/-- Proof of Lemma B.5: the integral remainder identity for `r - 1 - log r`. -/
theorem sub_log_integral {r : ℝ} (hr : 0 < r) :
    r - 1 - Real.log r = (r - 1) ^ 2 * ∫ t in (0 : ℝ)..1, t / (1 + t * (r - 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 1 + t * (r - 1) ≤ max r 1 := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t * (r - 1) := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_nonneg ht.1 hr.le]
  constructor
  · have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have hc : ContinuousOn (fun t => (r - 1) ^ 2 * (t / (1 + t * (r - 1)))) (uIcc 0 1) := by
      rw [hu]
      exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (hpos t ht).ne')
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => t * (r - 1) - Real.log (1 + t * (r - 1))) (fun t ht => ?_)
      hc.intervalIntegrable]
    · simp
    · have h0 := hpos t (hu ▸ ht)
      have d := (hasDerivAt_id t).mul_const (r - 1)
      refine (d.fun_sub ((d.const_add 1).log h0.ne')).congr_deriv ?_
      have h1 := h0.ne'
      simp only [id]
      rw [← mul_div_assoc, sub_eq_iff_eq_add, ← add_div, eq_div_iff h1]
      ring
  · intro t ht
    have h1 := mul_le_mul_of_nonneg_left (le_max_left r 1) ht.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right r 1) (sub_nonneg.2 ht.2)
    linarith

/-- Proof of Lemma B.5: the bounds for the ratio `r = (1 + Δt)/(1 + Δt μ)`. -/
theorem bregman_ratio_bounds {τ L μ : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L) (h0 : 0 ≤ μ) (h1 : μ ≤ L) :
    let r := (1 + τ) / (1 + τ * μ)
    r - 1 = τ * (1 - μ) / (1 + τ * μ) ∧
      τ ^ 2 * (1 - μ) ^ 2 / (2 * (1 + τ * μ) ^ 2 * max r 1) ≤ r - 1 - Real.log r ∧
      (1 + τ * μ) ^ 2 * r = (1 + τ * μ) * (1 + τ) ∧ (μ ≤ 1 → 1 ≤ r) ∧ (1 ≤ μ → r ≤ 1) ∧
      (1 + τ * μ) ^ 2 * max r 1 ≤ (1 + τ * L) ^ 2 := by
  intro r
  have hd : 0 < 1 + τ * μ := by positivity
  have hr : 0 < r := by positivity
  have hr1 : r - 1 = τ * (1 - μ) / (1 + τ * μ) := by simp only [r]; field_simp; ring
  have e : (1 + τ * μ) ^ 2 * r = (1 + τ * μ) * (1 + τ) := by simp only [r]; field_simp
  have hμL : 1 + τ * μ ≤ 1 + τ * L := by gcongr
  have hτL : 1 + τ ≤ 1 + τ * L := by nlinarith
  refine ⟨hr1, ?_, e, fun h => (one_le_div hd).2 (by nlinarith),
    fun h => (div_le_one hd).2 (by nlinarith), ?_⟩
  · refine le_trans (le_of_eq ?_) (Scalar.sub_log_lower hr)
    rw [hr1, div_pow, mul_pow, div_div]
    ring
  · rw [mul_max_of_nonneg _ _ (by positivity), e, mul_one, sq (1 + τ * L)]
    exact max_le (by gcongr) (by rw [sq]; gcongr)

variable {d : ℕ} {V : Vec d → ℝ} {α β Λ τ : ℝ}

/-! ## The segment inequality before (3.4) -/

/-- Proof of Lemma 3.3, the inequality before (3.4): with `u = m - m⋆` and `D = R - R⋆`,
`Δ(a) ≤ ∇_m fᵀ u + tr(∇_R f D) - α/2 ‖u‖² - (α + Λ⁻¹)/2 ‖D‖_F²`. -/
theorem root_segment_inequality (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) (hΛ : α⁻¹ ≤ Λ) (haΛ : a.2 ≤ Λ • (1 : Mat d)) :
    gap V opt a ≤ inner ℝ (-score V a) (a.1 - opt.1)
      + (rootGrad V a * (CFC.sqrt a.2 - CFC.sqrt opt.2)).trace - α / 2 * ‖a.1 - opt.1‖ ^ 2
      - (α + Λ⁻¹) / 2 * frobSq (CFC.sqrt a.2 - CFC.sqrt opt.2) := by
  have hΛ0 : 0 < Λ := (inv_pos.2 h.pos).trans_le hΛ
  have key := OptimumAux.energy_lower h ha ho.posDef (Real.sqrt_pos.2 hΛ0)
    (OptimumAux.sqrt_le ha haΛ) (OptimumAux.sqrt_le ho.posDef
      ((MainAux.optimal_bounds h ho).2.trans (NormalAux.smul_one_mono hΛ)))
  rw [Real.sq_sqrt hΛ0.le] at key
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hR := OptimumAux.sqrt_transpose ha
  have hR' := OptimumAux.sqrt_transpose ho.posDef
  have hH := (meanHess_isSymm h a).eq
  have e : (((CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2)ᵀ *
      (CFC.sqrt opt.2 - CFC.sqrt a.2)).trace =
      (rootGrad V a * (CFC.sqrt a.2 - CFC.sqrt opt.2)).trace := by
    set X := CFC.sqrt a.2 - CFC.sqrt opt.2 with hX
    have hXs : Xᵀ = X := by rw [hX, Matrix.transpose_sub, hR, hR']
    have e1 := ConvergenceComplementsAux.trace_swap hR hH hXs
    rw [show CFC.sqrt opt.2 - CFC.sqrt a.2 = -X by rw [hX, neg_sub]]
    simp only [rootGrad, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      hR, hH, Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_neg,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, e1, smul_eq_mul]
    ring
  have e2 : frobSq (CFC.sqrt opt.2 - CFC.sqrt a.2) = frobSq (CFC.sqrt a.2 - CFC.sqrt opt.2) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Matrix.sub_apply, Matrix.sub_apply]; ring
  rw [e, e2, ← neg_sub a.1 opt.1, inner_neg_right, norm_neg] at key
  rw [gap, hc a ha, hc opt ho.posDef, inner_neg_left]
  linarith

/-! ## Lemma B.1 -/

/-- Proof of Lemma B.1: `e^X ≽ I + X` for symmetric `X`. -/
theorem one_add_le_exp {X : Mat d} (hX : X.IsSymm) : 1 + X ≤ NormedSpace.exp X := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hX
  rw [exp_diag h1]
  nth_rw 1 [← DescentAux.dg_one h1]
  rw [← sub_nonneg, sub_add_eq_sub_sub, DescentAux.dg_sub, DescentAux.dg_sub]
  exact RetractionAux.dg_nonneg h1 h2 fun i => by linarith [Real.add_one_le_exp (w i)]

namespace GlobalProofStepsAux

theorem dg_inv {U : Mat d} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) {w : Fin d → ℝ}
    (hw : ∀ i, w i ≠ 0) : (DescentAux.dg U w)⁻¹ = DescentAux.dg U fun i => (w i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [DescentAux.dg_mul h2, ← DescentAux.dg_one h1]
  congr 1; ext i; exact mul_inv_cancel₀ (hw i)

theorem dg_add (U : Mat d) (w v : Fin d → ℝ) :
    DescentAux.dg U w + DescentAux.dg U v = DescentAux.dg U fun i => w i + v i := by
  rw [← eq_sub_iff_add_eq, DescentAux.dg_sub]
  congr 1; ext i; ring

theorem conj_diag {C H : Mat d} (hC : C.PosDef) (hH : 0 ≤ H) {U : Mat d} {μ : Fin d → ℝ}
    (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hM : CFC.sqrt C * H * CFC.sqrt C = DescentAux.dg U μ) (i : Fin d) : 0 ≤ μ i := by
  have := conj_le (CFC.sqrt C) hH
  rw [(posDef_isSymm (sqrt_posDef hC)).eq, Matrix.mul_zero, Matrix.zero_mul, hM,
    ← zero_smul ℝ (1 : Mat d)] at this
  exact (smul_one_le_diag_iff h1 h2).1 this i

/-- `D ↦ tr((R D)ᵀ H R) = tr(R H R D)` for symmetric `R` and `D`. -/
theorem trace_factor {R H D : Mat d} (hR : Rᵀ = R) (hD : Dᵀ = D) :
    ((R * D)ᵀ * H * R).trace = (R * H * R * D).trace := by
  rw [Matrix.transpose_mul, hR, hD, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end GlobalProofStepsAux

/-- (B.2), the equality: `C₊⁻¹ = C^{-1/2} e^{Δt (M - I)} C^{-1/2}`. -/
theorem riemStep_inv_eq {C H : Mat d} {g m : Vec d} (hC : C.PosDef) :
    (riemStep τ g H (m, C)).2⁻¹ = (CFC.sqrt C)⁻¹ *
      NormedSpace.exp (τ • (CFC.sqrt C * H * CFC.sqrt C - 1)) * (CFC.sqrt C)⁻¹ := by
  have hu : IsUnit (CFC.sqrt C).det := (sqrt_posDef hC).det_pos.ne'.isUnit
  refine Matrix.inv_eq_right_inv ?_
  simp only [riemStep]
  set R := CFC.sqrt C
  have e : τ • (R * H * R - 1) = -(τ • (1 - R * H * R)) := by rw [← smul_neg, neg_sub]
  calc _ = R * (NormedSpace.exp (τ • (1 - R * H * R)) * (R * R⁻¹) *
        NormedSpace.exp (τ • (R * H * R - 1))) * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, e, RetractionGeometryAux.exp_mul_neg,
        Matrix.mul_one, Matrix.mul_nonsing_inv _ hu]

/-- Proof of Lemma B.1: `0 ≼ Δt M ≼ Δt β Λ I ≼ I`. -/
theorem scaled_conj_bounds {C H : Mat d} (hC : C.PosDef) (hCΛ : C ≤ Λ • (1 : Mat d)) (hH0 : 0 ≤ H)
    (hH : H ≤ β • (1 : Mat d)) (hL : 0 < β * Λ) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hτ' : τ ≤ (β * Λ)⁻¹) :
    0 ≤ τ • (CFC.sqrt C * H * CFC.sqrt C) ∧
      τ • (CFC.sqrt C * H * CFC.sqrt C) ≤ (τ * (β * Λ)) • (1 : Mat d) ∧
      (τ * (β * Λ)) • (1 : Mat d) ≤ 1 := by
  obtain ⟨h1, h2⟩ := conj_sqrt_bounds hC hCΛ hH0 hH hβ
  refine ⟨?_, ?_, ?_⟩
  · simpa using NormalAux.smul_mono hτ.le h1
  · rw [mul_smul]; exact NormalAux.smul_mono hτ.le h2
  · refine (NormalAux.smul_one_mono (b := 1) ?_).trans (one_smul ℝ _).le
    calc _ ≤ (β * Λ)⁻¹ * (β * Λ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hL.ne'

/-- Proof of Lemma B.1: the bound `C⁻¹ ≼ 2 β I` is preserved by the Riemannian update. -/
theorem riemStep_inv_le_two {C H : Mat d} {g m : Vec d} (hC : C.PosDef)
    (hCΛ : C ≤ Λ • (1 : Mat d)) (hH0 : 0 ≤ H) (hH : H ≤ β • (1 : Mat d)) (hL : 1 ≤ β * Λ)
    (hβ : 0 < β) (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹) (h2 : C⁻¹ ≤ (2 * β) • (1 : Mat d)) :
    (riemStep τ g H (m, C)).2⁻¹ ≤
        (β * Real.exp (-τ) * (2 + (Real.exp 1 - 1) * τ)) • (1 : Mat d) ∧
      (β * Real.exp (-τ) * (2 + (Real.exp 1 - 1) * τ)) • (1 : Mat d) ≤
        (2 * β) • (1 : Mat d) := by
  obtain ⟨-, b1, b2⟩ := scaled_conj_bounds hC hCΛ hH0 hH (by linarith) hβ.le hτ hτ'
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  constructor
  · refine (riemStep_inv_upper hC hH0 hτ (b1.trans b2)).trans ((NormalAux.smul_mono
      (Real.exp_pos _).le (add_le_add h2 (NormalAux.smul_mono
        (mul_nonneg (by linarith) hτ.le) hH))).trans (le_of_eq ?_))
    rw [smul_smul, ← add_smul, smul_smul]
    congr 1; ring
  · refine NormalAux.smul_one_mono ?_
    have h3 : 2 + (Real.exp 1 - 1) * τ ≤ 2 * Real.exp τ := by
      nlinarith [Real.add_one_le_exp τ, Real.exp_one_lt_three]
    calc _ ≤ β * Real.exp (-τ) * (2 * Real.exp τ) := by gcongr
      _ = 2 * β * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 2 * β := by rw [← Real.exp_add]; simp

/-! ## Lemma B.2 -/

namespace GlobalProofStepsAux

theorem half_exp {U : Mat d} (h1 : U * Uᵀ = 1) (w : Fin d → ℝ) :
    NormedSpace.exp ((1 / 2 : ℝ) • DescentAux.dg U w) - 1 =
      DescentAux.dg U fun i => Real.exp (w i / 2) - 1 := by
  rw [DescentAux.dg_smul, exp_diag h1]
  nth_rw 1 [← DescentAux.dg_one h1]
  rw [DescentAux.dg_sub]
  congr 1; ext i; ring_nf

theorem half_exp_isSymm {W : Mat d} (hW : W.IsSymm) :
    (NormedSpace.exp ((1 / 2 : ℝ) • W) - 1)ᵀ = NormedSpace.exp ((1 / 2 : ℝ) • W) - 1 := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
  rw [half_exp h1]; exact (DescentAux.dg_isSymm U _).eq

end GlobalProofStepsAux

/-- Proof of Lemma B.2: `D - W/2 ≽ 0` and `2 D + D² = e^W - I` for `D = e^{W/2} - I`. -/
theorem half_exp_identities {W D : Mat d} (hW : W.IsSymm)
    (hD : D = NormedSpace.exp ((1 / 2 : ℝ) • W) - 1) :
    0 ≤ D - (1 / 2 : ℝ) • W ∧ (2 : ℝ) • D + D * D = NormedSpace.exp W - 1 := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
  rw [half_exp h1] at hD
  subst hD
  constructor
  · rw [DescentAux.dg_smul, DescentAux.dg_sub]
    exact RetractionAux.dg_nonneg h1 h2 fun i => by linarith [Real.add_one_le_exp (w i / 2)]
  · rw [DescentAux.dg_smul, DescentAux.dg_mul h2, dg_add, exp_diag h1, ← DescentAux.dg_one h1,
      DescentAux.dg_sub]
    congr 1; ext i
    have : Real.exp (w i) = Real.exp (w i / 2) * Real.exp (w i / 2) := by
      rw [← Real.exp_add, add_halves]
    rw [this]; ring

/-- Proof of Lemma B.2: the coupling `X = m + C^{1/2} Z`, `Y = m + u + C^{1/2} e^{W/2} Z`. -/
theorem retraction_coupling {a : Param d} (ha : a.2.PosDef) (u : Vec d) {W : Mat d}
    (hW : W.IsSymm) :
    law a = (stdG d).map (fun z => a.1 + act (CFC.sqrt a.2) z) ∧
      law (retr a u W) = (stdG d).map
        fun z => a.1 + u + act (CFC.sqrt a.2 * NormedSpace.exp ((1 / 2 : ℝ) • W)) z := by
  refine ⟨KLAux.law_eq_map a, ?_⟩
  rw [← law_factor]
  congr 1
  refine Prod.ext rfl ?_
  have h1 := half_exp_isSymm hW
  have h2 := (half_exp_identities hW rfl).2
  rw [Matrix.transpose_sub, Matrix.transpose_one, sub_left_inj] at h1
  rw [eq_sub_iff_add_eq] at h2
  rw [Matrix.transpose_mul, h1, OptimumAux.sqrt_transpose ha]
  simp only [retr]
  rw [← h2, two_smul]
  noncomm_ring

/-- Proof of Lemma B.2: the expansion of `ℰ(Retr_a(ζ)) - ℰ(a)`, with
`M = C^{1/2} H(a) C^{1/2}` and `D = e^{W/2} - I`. -/
theorem retraction_expansion (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (u : Vec d) {W M D : Mat d} (hW : W.IsSymm)
    (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
    (hD : D = NormedSpace.exp ((1 / 2 : ℝ) • W) - 1) :
    objective V (retr a u W) - objective V a ≤ -inner ℝ (score V a) u + (M * D).trace
      - 1 / 2 * W.trace + β / 2 * ‖u‖ ^ 2 + β * Λ / 2 * frobSq D := by
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hp := retr_posDef ha u hW
  have hDs : Dᵀ = D := hD ▸ half_exp_isSymm hW
  have key := expected_upper h a.1 u (CFC.sqrt a.2) (CFC.sqrt a.2 * D)
  have e : (a.1 + u, (CFC.sqrt a.2 + CFC.sqrt a.2 * D) * (CFC.sqrt a.2 + CFC.sqrt a.2 * D)ᵀ) =
      retr a u W := by
    refine Prod.ext rfl ?_
    have h2 := (half_exp_identities hW hD).2
    rw [eq_sub_iff_add_eq] at h2
    rw [Matrix.transpose_add, Matrix.transpose_mul, hDs, OptimumAux.sqrt_transpose ha]
    simp only [retr]
    rw [← h2, two_smul]
    noncomm_ring
  rw [e, OptimumAux.sqrt_mul_transpose ha, trace_factor (OptimumAux.sqrt_transpose ha) hDs,
    ← hM] at key
  change _ ≤ ∫ θ, V θ ∂law a - _ + _ + _ at key
  have hl : Real.log (retr a u W).2.det = Real.log a.2.det + W.trace := by
    obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
    rw [trace_diag h2]
    exact (RetractionAux.setup ha u h1 h2 0).2.2.1
  have h2 := mul_le_mul_of_nonneg_left (frobSq_sqrt_mul_le ha hΛ D)
    (half_pos (h.pos.trans_le h.le)).le
  rw [hc _ hp, hc a ha, energy, energy, hl]
  linarith

/-- Proof of Lemma B.2: the remainder after the linear term `⟨grad ℰ(a), ζ⟩_a`. -/
theorem retraction_remainder (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (u : Vec d) {W M D : Mat d} (hW : W.IsSymm)
    (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
    (hD : D = NormedSpace.exp ((1 / 2 : ℝ) • W) - 1) :
    metricInner a (gradOf a (score V a) (meanHess V a)) (u, CFC.sqrt a.2 * W * CFC.sqrt a.2) =
        -inner ℝ (score V a) u + 1 / 2 * ((M - 1) * W).trace ∧
      objective V (retr a u W) - objective V a
          - metricInner a (gradOf a (score V a) (meanHess V a))
            (u, CFC.sqrt a.2 * W * CFC.sqrt a.2) ≤
        (M * (D - (1 / 2 : ℝ) • W)).trace + β * Λ / 2 * frobSq D + β / 2 * ‖u‖ ^ 2 := by
  have e : metricInner a (gradOf a (score V a) (meanHess V a))
      (u, CFC.sqrt a.2 * W * CFC.sqrt a.2) =
      -inner ℝ (score V a) u + 1 / 2 * ((M - 1) * W).trace := by
    rw [← slope_eq ha, slope, hM]; ring
  refine ⟨e, ?_⟩
  have := retraction_expansion h ha hΛ u hW hM hD
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  linarith

/-- Proof of Lemma B.2: the matrix terms of the remainder, for `M ≼ L I` and `‖W‖ ≤ 1`. -/
theorem retraction_trace_bound {W M D : Mat d} {L : ℝ} (hL : 0 ≤ L) (hW : W.IsSymm)
    (hM : M ≤ L • (1 : Mat d)) (hD : D = NormedSpace.exp ((1 / 2 : ℝ) • W) - 1)
    (hW₁ : (-1 : ℝ) • (1 : Mat d) ≤ W) (hW₂ : W ≤ (1 : ℝ) • (1 : Mat d)) :
    (M * (D - (1 / 2 : ℝ) • W)).trace + L / 2 * frobSq D ≤
        L / 2 * (NormedSpace.exp W - 1 - W).trace ∧
      L / 2 * (NormedSpace.exp W - 1 - W).trace ≤ L / 2 * frobSq W := by
  obtain ⟨p, e⟩ := half_exp_identities hW hD
  have hDs : Dᵀ = D := hD ▸ half_exp_isSymm hW
  constructor
  · have := trace_mul_mono hM p
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at this
    rw [← e, frobSq_eq_trace, hDs, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    linarith
  · gcongr
    obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
    rw [smul_one_le_diag_iff h1 h2] at hW₁
    rw [diag_le_smul_one_iff h1 h2] at hW₂
    rw [exp_diag h1, frobSq_diag h2, ← DescentAux.dg_one h1]
    rw [DescentAux.dg_sub, DescentAux.dg_sub, trace_diag h2]
    exact Finset.sum_le_sum fun i _ => Scalar.exp_remainder (abs_le.2 ⟨hW₁ i, hW₂ i⟩)

/-- Proof of Lemma B.2: `β ‖u‖² ≤ L uᵀ C⁻¹ u` with `L = β Λ`. -/
theorem mean_norm_bound {C : Mat d} (hC : C.PosDef) (hΛ0 : 0 < Λ) (hΛ : C ≤ Λ • (1 : Mat d))
    (hβ : 0 ≤ β) (u : Vec d) : β * ‖u‖ ^ 2 ≤ β * Λ * inner ℝ u (act C⁻¹ u) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (DescentAux.norm_sq_le hC hΛ0 hΛ u) hβ

/-! ## Lemma B.3 -/

/-- Proof of Lemma B.3: for the tangent vector `-Δt grad ℰ(a)`, the matrix `W` of Lemma B.2 is
`Δt (I - C^{1/2} H C^{1/2})`, and the Riemannian step is the retraction of this vector. -/
theorem riemStep_eq_retr {a : Param d} (ha : a.2.PosDef) (g : Vec d) (H : Mat d) :
    (CFC.sqrt a.2)⁻¹ * (-(τ • gradOf a g H)).2 * (CFC.sqrt a.2)⁻¹ =
        τ • (1 - CFC.sqrt a.2 * H * CFC.sqrt a.2) ∧
      riemStep τ g H a = retr a (-(τ • gradOf a g H)).1
        ((CFC.sqrt a.2)⁻¹ * (-(τ • gradOf a g H)).2 * (CFC.sqrt a.2)⁻¹) := by
  have hu : IsUnit (CFC.sqrt a.2).det := (sqrt_posDef ha).det_pos.ne'.isUnit
  have e : (CFC.sqrt a.2)⁻¹ * (-(τ • gradOf a g H)).2 * (CFC.sqrt a.2)⁻¹ =
      τ • (1 - CFC.sqrt a.2 * H * CFC.sqrt a.2) := by
    have h1 : (-(τ • gradOf a g H)).2 =
        CFC.sqrt a.2 * (τ • (1 - CFC.sqrt a.2 * H * CFC.sqrt a.2)) * CFC.sqrt a.2 := by
      have h2 := sqrt_mul_sqrt ha
      set R := CFC.sqrt a.2
      calc (-(τ • gradOf a g H)).2 = -(τ • (a.2 * H * a.2 - a.2)) := rfl
        _ = _ := by
          rw [← h2, ← smul_neg, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          noncomm_ring
    rw [h1, Matrix.mul_assoc (CFC.sqrt a.2), Matrix.nonsing_inv_mul_cancel_left _ _ hu,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  refine ⟨e, ?_⟩
  rw [e]
  refine Prod.ext ?_ rfl
  change a.1 + τ • act a.2 g = a.1 + -(τ • -act a.2 g)
  rw [smul_neg, neg_neg]

/-- Proof of Lemma B.3: `‖W‖ ≤ L Δt ≤ 1/2` for `W = Δt (I - M)` and `0 ≼ M ≼ L I`. -/
theorem riem_tangent_bound {M : Mat d} {L : ℝ} (hL : 1 ≤ L) (h0 : 0 ≤ M)
    (hM : M ≤ L • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (2 * L)⁻¹) :
    (-(L * τ)) • (1 : Mat d) ≤ τ • (1 - M) ∧ τ • (1 - M) ≤ (L * τ) • (1 : Mat d) ∧
      L * τ ≤ 1 / 2 := by
  have h1 : L * τ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hτ' (zero_le_one.trans hL)
    rwa [mul_inv, mul_left_comm, mul_inv_cancel₀ (by linarith), mul_one, ← one_div] at this
  have h2 := NormalAux.smul_mono hτ.le hM
  have h3 := NormalAux.smul_mono hτ.le h0
  rw [smul_smul, mul_comm τ L] at h2
  rw [smul_zero] at h3
  have h4 : (0 : Mat d) ≤ τ • 1 := by simpa using NormalAux.smul_one_mono (d := d) hτ.le
  rw [smul_sub]
  refine ⟨?_, ?_, h1⟩
  · rw [neg_smul, neg_le_sub_iff_le_add]
    exact h2.trans (le_add_of_nonneg_left h4)
  · exact (sub_le_self _ h3).trans (NormalAux.smul_one_mono (by nlinarith))

/-- Proof of Lemma B.3: `ℰ(a₊) ≤ ℰ(a) - Δt (1 - L Δt) ‖grad ℰ(a)‖²_a`. -/
theorem riemUpdate_descent_step (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (hτ : 0 < τ) (hτ' : τ ≤ (2 * (β * Λ))⁻¹) :
    objective V (riemUpdate V τ a) ≤
      objective V a - τ * (1 - β * Λ * τ) * gradNormSq V a := by
  have hβ : 0 < β := h.pos.trans_le h.le
  have hH0 := NormalAux.meanHess_nonneg h a
  obtain ⟨m0, m1⟩ := conj_sqrt_bounds ha hΛ hH0 (meanHess_bounds h a).2 hβ.le
  obtain ⟨w1, w2, w3⟩ := riem_tangent_bound hL m0 m1 hτ hτ'
  obtain ⟨e1, e2⟩ := riemStep_eq_retr (τ := τ) ha (score V a) (meanHess V a)
  set M := CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 with hM
  have hMs : M.IsSymm := CovarianceAux.isSymm_conj ha (meanHess_isSymm h a)
  have hWs : (τ • (1 - M)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, hMs.eq, Matrix.transpose_one]
  have key := retraction_upper h ha hΛ hL (-(τ • gradOf a (score V a) (meanHess V a))).1 hWs
    ((NormalAux.smul_one_mono (by linarith)).trans w1)
    (w2.trans (NormalAux.smul_one_mono (by linarith)))
  rw [← e1, ← e2, e1] at key
  have hu : (-(τ • gradOf a (score V a) (meanHess V a))).1 = τ • act a.2 (score V a) := by
    change -(τ • -act a.2 (score V a)) = _
    rw [smul_neg, neg_neg]
  have hf : frobSq (τ • (1 - M)) = τ ^ 2 * frobSq (1 - M) := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have ht : ((M - 1) * τ • (1 - M)).trace = -τ * frobSq (1 - M) := by
    rw [frobSq_eq_trace, Matrix.transpose_sub, hMs.eq, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.trace_smul, ← neg_sub 1 M, Matrix.neg_mul, Matrix.trace_neg, smul_eq_mul]
    ring
  have hg : gradNormSq V a =
      inner ℝ (score V a) (act a.2 (score V a)) + frobSq (1 - M) / 2 := rfl
  have hs : slope V a (τ • act a.2 (score V a)) (τ • (1 - M)) = -τ * gradNormSq V a := by
    rw [slope, ← hM, ht, inner_smul_right, hg]; ring
  rw [hu, hs, DescentAux.inner_step ha, hf] at key
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hp : (riemUpdate V τ a).2.PosDef := riemStep_posDef (m := a.1) ha (meanHess_isSymm h a)
  change energy V (riemUpdate V τ a) ≤ _ at key
  rw [hc _ hp, hc a ha]
  have e3 : β * Λ * (τ ^ 2 * inner ℝ (score V a) (act a.2 (score V a)) +
      τ ^ 2 * frobSq (1 - M) / 2) = τ * (β * Λ * τ) * gradNormSq V a := by rw [hg]; ring
  linarith
/-! ## Lemmas B.4 and B.5 -/

namespace GlobalProofStepsAux

/-- `B = (1 + Δt)^{1/2} (I + Δt M)^{-1/2}` in an eigenbasis of `M`. -/
theorem factor_diag {U : Mat d} {μ : Fin d → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (hτ : 0 < τ)
    (hμ : ∀ i, 0 ≤ μ i) : √(1 + τ) • (CFC.sqrt (1 + τ • DescentAux.dg U μ))⁻¹ =
      DescentAux.dg U fun i => √((1 + τ) / (1 + τ * μ i)) := by
  have hp : ∀ i, 0 < 1 + τ * μ i := fun i => by have := hμ i; positivity
  nth_rw 1 [← DescentAux.dg_one h1]
  rw [DescentAux.dg_smul, dg_add, sqrt_diag h2 fun i => (hp i).le,
    dg_inv h1 h2 fun i => (Real.sqrt_pos.2 (hp i)).ne', DescentAux.dg_smul]
  congr 1; ext i
  rw [Real.sqrt_div (by linarith), div_eq_mul_inv]

theorem exists_factor {a : Param d} (ha : a.2.PosDef) {H M B : Mat d} (hH : 0 ≤ H) (hτ : 0 < τ)
    (hM : M = CFC.sqrt a.2 * H * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    ∃ (U : Mat d) (μ : Fin d → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ M = DescentAux.dg U μ ∧
      (∀ i, 0 ≤ μ i) ∧ B = DescentAux.dg U fun i => √((1 + τ) / (1 + τ * μ i)) := by
  obtain ⟨U, μ, h1, h2, h3⟩ := exists_diag
    (CovarianceAux.isSymm_conj ha (SpectralAux.transpose_eq (Matrix.nonneg_iff_posSemidef.1 hH)))
  have hμ := conj_diag ha hH h1 h2 h3
  exact ⟨U, μ, h1, h2, hM.trans h3, hμ, by rw [hB, hM, h3, factor_diag h1 h2 hτ hμ]⟩

end GlobalProofStepsAux

/-- Proof of Lemma B.4: `C₊ = C^{1/2} B² C^{1/2}` for `B = (1 + Δt)^{1/2} (I + Δt M)^{-1/2}`,
`M = C^{1/2} H C^{1/2}`. The matrix `B` is symmetric. -/
theorem bregStep_cov_factor {a : Param d} (ha : a.2.PosDef) (g : Vec d) {H M B : Mat d}
    (hH : 0 ≤ H) (hτ : 0 < τ) (hM : M = CFC.sqrt a.2 * H * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    Bᵀ = B ∧ (bregStep τ g H a).2 = CFC.sqrt a.2 * B ^ 2 * CFC.sqrt a.2 := by
  obtain ⟨U, μ, h1, h2, h3, hμ, h4⟩ := exists_factor ha hH hτ hM hB
  refine ⟨h4 ▸ (DescentAux.dg_isSymm U _).eq, ?_⟩
  rw [DescentAux.breg_cov ha h1 h2 hτ (hM.symm.trans h3) hμ, sq, h4, DescentAux.dg_mul h2]
  congr 3; ext i
  have := hμ i
  exact (Real.mul_self_sqrt (by positivity)).symm

namespace GlobalProofStepsAux

theorem step_eq {a : Param d} (ha : a.2.PosDef) (g : Vec d) {H M B : Mat d}
    (hH : 0 ≤ H) (hτ : 0 < τ) (hM : M = CFC.sqrt a.2 * H * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    bregStep τ g H a = (a.1 + τ • act a.2 g, CFC.sqrt a.2 * B * (CFC.sqrt a.2 * B)ᵀ) := by
  obtain ⟨h1, h2⟩ := bregStep_cov_factor ha g hH hτ hM hB
  refine Prod.ext rfl (h2.trans ?_)
  rw [Matrix.transpose_mul, h1, (posDef_isSymm (sqrt_posDef ha)).eq, sq]
  simp only [Matrix.mul_assoc]

theorem factor_sub {R B : Mat d} : R * B = R + R * (B - 1) := by
  rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

end GlobalProofStepsAux

/-- Proof of Lemma B.4: the coupling `X = m + C^{1/2} Z`, `Y = m + Δt C g + C^{1/2} B Z`. -/
theorem bregStep_coupling {a : Param d} (ha : a.2.PosDef) (g : Vec d) {H M B : Mat d}
    (hH : 0 ≤ H) (hτ : 0 < τ) (hM : M = CFC.sqrt a.2 * H * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    law a = (stdG d).map (fun z => a.1 + act (CFC.sqrt a.2) z) ∧
      law (bregStep τ g H a) = (stdG d).map
        fun z => a.1 + τ • act a.2 g + act (CFC.sqrt a.2 * B) z := by
  refine ⟨KLAux.law_eq_map a, ?_⟩
  rw [step_eq ha g hH hτ hM hB, law_factor]

/-- Proof of Lemma B.4: `E[∇V(X)ᵀ (Y - X)] = -Δt gᵀ C g + tr(M D)` with `D = B - I`. -/
theorem bregUpdate_pairing (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) {M B : Mat d}
    (hτ : 0 < τ) (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    ∫ z, inner ℝ (gradient V (a.1 + act (CFC.sqrt a.2) z))
        (a.1 + τ • act a.2 (score V a) + act (CFC.sqrt a.2 * B) z
          - (a.1 + act (CFC.sqrt a.2) z)) ∂stdG d =
      -τ * inner ℝ (score V a) (act a.2 (score V a)) + (M * (B - 1)).trace := by
  have hBs := (bregStep_cov_factor ha (score V a) (NormalAux.meanHess_nonneg h a) hτ hM hB).1
  have := integral_gradient_pairing h a.1 (τ • act a.2 (score V a)) (CFC.sqrt a.2)
    (CFC.sqrt a.2 * (B - 1))
  rw [OptimumAux.sqrt_mul_transpose ha, trace_factor (OptimumAux.sqrt_transpose ha)
    (by rw [Matrix.transpose_sub, hBs, Matrix.transpose_one]), ← hM, inner_smul_right] at this
  simp only [factor_sub (B := B), ExpansionAux.shift_eq]
  rw [this]; ring

/-- Proof of Lemma B.4: `E[‖Y - X‖²] ≤ Λ (Δt² gᵀ C g + ‖D‖_F²)` with `D = B - I`. -/
theorem bregStep_displacement {a : Param d} (ha : a.2.PosDef) (hΛ0 : 0 < Λ)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (g : Vec d) (B : Mat d) :
    ∫ z, ‖a.1 + τ • act a.2 g + act (CFC.sqrt a.2 * B) z - (a.1 + act (CFC.sqrt a.2) z)‖ ^ 2
        ∂stdG d ≤ Λ * (τ ^ 2 * inner ℝ g (act a.2 g) + frobSq (B - 1)) := by
  simp only [factor_sub (B := B), ExpansionAux.shift_eq]
  rw [integral_norm_sq_affine]
  have h1 := DescentAux.norm_sq_le ha hΛ0 hΛ (τ • act a.2 g)
  rw [DescentAux.inner_step ha] at h1
  have h2 := frobSq_sqrt_mul_le ha hΛ (B - 1)
  linarith

/-- Proof of Lemma B.4: the entropy difference is `-log det B`. -/
theorem bregStep_entropy {a : Param d} (ha : a.2.PosDef) (g : Vec d) {H M B : Mat d}
    (hH : 0 ≤ H) (hτ : 0 < τ) (hM : M = CFC.sqrt a.2 * H * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    -(1 / 2) * Real.log (bregStep τ g H a).2.det - -(1 / 2) * Real.log a.2.det =
      -Real.log B.det := by
  have hp : (bregStep τ g H a).2.PosDef := (bregStep_inv (m := a.1) ha hH hτ).1
  have e : (bregStep τ g H a).2.det = a.2.det * B.det ^ 2 := by
    rw [(bregStep_cov_factor ha g hH hτ hM hB).2, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow,
      mul_right_comm, ← Matrix.det_mul, sqrt_mul_sqrt ha]
  have hB0 : B.det ^ 2 ≠ 0 := fun h0 => hp.det_pos.ne' (by rw [e, h0, mul_zero])
  rw [e, Real.log_mul ha.det_pos.ne' hB0, Real.log_pow]
  push_cast; ring

/-- (B.4): the preliminary descent estimate of the Bregman update, with `D = B - I`. -/
theorem bregUpdate_descent_preliminary (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (hτ : 0 < τ) {M B : Mat d}
    (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) :
    objective V (bregUpdate V τ a) - objective V a ≤
      -τ * (1 - β * Λ * τ / 2) * inner ℝ (score V a) (act a.2 (score V a)) + (M * (B - 1)).trace
        - Real.log B.det + β * Λ / 2 * frobSq (B - 1) := by
  have hH0 := NormalAux.meanHess_nonneg h a
  have hβ : 0 < β := h.pos.trans_le h.le
  have hΛ0 : 0 < Λ := (mul_pos_iff_of_pos_left hβ).1 (one_pos.trans_le hL)
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hpos : (bregUpdate V τ a).2.PosDef := (bregStep_inv (m := a.1) ha hH0 hτ).1
  have hBs := (bregStep_cov_factor ha (score V a) hH0 hτ hM hB).1
  have key := expected_upper h a.1 (τ • act a.2 (score V a)) (CFC.sqrt a.2)
    (CFC.sqrt a.2 * (B - 1))
  rw [OptimumAux.sqrt_mul_transpose ha, trace_factor (OptimumAux.sqrt_transpose ha)
    (by rw [Matrix.transpose_sub, hBs, Matrix.transpose_one]), ← hM, inner_smul_right,
    ← factor_sub, ← step_eq ha (score V a) hH0 hτ hM hB] at key
  change ∫ θ, V θ ∂law (bregUpdate V τ a) ≤ ∫ θ, V θ ∂law a - _ + _ + _ at key
  have he : _ = -Real.log B.det := bregStep_entropy ha (score V a) hH0 hτ hM hB
  change -(1 / 2) * Real.log (bregUpdate V τ a).2.det - _ = _ at he
  have h1 := DescentAux.norm_sq_le ha hΛ0 hΛ (τ • act a.2 (score V a))
  rw [DescentAux.inner_step ha] at h1
  have h2 := frobSq_sqrt_mul_le ha hΛ (B - 1)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (half_pos hβ).le
  rw [hc _ hpos, hc a ha, energy, energy]
  linarith

/-- (B.7): for eigenvalues `μ_i` of `M = C^{1/2} H C^{1/2}`, the ratios
`r_i = (1 + Δt)/(1 + Δt μ_i)` are the eigenvalues of `C^{-1/2} C₊ C^{-1/2}`, and
`KL(ρ₊ ‖ ρ) = Δt²/2 gᵀ C g + ½ Σ (r_i - 1 - log r_i)`. -/
theorem bregStep_kl_formula {a : Param d} (ha : a.2.PosDef) (g : Vec d) {H U : Mat d}
    {μ : Fin d → ℝ} (hH : 0 ≤ H) (hτ : 0 < τ) (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hM : CFC.sqrt a.2 * H * CFC.sqrt a.2 = U * Matrix.diagonal μ * Uᵀ) :
    (CFC.sqrt a.2)⁻¹ * (bregStep τ g H a).2 * (CFC.sqrt a.2)⁻¹ =
        U * Matrix.diagonal (fun i => (1 + τ) / (1 + τ * μ i)) * Uᵀ ∧
      (klDiv (law (bregStep τ g H a)) (law a)).toReal =
        τ ^ 2 / 2 * inner ℝ g (act a.2 g) + 1 / 2 *
          ∑ i, ((1 + τ) / (1 + τ * μ i) - 1 - Real.log ((1 + τ) / (1 + τ * μ i))) := by
  have hμ := conj_diag ha hH h1 h2 hM
  have hu : IsUnit (CFC.sqrt a.2).det := (sqrt_posDef ha).det_pos.ne'.isUnit
  constructor
  · rw [DescentAux.breg_cov ha h1 h2 hτ hM hμ, Matrix.mul_assoc (CFC.sqrt a.2),
      Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  · rw [DescentAux.breg_kl ha h1 h2 hτ hH hM hμ]; ring

/-- Proof of Lemma B.4, the last display: `B` and `M` have a common eigenbasis, with eigenvalues
`b_i = √((1 + Δt)/(1 + Δt μ_i))` and `μ_i`, and
`ℰ(a₊) - ℰ(a) ≤ -Δt/2 gᵀ C g - 1/(2Δt) Σ (b_i² - 1 - 2 log b_i) = -1/Δt KL(ρ₊ ‖ ρ)`. -/
theorem bregUpdate_descent_spectral (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹)
    {M B U : Mat d} {μ b : Fin d → ℝ}
    (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
    (hB : B = √(1 + τ) • (CFC.sqrt (1 + τ • M))⁻¹) (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (h3 : M = U * Matrix.diagonal μ * Uᵀ) (hb : ∀ i, b i = √((1 + τ) / (1 + τ * μ i))) :
    B = U * Matrix.diagonal b * Uᵀ ∧
      objective V (bregUpdate V τ a) - objective V a ≤
        -(τ / 2) * inner ℝ (score V a) (act a.2 (score V a))
          - 1 / (2 * τ) * ∑ i, (b i ^ 2 - 1 - 2 * Real.log (b i)) ∧
      -(τ / 2) * inner ℝ (score V a) (act a.2 (score V a))
          - 1 / (2 * τ) * ∑ i, (b i ^ 2 - 1 - 2 * Real.log (b i)) =
        -(1 / τ) * (klDiv (law (bregUpdate V τ a)) (law a)).toReal := by
  obtain rfl : b = fun i => √((1 + τ) / (1 + τ * μ i)) := funext hb
  have hH0 := NormalAux.meanHess_nonneg h a
  have hβ : 0 < β := h.pos.trans_le h.le
  have hμ := conj_diag ha hH0 h1 h2 (hM.symm.trans h3)
  have hr : ∀ i, 0 < (1 + τ) / (1 + τ * μ i) := fun i => by have := hμ i; positivity
  have hμL := (conj_sqrt_bounds ha hΛ hH0 (meanHess_bounds h a).2 hβ.le).2
  rw [← hM, h3, diag_le_smul_one_iff h1 h2] at hμL
  have hτL : τ * (β * Λ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hτ' (one_pos.trans_le hL).le
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hBd : B = DescentAux.dg U fun i => √((1 + τ) / (1 + τ * μ i)) := by
    rw [hB, h3]; exact factor_diag h1 h2 hτ hμ
  refine ⟨hBd, ?_, ?_⟩
  · have key := bregUpdate_descent_preliminary h ha hΛ hL hτ hM hB
    have hD : B - 1 = DescentAux.dg U fun i => √((1 + τ) / (1 + τ * μ i)) - 1 := by
      rw [hBd, ← DescentAux.dg_one h1, DescentAux.dg_sub]
    have ht : (M * (B - 1)).trace = ∑ i, μ i * (√((1 + τ) / (1 + τ * μ i)) - 1) := by
      rw [hD, h3, DescentAux.dg_mul h2, trace_diag h2]
    have hl : Real.log B.det = ∑ i, Real.log √((1 + τ) / (1 + τ * μ i)) := by
      rw [hBd, DescentAux.dg_det h1, Real.log_prod fun i _ => (Real.sqrt_pos.2 (hr i)).ne']
    rw [ht, hl, hD, frobSq_diag h2] at key
    have hs : ∑ i, μ i * (√((1 + τ) / (1 + τ * μ i)) - 1)
        - ∑ i, Real.log √((1 + τ) / (1 + τ * μ i))
        + β * Λ / 2 * ∑ i, (√((1 + τ) / (1 + τ * μ i)) - 1) ^ 2 ≤
        -(1 / (2 * τ)) * ∑ i, (√((1 + τ) / (1 + τ * μ i)) ^ 2 - 1
          - 2 * Real.log √((1 + τ) / (1 + τ * μ i))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Scalar.bregman_descent hτ hL hτL (hμ i) (hμL i)
    have hX := mul_le_mul_of_nonneg_right hτL
      (mul_nonneg hτ.le (DescentAux.inner_nonneg ha (score V a)))
    linarith
  · rw [bregUpdate, (bregStep_kl_formula ha (score V a) hH0 hτ h1 h2 (hM.symm.trans h3)).2]
    have : ∀ i, √((1 + τ) / (1 + τ * μ i)) ^ 2 - 1 - 2 * Real.log √((1 + τ) / (1 + τ * μ i)) =
        (1 + τ) / (1 + τ * μ i) - 1 - Real.log ((1 + τ) / (1 + τ * μ i)) := fun i => by
      rw [Real.sq_sqrt (hr i).le, Real.log_sqrt (hr i).le]; ring
    simp only [this]
    field_simp
    ring

/-! ## Proof of Theorem 3.4 for an arbitrary initial covariance -/

section
variable [NeZero d]

/-- Proof of Theorem 3.4: `C₀ ≽ ζ₀ C⋆ ≽ (ζ₀/β_P) P` for every `P ≻ 0`, with
`ζ₀ = min {1, λ₀}`. -/
theorem init_cov_lower (hV : UniformCurvature V) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) {P : Mat d} (hP : P.PosDef) :
    min 1 (lambdaMinRel opt.2 a.2) • opt.2 ≤ a.2 ∧
      (min 1 (lambdaMinRel opt.2 a.2) / betaRel V P) • P ≤
        min 1 (lambdaMinRel opt.2 a.2) • opt.2 := by
  obtain ⟨l1, l2⟩ := MainAux.lambdaMinRel_spec ho.posDef ha
  have hS : IsUnit (CFC.sqrt P).det := (sqrt_posDef hP).det_pos.ne'.isUnit
  have hb := (MainAux.optimal_bounds (normalized_pull hV hP 0)
    (isOptimal_pull (b := 0) hS hV.contDiff ho)).1
  have h1 : (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹ᵀ = 1 := by
    have h2 : (CFC.sqrt P)ᵀ = CFC.sqrt P := posDef_isSymm (sqrt_posDef hP)
    rw [Matrix.transpose_nonsing_inv, h2]
    nth_rw 2 [← sqrt_mul_sqrt hP]
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul, Matrix.mul_nonsing_inv _ hS]
  rw [← h1, AffineAux.smul_conj] at hb
  have hb := (AffineAux.conj_le_iff hS).1 hb
  refine ⟨(MainAux.smul_mono_left ho.posDef.posSemidef.nonneg (min_le_right _ _)).trans l2, ?_⟩
  rw [div_eq_mul_inv, mul_smul]
  exact MainAux.smul_mono_right hb (lt_min one_pos l1).le

namespace GlobalProofStepsAux

theorem init_lower (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) : 0 < min 1 (lambdaMinRel opt.2 a.2) ∧
      (min 1 (lambdaMinRel opt.2 a.2) / β) • (1 : Mat d) ≤ a.2 := by
  obtain ⟨l1, l2⟩ := MainAux.lambdaMinRel_spec ho.posDef ha
  have hz := lt_min one_pos l1
  refine ⟨hz, ?_⟩
  rw [div_eq_mul_inv, mul_smul]
  exact (MainAux.smul_mono_right (MainAux.optimal_bounds h ho).1 hz.le).trans
    ((MainAux.smul_mono_left ho.posDef.posSemidef.nonneg (min_le_right _ _)).trans l2)

end GlobalProofStepsAux

/-- (A.1): in normalized coordinates, `C₀⁻¹ ≼ β ζ₀⁻¹ I`, and
`q(t)/β I ≼ C_t ≼ 1/(α (1 - e^{-t})) I` for every `t > 0`. -/
theorem flow_arbitrary_cov_bounds (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) :
    (a 0).2⁻¹ ≤ (β * (min 1 (lambdaMinRel opt.2 (a 0).2))⁻¹) • (1 : Mat d) ∧
      ∀ t, 0 < t →
        (recoveryRate (min 1 (lambdaMinRel opt.2 (a 0).2)) t / β) • (1 : Mat d) ≤ (a t).2 ∧
          (a t).2 ≤ (1 / (α * (1 - Real.exp (-t)))) • (1 : Mat d) := by
  have hβ := h.pos.trans_le h.le
  have h0 := hf.posDef 0 le_rfl
  obtain ⟨hz, hb⟩ := init_lower h ho h0
  constructor
  · have := inv_anti (NormalAux.smul_one_posDef (div_pos hz hβ)) hb
    rwa [NormalAux.smul_one_inv (div_pos hz hβ), inv_div, div_eq_mul_inv] at this
  · intro t ht
    have he : Real.exp (-t) < 1 := by simpa using ht
    have hα' : 0 < α * (1 - Real.exp (-t)) := mul_pos h.pos (by linarith)
    constructor
    · refine le_trans (le_of_eq ?_) (flow_cov_lower h hf (div_pos hz hβ) hb ht.le)
      rw [recoveryRate, mul_div_cancel₀ _ hβ.ne', div_mul_eq_mul_div, div_right_comm]
    · rw [one_div]
      refine NormalAux.le_of_inv_ge (hf.posDef t ht.le) hα'
        (le_trans ?_ (flow_precision_bounds h hf ht.le).1)
      exact le_add_of_nonneg_left (by
        simpa using NormalAux.smul_mono (Real.exp_pos (-t)).le h0.inv.posSemidef.nonneg)

/-- Proof of Theorem 3.4: `‖grad ℰ(a_t)‖² ≥ (2 - e^{-t}) q(t)/κ_aff Δ(a_t)`, hence
`d/dt Δ(a_t) ≤ -(2 - e^{-t}) q(t)/κ_aff Δ(a_t)`, for every `t > 0`. -/
theorem flow_arbitrary_dissipation (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ} (ht : 0 < t) :
    (2 - Real.exp (-t)) * recoveryRate (min 1 (lambdaMinRel opt.2 (a 0).2)) t / kappaAff V
        * gap V opt (a t) ≤ gradNormSq V (a t) ∧
      HasDerivAt (fun s => gap V opt (a s)) (-gradNormSq V (a t)) t ∧
      -gradNormSq V (a t) ≤ -((2 - Real.exp (-t))
        * recoveryRate (min 1 (lambdaMinRel opt.2 (a 0).2)) t / kappaAff V) * gap V opt (a t) := by
  obtain ⟨α', β', h'⟩ := AffineAux.normalized hV
  have hd := (NormalAux.gap_deriv h' opt hf t ht.le).hasDerivAt (Ici_mem_nhds ht)
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hα := h.pos
  have hβ := h.pos.trans_le h.le
  have hp := hf.posDef t ht.le
  have h0 := hf.posDef 0 le_rfl
  have ho' := isOptimal_pull (b := 0) hS hV.contDiff ho
  have hf' := isFlow_pull (b := 0) hS hV hf
  obtain ⟨b1, b2⟩ := (flow_arbitrary_cov_bounds h ho' hf').2 t ht
  have e1 : lambdaMinRel (pullA S 0 opt).2 (pullA S 0 (a 0)).2 = lambdaMinRel opt.2 (a 0).2 :=
    lambdaMinRel_pull hS _ _
  have hz : 0 < min 1 (lambdaMinRel opt.2 (a 0).2) :=
    lt_min one_pos (MainAux.lambdaMinRel_spec ho.posDef h0).1
  rw [e1] at b1
  have hq := (recoveryRate_deriv hz (min_le_left _ _) ht.le).2.1
  have he : Real.exp (-t) < 1 := by simpa using ht
  have he' := Real.exp_pos (-t)
  have hα' : 0 < α * (1 - Real.exp (-t)) := mul_pos hα (by linarith)
  have g1 := gradient_domination h ho' (div_pos hq hβ)
    (by rw [one_div]; exact inv_anti₀ hα' (by nlinarith)) b1 b2
  rw [gradNormSq_pull hS hV hp, gap_pull hS hV.contDiff ho.posDef hp, one_div, inv_inv] at g1
  have e2 : (2 - Real.exp (-t)) * recoveryRate (min 1 (lambdaMinRel opt.2 (a 0).2)) t / kappaAff V =
      recoveryRate (min 1 (lambdaMinRel opt.2 (a 0).2)) t / β
        * (α + α * (1 - Real.exp (-t))) := by
    rw [← hκ]; field_simp; ring
  rw [e2]
  exact ⟨g1, hd, by linarith⟩

/-- Proof of Theorem 3.4:
`Δ(a_t) ≤ Δ(a₀) exp[-(2/κ_aff) (t - log(1/ζ₀) - 1/2)]` with `ζ₀ = min {1, λ₀}`. -/
theorem flow_arbitrary_exp_rate (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ} (ht : 0 ≤ t) :
    gap V opt (a t) ≤ gap V opt (a 0) * Real.exp (-(2 / kappaAff V) *
      (t - Real.log (1 / min 1 (lambdaMinRel opt.2 (a 0).2)) - 1 / 2)) := by
  have hκ : 0 < kappaAff V := one_pos.trans_le (one_le_kappaAff hV)
  have h0 := hf.posDef 0 le_rfl
  have hz : 0 < min 1 (lambdaMinRel opt.2 (a 0).2) :=
    lt_min one_pos (MainAux.lambdaMinRel_spec ho.posDef h0).1
  have hz' := min_le_left 1 (lambdaMinRel opt.2 (a 0).2)
  have hG := NormalAux.gap_nonneg ho h0
  refine (flow_arbitrary_init hV ho hf ht).trans ?_
  set ζ := min 1 (lambdaMinRel opt.2 (a 0).2)
  have hx : 0 < ζ * Real.exp t := by positivity
  have h2 : (1 + ζ * (Real.exp t - 1)) ^ (-2 / kappaAff V) ≤
      (ζ * Real.exp t) ^ (-2 / kappaAff V) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hκ.le)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos hx, Real.log_mul hz.ne' (Real.exp_pos t).ne', Real.log_exp, one_div ζ,
    Real.log_inv, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ## Proof of Theorem 4.2 -/

/-- Proof of Theorem 4.2, in normalized coordinates: `λ₀ C⋆ ≼ C₀ ≼ λ₀^max C⋆`,
`β⁻¹ I ≼ C⋆ ≼ α⁻¹ I`, and `(λ₀/β) I ≼ C₀ ≼ (λ₀^max/α) I`. -/
theorem init_cov_bounds (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) :
    (lambdaMinRel opt.2 a.2 • opt.2 ≤ a.2 ∧ a.2 ≤ lambdaMaxRel opt.2 a.2 • opt.2) ∧
      (β⁻¹ • (1 : Mat d) ≤ opt.2 ∧ opt.2 ≤ α⁻¹ • (1 : Mat d)) ∧
      (lambdaMinRel opt.2 a.2 / β) • (1 : Mat d) ≤ a.2 ∧
        a.2 ≤ (lambdaMaxRel opt.2 a.2 / α) • (1 : Mat d) := by
  obtain ⟨l1, l2⟩ := MainAux.lambdaMinRel_spec ho.posDef ha
  have l3 := MainAux.lambdaMaxRel_spec ho.posDef ha
  have hb := MainAux.optimal_bounds h ho
  have l4 := l1.trans_le (MainAux.le_of_smul_le ho.posDef (l2.trans l3))
  refine ⟨⟨l2, l3⟩, hb, ?_, ?_⟩
  · rw [div_eq_mul_inv, mul_smul]; exact (MainAux.smul_mono_right hb.1 l1.le).trans l2
  · rw [div_eq_mul_inv, mul_smul]; exact l3.trans (MainAux.smul_mono_right hb.2 l4.le)

namespace GlobalProofStepsAux

theorem init_prec (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) : 0 < lambdaMinRel opt.2 a.2 ∧
      a.2⁻¹ ≤ (β * (lambdaMinRel opt.2 a.2)⁻¹) • (1 : Mat d) ∧
      a.2 ≤ (max 1 (lambdaMaxRel opt.2 a.2) / α) • (1 : Mat d) ∧
      α⁻¹ ≤ max 1 (lambdaMaxRel opt.2 a.2) / α := by
  have l1 := (MainAux.lambdaMinRel_spec ho.posDef ha).1
  obtain ⟨-, -, b1, b2⟩ := init_cov_bounds h ho ha
  have hβ := h.pos.trans_le h.le
  have := inv_anti (NormalAux.smul_one_posDef (div_pos l1 hβ)) b1
  rw [NormalAux.smul_one_inv (div_pos l1 hβ), inv_div, div_eq_mul_inv] at this
  refine ⟨l1, this, b2.trans (NormalAux.smul_one_mono
    (div_le_div_of_nonneg_right (le_max_right _ _) h.pos.le)), ?_⟩
  rw [← one_div]
  exact div_le_div_of_nonneg_right (le_max_left _ _) h.pos.le

end GlobalProofStepsAux

/-- Proof of Theorem 4.2: the iterated form of (B.3) for the Riemannian update, in normalized
coordinates with `Λ = max {1, λ₀^max}/α`. -/
theorem riem_iterate_precision (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) (hτ : 0 < τ)
    (hτ' : τ ≤ (β * (max 1 (lambdaMaxRel opt.2 a.2) / α))⁻¹) (n : ℕ) :
    ((riemUpdate V τ)^[n] a).2⁻¹ ≤ (β * ((lambdaMinRel opt.2 a.2)⁻¹ * Real.exp (-(n * τ))
        + (Real.exp 1 - 1) * τ * (1 - Real.exp (-(n * τ))) / (Real.exp τ - 1))) • (1 : Mat d) ∧
      (β * ((lambdaMinRel opt.2 a.2)⁻¹ * Real.exp (-(n * τ))
        + (Real.exp 1 - 1) * τ * (1 - Real.exp (-(n * τ))) / (Real.exp τ - 1))) • (1 : Mat d) ≤
      (β * ((lambdaMinRel opt.2 a.2)⁻¹ * Real.exp (-(n * τ)) + Real.exp 1 - 1)) • (1 : Mat d) := by
  obtain ⟨l1, p1, p2, p3⟩ := init_prec h ho ha
  have hβ := h.pos.trans_le h.le
  have hL := NormalAux.one_le_mul h p3
  have he1 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
  have hT : τ ≤ Real.exp τ - 1 := by linarith [Real.add_one_le_exp τ]
  have hT0 : 0 < Real.exp τ - 1 := hτ.trans_le hT
  have hC := riem_cov_le (a := fun n => (riemUpdate V τ)^[n] a) h.pos h.le ha
    (fun n => Function.iterate_succ_apply' _ _ _) (fun n => meanHess_bounds h _) p3 p2 hτ hτ'
  constructor
  · induction n with
    | zero => simpa using p1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hH0 := NormalAux.meanHess_nonneg h ((riemUpdate V τ)^[n] a)
      have hH := (meanHess_bounds h ((riemUpdate V τ)^[n] a)).2
      obtain ⟨-, b1, b2⟩ := scaled_conj_bounds (hC n).1 (hC n).2 hH0 hH (by linarith) hβ.le hτ hτ'
      refine (riemStep_inv_upper (g := score V _) (m := ((riemUpdate V τ)^[n] a).1) (hC n).1 hH0 hτ
        (b1.trans b2)).trans ((NormalAux.smul_mono (Real.exp_pos _).le (add_le_add ih
          (NormalAux.smul_mono (mul_nonneg he1 hτ.le) hH))).trans (le_of_eq ?_))
      rw [smul_smul, ← add_smul, smul_smul]
      congr 1
      have e1 : Real.exp (-(((n + 1 : ℕ) : ℝ) * τ)) = Real.exp (-τ) * Real.exp (-(n * τ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have e2 : Real.exp (-τ) = (Real.exp τ)⁻¹ := Real.exp_neg τ
      rw [e1, e2]
      have hE := Real.exp_pos τ
      generalize Real.exp (-(n * τ)) = E at *
      generalize Real.exp τ = T at *
      have := hT0.ne'
      field_simp
      ring
  · refine NormalAux.smul_one_mono ?_
    have hE : 0 ≤ 1 - Real.exp (-(n * τ)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by
      have : 0 ≤ n * τ := by positivity
      linarith))
    have h1 : (Real.exp 1 - 1) * τ * (1 - Real.exp (-(n * τ))) / (Real.exp τ - 1) ≤
        Real.exp 1 - 1 := by
      rw [div_le_iff₀ hT0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ he1
      nlinarith [Real.exp_pos (-(n * τ))]
    gcongr
    linarith

/-- Proof of Theorem 4.2: the iterated Bregman precision recursion, in normalized coordinates and
for every step size. -/
theorem breg_iterate_precision (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) (hτ : 0 < τ) (n : ℕ) :
    ((bregUpdate V τ)^[n] a).2⁻¹ ≤
      (β * (1 + (lambdaMinRel opt.2 a.2)⁻¹ * ((1 + τ) ^ n)⁻¹)) • (1 : Mat d) := by
  obtain ⟨l1, p1, p2, p3⟩ := init_prec h ho ha
  have hβ := h.pos.trans_le h.le
  have hC := breg_cov_le (a := fun n => (bregUpdate V τ)^[n] a) h.pos ha
    (fun n => Function.iterate_succ_apply' _ _ _) (fun n => (meanHess_bounds h _).1) p3 p2 hτ
  induction n with
  | zero =>
    refine p1.trans (NormalAux.smul_one_mono ?_)
    simp only [pow_zero, inv_one, mul_one]
    gcongr
    linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (bregStep_inv (g := score V _) (m := ((bregUpdate V τ)^[n] a).1) (hC n).1
      (NormalAux.meanHess_nonneg h _) hτ).2.le.trans ((NormalAux.smul_mono (by positivity)
        (add_le_add ih (NormalAux.smul_mono hτ.le (meanHess_bounds h _).2))).trans (le_of_eq ?_))
    rw [smul_smul, ← add_smul, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp
    ring

/-- (B.8): the covariance recovery `(3β)⁻¹ I ≼ C_n ≼ Λ I` for
`n ≥ n₀ = ⌈(2/Δt) log₊(1/λ₀)⌉`, in normalized coordinates with `Λ = max {1, λ₀^max}/α`. The upper
bound holds for every `n`. -/
theorem iterate_cov_recovery (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (s : Update) (ha : a.2.PosDef) (hτ : 0 < τ) (hτ' : τ ≤ match s with
      | .riemannian => (2 * (β * (max 1 (lambdaMaxRel opt.2 a.2) / α)))⁻¹
      | .bregman => (β * (max 1 (lambdaMaxRel opt.2 a.2) / α))⁻¹) (n : ℕ) :
    ((exactUpdate s V τ)^[n] a).2 ≤ (max 1 (lambdaMaxRel opt.2 a.2) / α) • (1 : Mat d) ∧
      (⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a.2))⌉₊ ≤ n →
        (1 / (3 * β)) • (1 : Mat d) ≤ ((exactUpdate s V τ)^[n] a).2) := by
  obtain ⟨l1, p1, p2, p3⟩ := init_prec h ho ha
  have hβ := h.pos.trans_le h.le
  have hL := NormalAux.one_le_mul h p3
  have hτ1 : τ ≤ (β * (max 1 (lambdaMaxRel opt.2 a.2) / α))⁻¹ := by
    cases s
    · exact hτ'.trans (inv_anti₀ (by linarith) (by linarith))
    · exact hτ'
  have hτ2 : τ ≤ 1 := hτ1.trans (inv_le_one_of_one_le₀ hL)
  have hn : ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a.2))⌉₊ ≤ n →
      Real.log (lambdaMinRel opt.2 a.2)⁻¹ ≤ n * (τ / 2) := fun hn => by
    have h1 := mul_le_mul_of_nonneg_right (Nat.ceil_le.1 hn) (half_pos hτ).le
    have h2 : 2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a.2)) * (τ / 2) =
        max 0 (Real.log (1 / lambdaMinRel opt.2 a.2)) := by field_simp
    rw [h2, one_div] at h1
    exact (le_max_right _ _).trans h1
  rw [one_div (3 * β)]
  cases s
  · have hC := riem_cov_le (a := fun n => (riemUpdate V τ)^[n] a) h.pos h.le ha
      (fun n => Function.iterate_succ_apply' _ _ _) (fun n => meanHess_bounds h _) p3 p2 hτ hτ1 n
    refine ⟨hC.2, fun h0 => NormalAux.ge_of_inv_le hC.1 (by positivity) ?_⟩
    obtain ⟨r1, r2⟩ := riem_iterate_precision h ho ha hτ hτ1 n
    refine (r1.trans r2).trans (NormalAux.smul_one_mono ?_)
    have h1 : (lambdaMinRel opt.2 a.2)⁻¹ * Real.exp (-(n * τ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _),
        ← Real.log_le_iff_le_exp (inv_pos.2 l1)]
      have : 0 ≤ n * τ := by positivity
      linarith [hn h0]
    rw [mul_comm 3 β]
    gcongr
    linarith [Real.exp_one_lt_three]
  · have hC := breg_cov_le (a := fun n => (bregUpdate V τ)^[n] a) h.pos ha
      (fun n => Function.iterate_succ_apply' _ _ _) (fun n => (meanHess_bounds h _).1) p3 p2 hτ n
    refine ⟨hC.2, fun h0 => NormalAux.ge_of_inv_le hC.1 (by positivity) ?_⟩
    refine (breg_iterate_precision h ho ha hτ n).trans (NormalAux.smul_one_mono ?_)
    have h1 : (lambdaMinRel opt.2 a.2)⁻¹ * ((1 + τ) ^ n)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity),
        ← Real.log_le_log_iff (inv_pos.2 l1) (by positivity), Real.log_pow]
      exact (hn h0).trans (by gcongr; exact half_le_log_one_add hτ.le hτ2)
    rw [mul_comm 3 β]
    gcongr
    linarith

/-- Proof of Theorem 4.2: for `n ≥ n₀`, `‖grad ℰ(a_n)‖² ≥ Δ(a_n)/(3 κ_aff)` and
`Δ(a_{n+1}) ≤ (1 - Δt/(24 κ_aff)) Δ(a_n)`. -/
theorem iterate_recovery_step (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) (hτ : 0 < τ) (hτ' : τ ≤ maxStep s V opt a₀)
    {n : ℕ} (hn : ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))⌉₊ ≤ n) :
    1 / (3 * kappaAff V) * gap V opt ((exactUpdate s V τ)^[n] a₀) ≤
        gradNormSq V ((exactUpdate s V τ)^[n] a₀) ∧
      gap V opt ((exactUpdate s V τ)^[n + 1] a₀) ≤
        (1 - τ / (24 * kappaAff V)) * gap V opt ((exactUpdate s V τ)^[n] a₀) := by
  have hκ0 : 0 < kappaAff V := one_pos.trans_le (one_le_kappaAff hV)
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hα := h.pos
  have hβ := hα.trans_le h.le
  obtain ⟨hp, hi⟩ := ConvergenceComplementsAux.iterate_pull hS hV s ha hτ n
  have ho' := isOptimal_pull (b := 0) hS hV.contDiff ho
  have ha' : (pullA S 0 a₀).2.PosDef := (pullA_posDef hS).2 ha
  have e1 : lambdaMinRel (pullA S 0 opt).2 (pullA S 0 a₀).2 = lambdaMinRel opt.2 a₀.2 :=
    lambdaMinRel_pull hS _ _
  have e2 : lambdaMaxRel (pullA S 0 opt).2 (pullA S 0 a₀).2 = lambdaMaxRel opt.2 a₀.2 :=
    lambdaMaxRel_pull hS _ _
  have hc := iterate_cov_recovery h ho' s ha' hτ (by
    rw [e2]
    cases s <;> (convert hτ' using 1; simp only [maxStep]; rw [← hκ]; congr 1; ring)) n
  rw [e1, e2, hi] at hc
  have hΛ : α⁻¹ ≤ max 1 (lambdaMaxRel opt.2 a₀.2) / α := e2 ▸ (init_prec h ho' ha').2.2.2
  have hΛ0 := (inv_pos.2 hα).trans_le hΛ
  have g1 := gradient_domination h ho' (by positivity) hΛ (hc.2 hn) hc.1
  rw [gradNormSq_pull hS hV hp, gap_pull hS hV.contDiff ho.posDef hp] at g1
  have hG := NormalAux.gap_nonneg ho hp
  have h1 : 1 / (3 * kappaAff V) * gap V opt ((exactUpdate s V τ)^[n] a₀) ≤
      gradNormSq V ((exactUpdate s V τ)^[n] a₀) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hG) g1
    calc 1 / (3 * kappaAff V) = 1 / (3 * β) * α := by rw [← hκ]; field_simp
      _ ≤ _ := by gcongr; linarith [inv_pos.2 hΛ0]
  refine ⟨h1, (iterate_descent hV ho s ha hτ hτ' n).trans ?_⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τ / 8)
  have e3 : τ / 8 * (1 / (3 * kappaAff V) * gap V opt ((exactUpdate s V τ)^[n] a₀)) =
      τ / (24 * kappaAff V) * gap V opt ((exactUpdate s V τ)^[n] a₀) := by field_simp; ring
  linarith

/-- Proof of Theorem 4.2: the objective gap is nonincreasing along the iteration, and
`Δ(a_n) ≤ exp(-(n - n₀) Δt/(24 κ_aff)) Δ(a₀)` for `n ≥ n₀`. -/
theorem iterate_rate_after_recovery (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) (hτ : 0 < τ)
    (hτ' : τ ≤ maxStep s V opt a₀) :
    Antitone (fun n => gap V opt ((exactUpdate s V τ)^[n] a₀)) ∧
      ∀ n : ℕ, ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))⌉₊ ≤ n →
        gap V opt ((exactUpdate s V τ)^[n] a₀) ≤ Real.exp (-((n -
          ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))⌉₊ : ℝ) * τ
            / (24 * kappaAff V))) * gap V opt a₀ := by
  have hm : Antitone fun n => gap V opt ((exactUpdate s V τ)^[n] a₀) :=
    antitone_nat_of_succ_le fun n => by
      have h1 := iterate_descent hV ho s ha hτ hτ' n
      have h2 := mul_nonneg hτ.le (NormalAux.gradNormSq_nonneg (V := V)
        (ConvergenceComplementsAux.iterate_posDef hV s ha hτ n))
      linarith
  refine ⟨hm, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simpa using hm (Nat.zero_le _)
  | succ n hn ih =>
    have h1 := (iterate_recovery_step hV ho s ha hτ hτ' hn).2
    have h2 := NormalAux.gap_nonneg ho (ConvergenceComplementsAux.iterate_posDef hV s ha hτ n)
    have h3 := mul_le_mul_of_nonneg_right
      (Real.one_sub_le_exp_neg (τ / (24 * kappaAff V))) h2
    refine (h1.trans h3).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
      (le_of_eq ?_))
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring

end

end FisherRaoGVI
