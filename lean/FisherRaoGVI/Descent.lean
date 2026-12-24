module

public import FisherRaoGVI.Retraction
public import FisherRaoGVI.KL
public import FisherRaoGVI.Covariance
public import Mathlib.Tactic

/-! # Lemmas B.3, B.4 and B.5: one-step descent -/

@[expose] public section

open InformationTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β Λ τ : ℝ}

namespace DescentAux

/-- `U diag(w) Uᵀ`. -/
abbrev dg (U : Mat d) (w : Fin d → ℝ) : Mat d := U * Matrix.diagonal w * Uᵀ

theorem dg_isSymm (U : Mat d) (w : Fin d → ℝ) : (dg U w).IsSymm := by
  simp [dg, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]

theorem dg_sub (U : Mat d) (w v : Fin d → ℝ) : dg U w - dg U v = dg U (fun i => w i - v i) := by
  rw [dg, dg, dg, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

theorem dg_mul {U : Mat d} (h : Uᵀ * U = 1) (w v : Fin d → ℝ) :
    dg U w * dg U v = dg U (fun i => w i * v i) := by
  rw [dg, dg, dg, ← Matrix.diagonal_mul_diagonal]
  calc _ = U * Matrix.diagonal w * (Uᵀ * U) * Matrix.diagonal v * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem dg_one {U : Mat d} (h : U * Uᵀ = 1) : dg U (fun _ => 1) = 1 := by
  rw [dg, Matrix.diagonal_one, Matrix.mul_one, h]

theorem dg_smul (U : Mat d) (c : ℝ) (w : Fin d → ℝ) : c • dg U w = dg U (fun i => c * w i) := by
  rw [dg, dg, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl

theorem dg_det {U : Mat d} (h : U * Uᵀ = 1) (w : Fin d → ℝ) : (dg U w).det = ∏ i, w i := by
  have hU : U.det * U.det = 1 := by simpa using congrArg Matrix.det h
  rw [dg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  linear_combination (∏ i, w i) * hU

/-- `⟪τ C g, C⁻¹ (τ C g)⟫ = τ² ⟪g, C g⟫`. -/
theorem inner_step {C : Mat d} (hC : C.PosDef) (τ : ℝ) (g : Vec d) :
    inner ℝ (τ • act C g) (act C⁻¹ (τ • act C g)) = τ ^ 2 * inner ℝ g (act C g) := by
  have h : act C⁻¹ (act C g) = g := by
    have h1 : C⁻¹ * C = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit)
    rw [act, act, ← mul_apply_eq_comp, ← map_mul, h1, map_one]; rfl
  have h2 : act C⁻¹ (τ • act C g) = τ • g :=
    (map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹) τ (act C g)).trans (congrArg (τ • ·) h)
  rw [h2, inner_smul_left, inner_smul_right, real_inner_comm]
  simp only [conj_trivial]; ring

theorem inner_nonneg {C : Mat d} (hC : C.PosDef) (g : Vec d) : 0 ≤ inner ℝ g (act C g) := by
  have := (smul_one_le_iff (posDef_isSymm hC) (c := 0)).1
    (by rw [zero_smul]; exact hC.posSemidef.nonneg) g
  simpa using this

theorem norm_sq_le {C : Mat d} (hC : C.PosDef) (hΛ0 : 0 < Λ) (hΛ : C ≤ Λ • (1 : Mat d))
    (u : Vec d) : ‖u‖ ^ 2 ≤ Λ * inner ℝ u (act C⁻¹ u) := by
  have h3 := inv_anti hC hΛ
  have h4 : (Λ • (1 : Mat d))⁻¹ = Λ⁻¹ • 1 := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hΛ0.ne', one_smul])
  rw [h4, smul_one_le_iff (posDef_isSymm hC.inv)] at h3
  have h5 := mul_le_mul_of_nonneg_left (h3 u) hΛ0.le
  rwa [mul_inv_cancel_left₀ hΛ0.ne'] at h5

theorem meanHess_nonneg (h : Normalized V α β) (a : Param d) : 0 ≤ meanHess V a :=
  le_trans (by rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.PosSemidef.one.smul h.pos.le)
    (meanHess_bounds h a).1

/-- Diagonalize `M = C^{1/2} H C^{1/2}`; its eigenvalues are nonnegative. -/
theorem diag_M (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) :
    ∃ (U : Mat d) (μ : Fin d → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 = dg U μ ∧ (∀ i, 0 ≤ μ i) ∧
      gradNormSq V a = inner ℝ (score V a) (act a.2 (score V a)) + (∑ i, (1 - μ i) ^ 2) / 2 := by
  have hR : (CFC.sqrt a.2)ᵀ = CFC.sqrt a.2 := (posDef_isSymm (sqrt_posDef ha)).eq
  have hs : (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hR, (meanHess_isSymm h a).eq,
      Matrix.mul_assoc]
  obtain ⟨U, μ, h1, h2, h3⟩ := exists_diag hs
  refine ⟨U, μ, h1, h2, h3, ?_, ?_⟩
  · have := conj_le (CFC.sqrt a.2) (meanHess_nonneg h a)
    rw [hR, Matrix.mul_zero, Matrix.zero_mul, h3, ← zero_smul ℝ (1 : Mat d)] at this
    exact (smul_one_le_diag_iff h1 h2).1 this
  · rw [gradNormSq, h3, ← dg_one h1, dg_sub, frobSq_diag h2]

/-- `C₊ = R diag(r) R` in the eigenbasis of `M`. -/
theorem breg_cov {a : Param d} (ha : a.2.PosDef) {U : Mat d} {μ : Fin d → ℝ} {g : Vec d}
    {H : Mat d} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (hτ : 0 < τ)
    (hM : CFC.sqrt a.2 * H * CFC.sqrt a.2 = dg U μ) (hμ : ∀ i, 0 ≤ μ i) :
    (bregStep τ g H a).2 =
      CFC.sqrt a.2 * dg U (fun i => (1 + τ) / (1 + τ * μ i)) * CFC.sqrt a.2 := by
  set R := CFC.sqrt a.2 with hRdef
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef ha).isUnit
  have r1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
  have r2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRu
  have hC : a.2⁻¹ = R⁻¹ * R⁻¹ := by rw [← sqrt_mul_sqrt ha, Matrix.mul_inv_rev]
  have hinv : (a.2⁻¹ + τ • H)⁻¹ = R * dg U (fun i => 1 / (1 + τ * μ i)) * R := by
    refine Matrix.inv_eq_left_inv ?_
    have e1 : R * (a.2⁻¹ + τ • H) * R = dg U fun i => 1 + τ * μ i := by
      rw [Matrix.mul_add, Matrix.add_mul, hC, Matrix.mul_smul, Matrix.smul_mul, hM, dg_smul,
        show R * (R⁻¹ * R⁻¹) * R = (R * R⁻¹) * (R⁻¹ * R) by simp only [Matrix.mul_assoc], r1, r2,
        Matrix.one_mul, ← dg_one h1, eq_comm, ← sub_eq_iff_eq_add, dg_sub]
      congr 1; ext i; ring
    have e2 : dg U (fun i => 1 / (1 + τ * μ i)) * dg U (fun i => 1 + τ * μ i) = 1 := by
      rw [dg_mul h2, ← dg_one h1]
      congr 1; ext i
      have : 0 < 1 + τ * μ i := by have := hμ i; positivity
      field_simp
    calc _ = R * (dg U (fun i => 1 / (1 + τ * μ i)) * (R * (a.2⁻¹ + τ • H) * R)) * R⁻¹ := by
          simp only [Matrix.mul_assoc, r1, Matrix.mul_one]
      _ = 1 := by rw [e1, e2, Matrix.mul_one, r1]
  change (1 + τ) • (a.2⁻¹ + τ • H)⁻¹ = _
  rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, dg_smul]
  simp only [mul_one_div]

/-- KL divergence of one Bregman step, equation (KL-step-formula). -/
theorem breg_kl {a : Param d} (ha : a.2.PosDef) {U : Mat d} {μ : Fin d → ℝ} {g : Vec d}
    {H : Mat d} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (hτ : 0 < τ) (hH : 0 ≤ H)
    (hM : CFC.sqrt a.2 * H * CFC.sqrt a.2 = dg U μ) (hμ : ∀ i, 0 ≤ μ i) :
    (klDiv (law (bregStep τ g H a)) (law a)).toReal = (τ ^ 2 * inner ℝ g (act a.2 g) +
      ∑ i, ((1 + τ) / (1 + τ * μ i) - 1 - Real.log ((1 + τ) / (1 + τ * μ i)))) / 2 := by
  have hb : (bregStep τ g H a).2.PosDef := (bregStep_inv (m := a.1) ha hH hτ).1
  have hr : ∀ i, 0 < (1 + τ) / (1 + τ * μ i) := fun i => by have := hμ i; positivity
  rw [klDiv_law ha hb, breg_cov ha h1 h2 hτ hM hμ]
  have hu : (bregStep τ g H a).1 - a.1 = τ • act a.2 g := add_sub_cancel_left _ _
  set R := CFC.sqrt a.2 with hRdef
  have hRR : R * R = a.2 := sqrt_mul_sqrt ha
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef ha).isUnit
  have r1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
  have r2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRu
  have hC : a.2⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have ht (Q : Mat d) : (a.2⁻¹ * (R * Q * R)).trace = Q.trace := by
    rw [hC, show R⁻¹ * R⁻¹ * (R * Q * R) = R⁻¹ * ((R⁻¹ * R) * Q * R) by
      simp only [Matrix.mul_assoc], r2, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, r1,
      Matrix.mul_one]
  have hdet (Q : Mat d) : (R * Q * R).det / a.2.det = Q.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hRR,
      mul_div_cancel_left₀ _ ha.det_pos.ne']
  rw [hu, inner_step ha, ht, hdet, trace_diag h2, dg_det h1,
    Real.log_prod fun i _ => (hr i).ne', Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

end DescentAux

open DescentAux

/-- Lemma B.3. -/
theorem riemUpdate_descent (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (hτ : 0 < τ) (hτ' : τ ≤ (2 * (β * Λ))⁻¹) :
    objective V (riemUpdate V τ a) ≤ objective V a - τ / 2 * gradNormSq V a := by
  obtain ⟨U, μ, h1, h2, h3, hμ, hG⟩ := diag_M h ha
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hβ : 0 < β := h.pos.trans_le h.le
  have hL0 : 0 < β * Λ := one_pos.trans_le hL
  have hτL : τ * (β * Λ) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hτ' hL0.le
    rwa [mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one, ← one_div] at this
  have hM := (conj_sqrt_bounds ha hΛ (meanHess_nonneg h a) (meanHess_bounds h a).2 hβ.le).2
  rw [h3, diag_le_smul_one_iff h1 h2] at hM
  have hW : τ • (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) =
      dg U fun i => τ * (1 - μ i) := by
    rw [h3, ← dg_one h1, dg_sub, dg_smul]
  have hup : riemUpdate V τ a = retr a (τ • act a.2 (score V a)) (dg U fun i => τ * (1 - μ i)) := by
    rw [← hW]; rfl
  have key := retraction_upper h ha hΛ hL (τ • act a.2 (score V a))
    (dg_isSymm U fun i => τ * (1 - μ i))
    ((smul_one_le_diag_iff h1 h2).2 fun i => by
      nlinarith [mul_le_mul_of_nonneg_left (hM i) hτ.le])
    ((diag_le_smul_one_iff h1 h2).2 fun i => by
      nlinarith [mul_nonneg hτ.le (hμ i)])
  have hsl : slope V a (τ • act a.2 (score V a)) (dg U fun i => τ * (1 - μ i)) =
      -τ * gradNormSq V a := by
    rw [slope, h3, ← dg_one h1, dg_sub, dg_mul h2, trace_diag h2, inner_smul_right, hG,
      show ∑ i, (μ i - 1) * (τ * (1 - μ i)) = -τ * ∑ i, (1 - μ i) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  have hfr : ∑ i, (τ * (1 - μ i)) ^ 2 = τ ^ 2 * ∑ i, (1 - μ i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsl, inner_step ha, frobSq_diag h2, hfr] at key
  rw [hup, hc _ (retr_posDef ha _ (dg_isSymm U _)), hc a ha]
  have hG0 : 0 ≤ gradNormSq V a := by
    rw [hG]; have := inner_nonneg ha (score V a); positivity
  have hfin : β * Λ * (τ ^ 2 * inner ℝ (score V a) (act a.2 (score V a)) +
      τ ^ 2 * (∑ i, (1 - μ i) ^ 2) / 2) = τ * (β * Λ) * (τ * gradNormSq V a) := by
    rw [hG]; ring
  have := mul_le_mul_of_nonneg_right hτL (mul_nonneg hτ.le hG0)
  linarith

/-- Lemma B.4. -/
theorem bregUpdate_descent (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹) :
    objective V (bregUpdate V τ a) ≤
      objective V a - 1 / τ * (klDiv (law (bregUpdate V τ a)) (law a)).toReal := by
  obtain ⟨U, μ, h1, h2, h3, hμ, -⟩ := diag_M h ha
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hβ : 0 < β := h.pos.trans_le h.le
  have hL0 : 0 < β * Λ := one_pos.trans_le hL
  have hΛ0 : 0 < Λ := (mul_pos_iff_of_pos_left hβ).1 hL0
  have hH0 := meanHess_nonneg h a
  have hτL : τ * (β * Λ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hτ' hL0.le
    rwa [inv_mul_cancel₀ hL0.ne'] at this
  have hM := (conj_sqrt_bounds ha hΛ hH0 (meanHess_bounds h a).2 hβ.le).2
  rw [h3, diag_le_smul_one_iff h1 h2] at hM
  have hr : ∀ i, 0 < (1 + τ) / (1 + τ * μ i) := fun i => by have := hμ i; positivity
  have hcov := breg_cov (g := score V a) ha h1 h2 hτ h3 hμ
  have hpos : (bregUpdate V τ a).2.PosDef := (bregStep_inv (m := a.1) ha hH0 hτ).1
  rw [hc _ hpos, hc a ha]
  rw [bregUpdate, breg_kl ha h1 h2 hτ hH0 h3 hμ]
  set g := score V a with hg
  set R := CFC.sqrt a.2 with hRdef
  have hR : Rᵀ = R := (posDef_isSymm (sqrt_posDef ha)).eq
  have hRR : R * R = a.2 := sqrt_mul_sqrt ha
  set b : Fin d → ℝ := fun i => √((1 + τ) / (1 + τ * μ i)) with hb
  have hbb : ∀ i, b i * b i = (1 + τ) / (1 + τ * μ i) := fun i => Real.mul_self_sqrt (hr i).le
  set E := dg U fun i => b i - 1 with hE
  have hEt : Eᵀ = E := (dg_isSymm U _).eq
  have e2 : (R + R * E) * (R + R * E)ᵀ = (bregStep τ g (meanHess V a) a).2 := by
    have : R + R * E = R * dg U b := by
      rw [hE, ← dg_sub, dg_one h1, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    rw [this, Matrix.transpose_mul, hR, (dg_isSymm U b).eq, hcov, ← Matrix.mul_assoc,
      Matrix.mul_assoc R, dg_mul h2]
    simp only [hbb]
  have e4 : ((R * E)ᵀ * meanHess V a * R).trace = ∑ i, μ i * (b i - 1) := by
    rw [Matrix.transpose_mul, hR, hEt, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc R, h3, hE, dg_mul h2, trace_diag h2]
  have hdet : Real.log (bregStep τ g (meanHess V a) a).2.det =
      Real.log a.2.det + ∑ i, Real.log ((1 + τ) / (1 + τ * μ i)) := by
    rw [hcov, Matrix.det_mul, Matrix.det_mul, dg_det h1, mul_right_comm, ← Matrix.det_mul, hRR,
      Real.log_mul ha.det_pos.ne' (Finset.prod_pos fun i _ => hr i).ne',
      Real.log_prod fun i _ => (hr i).ne']
  have key := expected_upper h a.1 (τ • act a.2 g) R (R * E)
  rw [hR, hRR, e2, e4] at key
  change ∫ θ, V θ ∂law (bregStep τ g (meanHess V a) a) ≤
    ∫ θ, V θ ∂law a - inner ℝ g (τ • act a.2 g) + _ + _ at key
  have hD := frobSq_sqrt_mul_le ha hΛ E
  rw [hE, frobSq_diag h2, ← hE] at hD
  have hu := norm_sq_le ha hΛ0 hΛ (τ • act a.2 g)
  rw [inner_step ha] at hu
  rw [inner_smul_right] at key
  have hs : ∑ i, μ i * (b i - 1) - (∑ i, Real.log ((1 + τ) / (1 + τ * μ i))) / 2 +
      β * Λ / 2 * ∑ i, (b i - 1) ^ 2 ≤ -(1 / (2 * τ)) *
        ∑ i, ((1 + τ) / (1 + τ * μ i) - 1 - Real.log ((1 + τ) / (1 + τ * μ i))) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 := Scalar.bregman_descent hτ hL hτL (hμ i) (hM i)
    simpa only [Real.log_sqrt (hr i).le, Real.sq_sqrt (hr i).le,
      mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h4
  have hD' := mul_le_mul_of_nonneg_left hD (half_pos hβ).le
  have hu' := mul_le_mul_of_nonneg_left hu (half_pos hβ).le
  have hX := mul_le_mul_of_nonneg_right hτL (mul_nonneg hτ.le (inner_nonneg ha g))
  have hfin (X T : ℝ) : 1 / τ * ((τ ^ 2 * X + T) / 2) = τ * X / 2 + 1 / (2 * τ) * T := by
    field_simp
  rw [energy, energy, hdet, hfin]
  linarith

/-- Lemma B.5. -/
theorem bregUpdate_size (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) {L : ℝ}
    (hL : 1 ≤ L) (hM : CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 ≤ L • (1 : Mat d)) (hτ : 0 < τ) :
    τ ^ 2 / (2 * (1 + τ * L) ^ 2) * gradNormSq V a ≤
      (klDiv (law (bregUpdate V τ a)) (law a)).toReal := by
  obtain ⟨U, μ, h1, h2, h3, hμ, hG⟩ := diag_M h ha
  rw [h3, diag_le_smul_one_iff h1 h2] at hM
  rw [bregUpdate, breg_kl ha h1 h2 hτ (meanHess_nonneg h a) h3 hμ, hG]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Scalar.bregman_step_size hτ hL (hμ i) (hM i)
  have he : ∑ i, τ ^ 2 * (1 - μ i) ^ 2 / (2 * (1 + τ * L) ^ 2) =
      τ ^ 2 / (2 * (1 + τ * L) ^ 2) * ∑ i, (1 - μ i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [he] at hs
  have hq : τ ^ 2 / (2 * (1 + τ * L) ^ 2) ≤ τ ^ 2 / 2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) two_pos ?_
    have : 0 < τ * L := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_right hq (inner_nonneg ha (score V a))
  linarith

end FisherRaoGVI
