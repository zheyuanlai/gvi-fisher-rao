module

public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Scalar
public import Mathlib.Tactic

/-! # Lemma B.2 (retraction smoothness) and the matching lower bound -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β Λ : ℝ}

/-- The retraction, with the covariance tangent written as `U = C^{1/2} W C^{1/2}`. -/
noncomputable def retr (a : Param d) (u : Vec d) (W : Mat d) : Param d :=
  (a.1 + u, CFC.sqrt a.2 * NormedSpace.exp W * CFC.sqrt a.2)

/-- The differential of the objective on the tangent `(u, C^{1/2} W C^{1/2})`. -/
noncomputable def slope (V : Vec d → ℝ) (a : Param d) (u : Vec d) (W : Mat d) : ℝ :=
  -inner ℝ (score V a) u +
    ((CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) * W).trace / 2

namespace RetractionAux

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

theorem dg_nonneg {U : Mat d} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ dg U w := by
  have := (smul_one_le_diag_iff (c := 0) h h').2 hw
  rwa [zero_smul] at this

theorem dg_det {U : Mat d} (h : U * Uᵀ = 1) (w : Fin d → ℝ) : (dg U w).det = ∏ i, w i := by
  have hU : U.det * U.det = 1 := by simpa using congrArg Matrix.det h
  rw [dg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  linear_combination (∏ i, w i) * hU

theorem dg_posDef {U : Mat d} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) : (dg U w).PosDef := by
  refine (Matrix.nonneg_iff_posSemidef.1 (dg_nonneg h h' fun i => (hw i).le)).posDef_iff_isUnit.2 ?_
  rw [Matrix.isUnit_iff_isUnit_det, dg_det h]
  exact (Finset.prod_pos fun i _ => hw i).ne'.isUnit

end RetractionAux

open RetractionAux

theorem retr_posDef {a : Param d} (ha : a.2.PosDef) (u : Vec d) {W : Mat d} (hW : W.IsSymm) :
    (retr a u W).2.PosDef := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
  have hR := sqrt_posDef ha
  have hE := dg_posDef h1 h2 fun i => Real.exp_pos (w i)
  have := hE.conjTranspose_mul_mul_same (B := CFC.sqrt a.2)
    (Matrix.mulVec_injective_of_isUnit hR.isUnit)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (posDef_isSymm hR).eq] at this
  simpa only [retr, exp_diag h1] using this

namespace RetractionAux

/-- The common part of both bounds: the retraction in factor form, with `S = R` and
`D = R (e^{W/2} - 1)`, and all matrix functions of `W` diagonalized. -/
theorem setup {a : Param d} (ha : a.2.PosDef) (u : Vec d) {U : Mat d} {w : Fin d → ℝ}
    (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (H : Mat d) :
    let R := CFC.sqrt a.2
    let E := dg U fun i => Real.exp (w i / 2) - 1
    let F := dg U fun i => Real.exp (w i / 2) - 1 - w i / 2
    R * Rᵀ = a.2 ∧
    (R + R * E) * (R + R * E)ᵀ = (retr a u (dg U w)).2 ∧
    Real.log (retr a u (dg U w)).2.det = Real.log a.2.det + ∑ i, w i ∧
    ((R * E)ᵀ * H * R).trace = ((R * H * R) * F).trace + ((R * H * R) * dg U w).trace / 2 := by
  intro R E F
  have hR : Rᵀ = R := (posDef_isSymm (sqrt_posDef ha)).eq
  have hRR : R * R = a.2 := sqrt_mul_sqrt ha
  have hE : Eᵀ = E := (dg_isSymm U _).eq
  have h1E : 1 + E = dg U fun i => Real.exp (w i / 2) := by
    rw [← dg_one h1, eq_comm, ← sub_eq_iff_eq_add', dg_sub]
  have hexp : (1 + E) * (1 + E) = NormedSpace.exp (dg U w) := by
    rw [exp_diag h1, h1E, dg_mul h2]
    simp only [← Real.exp_add, add_halves]
  refine ⟨by rw [hR, hRR], ?_, ?_, ?_⟩
  · have : R + R * E = R * (1 + E) := by rw [Matrix.mul_add, Matrix.mul_one]
    rw [this, Matrix.transpose_mul, hR, Matrix.transpose_add, hE, Matrix.transpose_one]
    change _ = R * _ * R
    rw [← hexp]; simp only [Matrix.mul_assoc]
  · change Real.log (R * NormedSpace.exp (dg U w) * R).det = _
    rw [exp_diag h1, Matrix.det_mul, Matrix.det_mul, dg_det h1, ← Real.exp_sum, mul_right_comm,
      ← Matrix.det_mul, hRR, Real.log_mul ha.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  · have hF : E = F + (1 / 2 : ℝ) • dg U w := by
      rw [dg_smul, ← sub_eq_iff_eq_add, dg_sub]
      congr 1; ext i; ring
    rw [Matrix.transpose_mul, hR, hE, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    conv_lhs => rw [hF]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.mul_assoc]
    ring

end RetractionAux

/-- Lemma B.2. -/
theorem retraction_upper (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (u : Vec d) {W : Mat d} (hW : W.IsSymm)
    (hW₁ : (-1 : ℝ) • (1 : Mat d) ≤ W) (hW₂ : W ≤ (1 : ℝ) • (1 : Mat d)) :
    energy V (retr a u W) ≤ energy V a + slope V a u W
      + β * Λ * (inner ℝ u (act a.2⁻¹ u) + frobSq W / 2) := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
  rw [smul_one_le_diag_iff h1 h2] at hW₁
  rw [diag_le_smul_one_iff h1 h2] at hW₂
  obtain ⟨e1, e2, e3, e4⟩ := setup ha u (w := w) h1 h2 (meanHess V a)
  have hβ : 0 < β := h.pos.trans_le h.le
  have hΛ0 : 0 < Λ := (mul_pos_iff_of_pos_left hβ).1 (one_pos.trans_le hL)
  have key := expected_upper h a.1 u (CFC.sqrt a.2)
    (CFC.sqrt a.2 * dg U fun i => Real.exp (w i / 2) - 1)
  rw [e1, e2, e4] at key
  have hH := meanHess_bounds h a
  have hH0 : 0 ≤ meanHess V a := le_trans (by
    rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.PosSemidef.one.smul h.pos.le) hH.1
  have hM := (conj_sqrt_bounds ha hΛ hH0 hH.2 hβ.le).2
  have hF := trace_mul_mono hM (dg_nonneg h1 h2 (w := fun i => Real.exp (w i / 2) - 1 - w i / 2)
    fun i => by linarith [Real.add_one_le_exp (w i / 2)])
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_diag h2, smul_eq_mul] at hF
  have hD := frobSq_sqrt_mul_le ha hΛ (dg U fun i => Real.exp (w i / 2) - 1)
  rw [frobSq_diag h2] at hD
  have hu : ‖u‖ ^ 2 ≤ Λ * inner ℝ u (act a.2⁻¹ u) := by
    have h3 := inv_anti ha hΛ
    have h4 : (Λ • (1 : Mat d))⁻¹ = Λ⁻¹ • 1 := Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hΛ0.ne', one_smul])
    rw [h4, smul_one_le_iff (posDef_isSymm ha.inv)] at h3
    have h5 := mul_le_mul_of_nonneg_left (h3 u) hΛ0.le
    rwa [mul_inv_cancel_left₀ hΛ0.ne'] at h5
  have hs : ∑ i, (Real.exp (w i / 2) - 1 - w i / 2) + (∑ i, (Real.exp (w i / 2) - 1) ^ 2) / 2 ≤
      (∑ i, w i ^ 2) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := Scalar.exp_remainder (abs_le.2 ⟨hW₁ i, hW₂ i⟩)
    have h4 : Real.exp (w i) = Real.exp (w i / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4] at h3
    nlinarith
  have hs' := mul_le_mul_of_nonneg_left hs (one_pos.trans_le hL).le
  have hD' := mul_le_mul_of_nonneg_left hD (half_pos hβ).le
  have hu' := mul_le_mul_of_nonneg_left hu hβ.le
  have hu0 := mul_nonneg hβ.le (sq_nonneg ‖u‖)
  simp only [energy, slope, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [e3, frobSq_diag h2, trace_diag h2]
  change ∫ θ, V θ ∂law (retr a u (dg U w)) ≤ _ at key
  change _ ≤ ∫ θ, V θ ∂law a - _ + _ + _ at key
  linarith

/-- Along the retraction the energy lies above its linearization. -/
theorem retraction_lower (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (u : Vec d) {W : Mat d} (hW : W.IsSymm) :
    energy V a + slope V a u W ≤ energy V (retr a u W) := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hW
  obtain ⟨e1, e2, e3, e4⟩ := setup ha u (w := w) h1 h2 (meanHess V a)
  have key := expected_lower h a.1 u (CFC.sqrt a.2)
    (CFC.sqrt a.2 * dg U fun i => Real.exp (w i / 2) - 1)
  rw [e1, e2, e4] at key
  have hH0 : 0 ≤ meanHess V a := le_trans (by
    rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.PosSemidef.one.smul h.pos.le)
    (meanHess_bounds h a).1
  have hM : 0 ≤ CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 := by
    have := conj_le (CFC.sqrt a.2) hH0
    rwa [(posDef_isSymm (sqrt_posDef ha)).eq, Matrix.mul_zero, Matrix.zero_mul] at this
  have hF := trace_mul_nonneg hM
    (dg_nonneg h1 h2 (w := fun i => Real.exp (w i / 2) - 1 - w i / 2)
      fun i => by linarith [Real.add_one_le_exp (w i / 2)])
  have hD := mul_nonneg (half_pos h.pos).le (add_nonneg (sq_nonneg ‖u‖)
    (frobSq_nonneg (CFC.sqrt a.2 * dg U fun i => Real.exp (w i / 2) - 1)))
  simp only [energy, slope, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [e3, trace_diag h2]
  change _ ≤ ∫ θ, V θ ∂law (retr a u (dg U w)) at key
  change ∫ θ, V θ ∂law a - _ + _ + _ ≤ _ at key
  linarith

end FisherRaoGVI
