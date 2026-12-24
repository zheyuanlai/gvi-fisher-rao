module

public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Scalar
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-! # Lemma B.1: covariance bounds for the discrete updates -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {α β Λ τ : ℝ}

namespace CovarianceAux

theorem smul_one_inv {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d))⁻¹ = c⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

theorem smul_one_posDef {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul hc

theorem inv_inv' {X : Mat d} (hX : X.PosDef) : X⁻¹⁻¹ = X :=
  Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hX.isUnit)

theorem le_of_inv_ge {X : Mat d} {c : ℝ} (hX : X.PosDef) (hc : 0 < c)
    (h : c⁻¹ • (1 : Mat d) ≤ X⁻¹) : X ≤ c • (1 : Mat d) := by
  have := inv_anti (smul_one_posDef (inv_pos.2 hc)) h
  rwa [inv_inv' hX, smul_one_inv (inv_pos.2 hc), inv_inv] at this

theorem ge_of_inv_le {X : Mat d} {c : ℝ} (hX : X.PosDef) (hc : 0 < c)
    (h : X⁻¹ ≤ c • (1 : Mat d)) : c⁻¹ • (1 : Mat d) ≤ X := by
  have := inv_anti hX.inv h
  rwa [inv_inv' hX, smul_one_inv hc] at this

theorem inv_ge {X : Mat d} {c : ℝ} (hX : X.PosDef) (hc : 0 < c)
    (h : X ≤ c • (1 : Mat d)) : c⁻¹ • (1 : Mat d) ≤ X⁻¹ := by
  have := inv_anti hX h
  rwa [smul_one_inv hc] at this

theorem inv_le {X : Mat d} {c : ℝ} (hc : 0 < c)
    (h : c⁻¹ • (1 : Mat d) ≤ X) : X⁻¹ ≤ c • (1 : Mat d) := by
  have := inv_anti (smul_one_posDef (inv_pos.2 hc)) h
  rwa [smul_one_inv (inv_pos.2 hc), inv_inv] at this

theorem smul_mono {A B : Mat d} {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.1 h).smul hc

theorem smul_one_mono {a b : ℝ} (h : a ≤ b) : a • (1 : Mat d) ≤ b • (1 : Mat d) := by
  rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.2 h)

/-- Linear combinations of scalar lower bounds. -/
theorem combo_ge {A B : Mat d} {a b p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hA : a • (1 : Mat d) ≤ A) (hB : b • (1 : Mat d) ≤ B) (hc : c ≤ p * a + q * b) :
    c • (1 : Mat d) ≤ p • A + q • B := by
  refine (smul_one_mono hc).trans ?_
  rw [add_smul, mul_smul, mul_smul]
  exact add_le_add (smul_mono hp hA) (smul_mono hq hB)

/-- Linear combinations of scalar upper bounds. -/
theorem combo_le {A B : Mat d} {a b p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hA : A ≤ a • (1 : Mat d)) (hB : B ≤ b • (1 : Mat d)) (hc : p * a + q * b ≤ c) :
    p • A + q • B ≤ c • (1 : Mat d) := by
  refine le_trans ?_ (smul_one_mono hc)
  rw [add_smul, mul_smul, mul_smul]
  exact add_le_add (smul_mono hp hA) (smul_mono hq hB)

theorem isSymm_conj {C H : Mat d} (hC : C.PosDef) (hH : H.IsSymm) :
    (CFC.sqrt C * H * CFC.sqrt C).IsSymm := by
  have hSt : (CFC.sqrt C)ᵀ = CFC.sqrt C := posDef_isSymm (sqrt_posDef hC)
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hSt, hH.eq, Matrix.mul_assoc]

/-- The Riemannian step in a basis that diagonalizes `C^{1/2} H C^{1/2}`. -/
theorem riemStep_factor {C H : Mat d} {g m : Vec d} (hC : C.PosDef) (hH : H.IsSymm) :
    ∃ (Q U : Mat d) (w : Fin d → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      CFC.sqrt C * H * CFC.sqrt C = U * Matrix.diagonal w * Uᵀ ∧
      C⁻¹ = Qᵀ * Q ∧ H = Qᵀ * Matrix.diagonal w * Q ∧
      (riemStep τ g H (m, C)).2.PosDef ∧
      (riemStep τ g H (m, C)).2⁻¹ =
        Qᵀ * Matrix.diagonal (fun i => Real.exp (-(τ * (1 - w i)))) * Q := by
  have hS := sqrt_posDef hC
  have hSu : IsUnit (CFC.sqrt C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have hSt : (CFC.sqrt C)ᵀ = CFC.sqrt C := posDef_isSymm hS
  have hSC := sqrt_mul_sqrt hC
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag (isSymm_conj hC hH)
  simp only [riemStep]
  set S := CFC.sqrt C
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hUu : IsUnit U := IsUnit.of_mul_eq_one _ h1
  have hexp : NormedSpace.exp (τ • (1 - S * H * S))
      = U * Matrix.diagonal (fun i => Real.exp (τ * (1 - w i))) * Uᵀ := by
    rw [← exp_diag h1]
    congr 1
    have : (Matrix.diagonal (fun i => τ * (1 - w i)) : Mat d)
        = τ • (1 - Matrix.diagonal w) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, h1]
  have hstep : S * NormedSpace.exp (τ • (1 - S * H * S)) * S
      = S * U * Matrix.diagonal (fun i => Real.exp (τ * (1 - w i))) * (S * U)ᵀ := by
    rw [hexp, Matrix.transpose_mul, hSt]
    simp only [Matrix.mul_assoc]
  refine ⟨Uᵀ * S⁻¹, U, w, h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSit, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, h1, Matrix.one_mul, ← Matrix.mul_inv_rev, hSC]
  · have : S⁻¹ * (S * H * S) * S⁻¹ = H := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul]
    conv_lhs => rw [← this, h3]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSit]
    simp only [Matrix.mul_assoc]
  · rw [hstep, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      Matrix.IsUnit.posDef_star_right_conjugate_iff (hS.isUnit.mul hUu)]
    exact Matrix.PosDef.diagonal fun i => Real.exp_pos _
  · apply Matrix.inv_eq_right_inv
    rw [hstep]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSit, hSt]
    have e1 : ∀ A B : Mat d, S * U * A * (Uᵀ * S) * (S⁻¹ * U * B * (Uᵀ * S⁻¹))
        = S * (U * (A * B) * Uᵀ) * S⁻¹ := by
      intro A B
      calc _ = S * U * A * Uᵀ * (S * S⁻¹) * U * B * Uᵀ * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = S * U * A * (Uᵀ * U) * B * Uᵀ * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1, Matrix.diagonal_mul_diagonal]
    simp only [← Real.exp_add, add_neg_cancel, Real.exp_zero, Matrix.diagonal_one, Matrix.mul_one]
    rw [h1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hSu]

theorem diagonal_mono {v w : Fin d → ℝ} (h : ∀ i, v i ≤ w i) :
    (Matrix.diagonal v : Mat d) ≤ Matrix.diagonal w := by
  rw [Matrix.le_iff, Matrix.diagonal_sub]
  exact Matrix.PosSemidef.diagonal fun i => sub_nonneg.2 (h i)

theorem conj_combo (Q : Mat d) (w : Fin d → ℝ) (a b : ℝ) :
    Qᵀ * Matrix.diagonal (fun i => a + b * w i) * Q
      = a • (Qᵀ * Q) + b • (Qᵀ * Matrix.diagonal w * Q) := by
  have : (Matrix.diagonal (fun i => a + b * w i) : Mat d)
      = a • (1 : Mat d) + b • Matrix.diagonal w := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one]

end CovarianceAux

open CovarianceAux

/-- Precision form of the Bregman covariance step. -/
theorem bregStep_inv {C H : Mat d} {g m : Vec d} (hC : C.PosDef) (hH : 0 ≤ H) (hτ : 0 < τ) :
    (bregStep τ g H (m, C)).2.PosDef ∧
      (bregStep τ g H (m, C)).2⁻¹ = (1 + τ)⁻¹ • (C⁻¹ + τ • H) := by
  have h1 : (0 : ℝ) < 1 + τ := by linarith
  have hP : (C⁻¹ + τ • H).PosDef :=
    hC.inv.add_posSemidef ((Matrix.nonneg_iff_posSemidef.1 hH).smul hτ.le)
  refine ⟨hP.inv.smul h1, ?_⟩
  apply Matrix.inv_eq_right_inv
  simp only [bregStep]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1.ne', one_smul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit)]

theorem riemStep_posDef {C H : Mat d} {g m : Vec d} (hC : C.PosDef) (hH : H.IsSymm) :
    (riemStep τ g H (m, C)).2.PosDef := by
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := riemStep_factor (τ := τ) (g := g) (m := m) hC hH
  exact h

/-- (B.2). -/
theorem riemStep_inv_lower {C H : Mat d} {g m : Vec d} (hC : C.PosDef) (hH : H.IsSymm) :
    (1 - τ) • C⁻¹ + τ • H ≤ (riemStep τ g H (m, C)).2⁻¹ := by
  obtain ⟨Q, U, w, _, _, _, h4, h5, _, h7⟩ := riemStep_factor (τ := τ) (g := g) (m := m) hC hH
  rw [h7, h4]
  conv_lhs => rw [h5]
  rw [← conj_combo]
  refine conj_le Q (diagonal_mono fun i => ?_)
  linarith [Real.add_one_le_exp (-(τ * (1 - w i)))]

/-- (B.3). -/
theorem riemStep_inv_upper {C H : Mat d} {g m : Vec d} (hC : C.PosDef) (hH0 : 0 ≤ H) (hτ : 0 < τ)
    (hM : τ • (CFC.sqrt C * H * CFC.sqrt C) ≤ 1) :
    (riemStep τ g H (m, C)).2⁻¹ ≤
      Real.exp (-τ) • (C⁻¹ + ((Real.exp 1 - 1) * τ) • H) := by
  have hHp := Matrix.nonneg_iff_posSemidef.1 hH0
  have hH : H.IsSymm := by
    have := hHp.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hM0 : 0 ≤ CFC.sqrt C * H * CFC.sqrt C := by
    have := conj_le (CFC.sqrt C) hH0
    rwa [(posDef_isSymm (sqrt_posDef hC)).eq, Matrix.mul_zero, Matrix.zero_mul] at this
  obtain ⟨Q, U, w, h1, h2, h3, h4, h5, _, h7⟩ :=
    riemStep_factor (τ := τ) (g := g) (m := m) hC hH
  have hw0 : ∀ i, 0 ≤ w i := by
    rw [← smul_one_le_diag_iff h1 h2, ← h3, zero_smul]; exact hM0
  have hw1 : ∀ i, w i ≤ τ⁻¹ := by
    rw [← diag_le_smul_one_iff h1 h2, ← h3]
    have := smul_mono (inv_pos.2 hτ).le hM
    rwa [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul] at this
  rw [h7, h4]
  conv_rhs => rw [h5]
  rw [smul_add, smul_smul, ← conj_combo]
  refine conj_le Q (diagonal_mono fun i => ?_)
  have hx : τ * w i ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hw1 i) hτ.le
    rwa [mul_inv_cancel₀ hτ.ne'] at this
  have := Scalar.exp_chord (mul_nonneg hτ.le (hw0 i)) hx
  calc Real.exp (-(τ * (1 - w i))) = Real.exp (-τ) * Real.exp (τ * w i) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-τ) * (1 + (Real.exp 1 - 1) * (τ * w i)) := by gcongr
    _ = _ := by ring

/-- Lemma B.1, one step, upper covariance bound for the Riemannian update. -/
theorem riemStep_le {C H : Mat d} {g m : Vec d} (hα : 0 < α) (hC : C.PosDef)
    (hCΛ : C ≤ Λ • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ) (hH : α • (1 : Mat d) ≤ H ∧ H ≤ β • (1 : Mat d))
    (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹) (hαβ : α ≤ β) :
    (riemStep τ g H (m, C)).2 ≤ Λ • (1 : Mat d) := by
  have hΛ0 : 0 < Λ := (inv_pos.2 hα).trans_le hΛ
  have hαΛ : 1 ≤ α * Λ := by
    have := mul_le_mul_of_nonneg_left hΛ hα.le
    rwa [mul_inv_cancel₀ hα.ne'] at this
  have hτ1 : τ ≤ 1 := hτ'.trans (inv_le_one_of_one_le₀ (hαΛ.trans (by gcongr)))
  have hHs : H.IsSymm := by
    have h0 : 0 ≤ H := by
      have := (smul_one_mono (d := d) hα.le).trans hH.1
      rwa [zero_smul] at this
    have := (Matrix.nonneg_iff_posSemidef.1 h0).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine le_of_inv_ge (riemStep_posDef hC hHs) hΛ0 (le_trans ?_ (riemStep_inv_lower hC hHs))
  refine combo_ge (by linarith) hτ.le (inv_ge hC hΛ0 hCΛ) hH.1 ?_
  have : Λ⁻¹ ≤ α := inv_le_of_inv_le₀ hα hΛ
  nlinarith

/-- Lemma B.1, one step, upper covariance bound for the Bregman update. -/
theorem bregStep_le {C H : Mat d} {g m : Vec d} (hα : 0 < α) (hC : C.PosDef)
    (hCΛ : C ≤ Λ • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ) (hH : α • (1 : Mat d) ≤ H) (hτ : 0 < τ) :
    (bregStep τ g H (m, C)).2 ≤ Λ • (1 : Mat d) := by
  have hΛ0 : 0 < Λ := (inv_pos.2 hα).trans_le hΛ
  have h0 : 0 ≤ H := by
    have := (smul_one_mono (d := d) hα.le).trans hH
    rwa [zero_smul] at this
  obtain ⟨hp, hi⟩ := bregStep_inv (g := g) (m := m) hC h0 hτ
  have h1 : (0 : ℝ) < 1 + τ := by linarith
  refine le_of_inv_ge hp hΛ0 ?_
  rw [hi, smul_add, smul_smul]
  refine combo_ge (inv_pos.2 h1).le (by positivity) (inv_ge hC hΛ0 hCΛ) hH ?_
  have : Λ⁻¹ ≤ α := inv_le_of_inv_le₀ hα hΛ
  calc Λ⁻¹ = (1 + τ)⁻¹ * Λ⁻¹ + (1 + τ)⁻¹ * τ * Λ⁻¹ := by field_simp
    _ ≤ _ := by gcongr

/-- Lemma B.1, one step, lower covariance bound for the Riemannian update. -/
theorem riemStep_ge {C H : Mat d} {g m : Vec d} (hα : 0 < α) (hC : C.PosDef)
    (hCl : (2 * β)⁻¹ • (1 : Mat d) ≤ C) (hCu : C ≤ α⁻¹ • (1 : Mat d))
    (hH : α • (1 : Mat d) ≤ H ∧ H ≤ β • (1 : Mat d)) (hαβ : α ≤ β)
    (hτ : 0 < τ) (hτ' : τ ≤ (β * α⁻¹)⁻¹) :
    (2 * β)⁻¹ • (1 : Mat d) ≤ (riemStep τ g H (m, C)).2 := by
  have hβ : 0 < β := hα.trans_le hαβ
  have h0 : 0 ≤ H := by
    have := (smul_one_mono (d := d) hα.le).trans hH.1
    rwa [zero_smul] at this
  have hHs : H.IsSymm := by
    have := (Matrix.nonneg_iff_posSemidef.1 h0).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hM : τ • (CFC.sqrt C * H * CFC.sqrt C) ≤ 1 := by
    have h := smul_mono hτ.le (conj_sqrt_bounds hC hCu h0 hH.2 hβ.le).2
    rw [smul_smul] at h
    refine h.trans ((smul_one_mono ?_).trans (one_smul ℝ (1 : Mat d)).le)
    have hp : 0 < β * α⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right hτ' hp.le
    rwa [inv_mul_cancel₀ hp.ne'] at this
  refine ge_of_inv_le (riemStep_posDef hC hHs) (by positivity)
    ((riemStep_inv_upper hC h0 hτ hM).trans ?_)
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  rw [smul_add, smul_smul]
  refine combo_le (Real.exp_pos _).le (by have := Real.exp_pos (-τ); have : 0 < Real.exp 1 - 1 := by linarith
                                          positivity) (inv_le (by positivity) hCl) hH.2 ?_
  have h2 : 2 + (Real.exp 1 - 1) * τ ≤ 2 * Real.exp τ := by
    nlinarith [Real.add_one_le_exp τ]
  calc Real.exp (-τ) * (2 * β) + Real.exp (-τ) * ((Real.exp 1 - 1) * τ) * β
      = Real.exp (-τ) * (2 + (Real.exp 1 - 1) * τ) * β := by ring
    _ ≤ Real.exp (-τ) * (2 * Real.exp τ) * β := by gcongr
    _ = 2 * β * (Real.exp (-τ) * Real.exp τ) := by ring
    _ = 2 * β := by rw [← Real.exp_add]; simp

/-- Lemma B.1, one step, lower covariance bound for the Bregman update. -/
theorem bregStep_ge {C H : Mat d} {g m : Vec d} (hβ : 0 < β) (hC : C.PosDef)
    (hCl : β⁻¹ • (1 : Mat d) ≤ C) (hH0 : 0 ≤ H) (hH : H ≤ β • (1 : Mat d)) (hτ : 0 < τ) :
    β⁻¹ • (1 : Mat d) ≤ (bregStep τ g H (m, C)).2 := by
  obtain ⟨hp, hi⟩ := bregStep_inv (g := g) (m := m) hC hH0 hτ
  have h1 : (0 : ℝ) < 1 + τ := by linarith
  refine ge_of_inv_le hp hβ ?_
  rw [hi, smul_add, smul_smul]
  refine combo_le (inv_pos.2 h1).le (by positivity) (inv_le hβ hCl) hH (le_of_eq ?_)
  field_simp

end FisherRaoGVI
