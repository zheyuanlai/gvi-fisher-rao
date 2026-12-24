module

public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Scalar
public import Mathlib.Tactic

/-! # Strong convexity of `-log det` on `{0 ≺ R ≼ s I}`, used in Lemma 3.3 -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ}

namespace LogDetAux

/-- Simultaneous diagonalization by congruence of two positive definite matrices. -/
theorem exists_congr_diag {R T : Mat d} (hR : R.PosDef) (hT : T.PosDef) :
    ∃ (B : Mat d) (μ : Fin d → ℝ), IsUnit B ∧ (∀ i, 0 < μ i) ∧ R = B * Bᵀ ∧
      T = B * Matrix.diagonal μ * Bᵀ := by
  have hS := sqrt_posDef hR
  have hSu : IsUnit (CFC.sqrt R).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have hSt : (CFC.sqrt R)ᵀ = CFC.sqrt R := posDef_isSymm hS
  have hSR := sqrt_mul_sqrt hR
  set S := CFC.sqrt R
  have hTt : Tᵀ = T := posDef_isSymm hT
  have hsymm : (S⁻¹ * T * S⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt, hTt,
      Matrix.mul_assoc]
  obtain ⟨U, μ, h1, h2, h3⟩ := exists_diag hsymm
  have hUu : IsUnit U := IsUnit.of_mul_eq_one _ h1
  have hB : IsUnit (S * U) := hS.isUnit.mul hUu
  have hTe : T = S * U * Matrix.diagonal μ * (S * U)ᵀ := by
    have : S * (S⁻¹ * T * S⁻¹) * S = T := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hSu, Matrix.one_mul]
    rw [← this, h3, Matrix.transpose_mul, hSt]
    simp only [Matrix.mul_assoc]
  refine ⟨S * U, μ, hB, ?_, ?_, hTe⟩
  · have hT' := hT
    rw [hTe, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      Matrix.IsUnit.posDef_star_right_conjugate_iff hB] at hT'
    exact Matrix.posDef_diagonal_iff.1 hT'
  · rw [Matrix.transpose_mul, hSt, Matrix.mul_assoc, ← Matrix.mul_assoc U, h1, Matrix.one_mul, hSR]

/-- `X Xᵀ ≤ s` implies `Xᵀ X ≤ s`. -/
theorem gram_le {X : Mat d} {s : ℝ} (hX : IsUnit X) (hs : 0 < s)
    (h : X * Xᵀ ≤ s • (1 : Mat d)) : Xᵀ * X ≤ s • (1 : Mat d) := by
  have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).1 hX
  have hXtd : IsUnit Xᵀ.det := by rwa [Matrix.det_transpose]
  have hpd : (X * Xᵀ).PosDef := by
    have := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := (1 : Mat d)) hX).2 .one
    simpa [Matrix.star_eq_conjTranspose] using this
  have h1 := conj_le X (inv_anti hpd h)
  have h2 : Xᵀ * (X * Xᵀ)⁻¹ * X = 1 := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXtd, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hXd]
  have h3 : (s • (1 : Mat d))⁻¹ = s⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [h2, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.le_iff] at h1
  have h4 := h1.smul hs.le
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h4
  exact Matrix.le_iff.2 h4

end LogDetAux

open LogDetAux in
theorem logDet_strong_convex {R T : Mat d} {s : ℝ} (hR : R.PosDef) (hT : T.PosDef) (hs : 0 < s)
    (hRs : R ≤ s • (1 : Mat d)) (hTs : T ≤ s • (1 : Mat d)) :
    -Real.log R.det - (R⁻¹ * (T - R)).trace + frobSq (T - R) / (2 * s ^ 2) ≤ -Real.log T.det := by
  obtain ⟨B, μ, hB, hμ, rfl, rfl⟩ := exists_congr_diag hR hT
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).1 hB
  have hBtd : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hsub : B * Matrix.diagonal μ * Bᵀ - B * Bᵀ
      = B * Matrix.diagonal (fun i => μ i - 1) * Bᵀ := by
    have : Matrix.diagonal (fun i => μ i - 1) = Matrix.diagonal μ - (1 : Mat d) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  -- the linear term
  have htr : ((B * Bᵀ)⁻¹ * (B * Matrix.diagonal μ * Bᵀ - B * Bᵀ)).trace = ∑ i, (μ i - 1) := by
    rw [hsub, Matrix.mul_inv_rev, Matrix.trace_mul_comm]
    have : B * Matrix.diagonal (fun i => μ i - 1) * Bᵀ * (Bᵀ⁻¹ * B⁻¹)
        = B * (Matrix.diagonal (fun i => μ i - 1) * B⁻¹) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, Matrix.mul_nonsing_inv _ hBtd, Matrix.one_mul,
        Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBd,
      Matrix.mul_one, Matrix.trace_diagonal]
  -- the determinant
  have hdet : Real.log (B * Matrix.diagonal μ * Bᵀ).det
      = Real.log (B * Bᵀ).det + ∑ i, Real.log (μ i) := by
    have h0 : (B * Bᵀ).det ≠ 0 := hR.det_pos.ne'
    have : (B * Matrix.diagonal μ * Bᵀ).det = (B * Bᵀ).det * ∏ i, μ i := by
      simp only [Matrix.det_mul, Matrix.det_diagonal]; ring
    rw [this, Real.log_mul h0 (Finset.prod_pos fun i _ => hμ i).ne',
      Real.log_prod fun i _ => (hμ i).ne']
  -- diagonal bounds on the Gram matrix
  have hG : Bᵀ * B ≤ s • (1 : Mat d) := gram_le hB hs hRs
  have hG1 : ∀ i, (Bᵀ * B) i i ≤ s := fun i => by
    have := (Matrix.le_iff.1 hG).diag_nonneg (i := i)
    simpa using this
  have hG2 : ∀ i, (Bᵀ * B) i i * μ i ≤ s := fun i => by
    have hD : IsUnit (Matrix.diagonal (fun i => √(μ i)) : Mat d) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact (Finset.prod_pos fun i _ => Real.sqrt_pos.2 (hμ i)).ne'
    have hX : B * Matrix.diagonal (fun i => √(μ i)) * (B * Matrix.diagonal (fun i => √(μ i)))ᵀ
        = B * Matrix.diagonal μ * Bᵀ := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        ← Matrix.mul_assoc]
      simp only [Real.mul_self_sqrt (hμ _).le]
    have h := gram_le (hB.mul hD) hs (hX ▸ hTs)
    have := (Matrix.le_iff.1 h).diag_nonneg (i := i)
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    have e : √(μ i) * ((Bᵀ * B) i i * √(μ i)) = (Bᵀ * B) i i * μ i := by
      rw [mul_left_comm, Real.mul_self_sqrt (hμ i).le]
    linarith
  -- the quadratic term
  have hF : frobSq (B * Matrix.diagonal μ * Bᵀ - B * Bᵀ)
      ≤ s * ∑ i, (Bᵀ * B) i i * (μ i - 1) ^ 2 := by
    rw [hsub, frobSq_eq_trace]
    set D : Mat d := Matrix.diagonal (fun i => μ i - 1) with hDdef
    have hDt : Dᵀ = D := Matrix.diagonal_transpose _
    have e1 : ((B * D * Bᵀ)ᵀ * (B * D * Bᵀ)).trace = ((Bᵀ * B) * (D * (Bᵀ * B) * D)).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDt]
      have : B * (D * Bᵀ) * (B * D * Bᵀ) = (B * (D * (Bᵀ * B) * D)) * Bᵀ := by
        simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hpsd : 0 ≤ D * (Bᵀ * B) * D := by
      rw [Matrix.nonneg_iff_posSemidef]
      have := Matrix.posSemidef_conjTranspose_mul_self (B * D)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hDt,
        Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc D] at this
    rw [e1]
    refine (trace_mul_mono hG hpsd).trans (le_of_eq ?_)
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, hDdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hkey : frobSq (B * Matrix.diagonal μ * Bᵀ - B * Bᵀ) / (2 * s ^ 2)
      ≤ ∑ i, (μ i - 1 - Real.log (μ i)) := by
    rw [div_le_iff₀ (by positivity)]
    refine hF.trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hm : 0 < max (μ i) 1 := lt_max_of_lt_right one_pos
    have h1 := Scalar.sub_log_lower (hμ i)
    have h2 : (Bᵀ * B) i i * max (μ i) 1 ≤ s := by
      rcases max_cases (μ i) 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact hG2 i
      · simpa using hG1 i
    rw [div_le_iff₀ (by positivity)] at h1
    have hG0 : 0 ≤ (Bᵀ * B) i i := by
      have := (Matrix.posSemidef_conjTranspose_mul_self B).diag_nonneg (i := i)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hq : 0 ≤ μ i - 1 - Real.log (μ i) := by linarith [Real.log_le_sub_one_of_pos (hμ i)]
    calc s * ((Bᵀ * B) i i * (μ i - 1) ^ 2)
        ≤ s * ((Bᵀ * B) i i * ((μ i - 1 - Real.log (μ i)) * (2 * max (μ i) 1))) := by gcongr
      _ = 2 * s * (μ i - 1 - Real.log (μ i)) * ((Bᵀ * B) i i * max (μ i) 1) := by ring
      _ ≤ 2 * s * (μ i - 1 - Real.log (μ i)) * s := by gcongr
      _ = (μ i - 1 - Real.log (μ i)) * (2 * s ^ 2) := by ring
  rw [htr, hdet]
  rw [Finset.sum_sub_distrib] at hkey
  linarith

end FisherRaoGVI
