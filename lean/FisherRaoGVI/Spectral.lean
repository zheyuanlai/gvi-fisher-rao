module

public import FisherRaoGVI.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-! # Matrix tools: Loewner order, traces, square roots, exponentials -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ}

namespace SpectralAux

theorem transpose_eq {A : Mat d} (h : A.PosSemidef) : Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.isHermitian

theorem isHermitian_iff {A : Mat d} : A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem conj_posSemidef {A : Mat d} (h : A.PosSemidef) (T : Mat d) : (Tᵀ * A * T).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same T

theorem conj_posSemidef' {A : Mat d} (h : A.PosSemidef) (T : Mat d) : (T * A * Tᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same T

theorem diag_posSemidef_iff {U : Mat d} {w : Fin d → ℝ} (h' : Uᵀ * U = 1) :
    (U * Matrix.diagonal w * Uᵀ).PosSemidef ↔ ∀ i, 0 ≤ w i := by
  rw [← Matrix.posSemidef_diagonal_iff]
  refine ⟨fun h => ?_, fun h => conj_posSemidef' h U⟩
  have := conj_posSemidef h U
  rwa [show Uᵀ * (U * Matrix.diagonal w * Uᵀ) * U = (Uᵀ * U) * Matrix.diagonal w * (Uᵀ * U) by
    noncomm_ring, h', one_mul, mul_one] at this

theorem diag_smul_one {U : Mat d} (h : U * Uᵀ = 1) (c : ℝ) :
    c • (1 : Mat d) = U * Matrix.diagonal (fun _ => c) * Uᵀ := by
  rw [← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one, smul_mul_assoc, h]

theorem frobSq_trace (M : Mat d) : frobSq M = (Mᵀ * M).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

theorem posSemidef_iff_inner {M : Mat d} (h : Mᵀ = M) :
    M.PosSemidef ↔ ∀ v : Vec d, 0 ≤ inner ℝ v (act M v) := by
  simp only [act, Matrix.inner_toEuclideanCLM]
  refine ⟨fun hM v => by simpa using hM.dotProduct_mulVec_nonneg v.ofLp, fun hM => ?_⟩
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff.2 h) fun x => ?_
  simpa using hM (WithLp.toLp 2 x)

theorem inner_act_sub_smul (M : Mat d) (c : ℝ) (v : Vec d) :
    inner ℝ v (act (M - c • 1) v) = inner ℝ v (act M v) - c * ‖v‖ ^ 2 := by
  simp [act, inner_sub_right, inner_smul_right]

theorem inner_act_smul_sub (M : Mat d) (c : ℝ) (v : Vec d) :
    inner ℝ v (act (c • 1 - M) v) = c * ‖v‖ ^ 2 - inner ℝ v (act M v) := by
  simp [act, inner_sub_right, inner_smul_right]

theorem sqrt_transpose (C : Mat d) : (CFC.sqrt C)ᵀ = CFC.sqrt C :=
  transpose_eq (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C))

end SpectralAux

open SpectralAux

/-- Every symmetric matrix is `U diag(w) Uᵀ` with `U` orthogonal. -/
theorem exists_diag {M : Mat d} (h : M.IsSymm) :
    ∃ (U : Mat d) (w : Fin d → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ M = U * Matrix.diagonal w * Uᵀ := by
  have hM : M.IsHermitian := isHermitian_iff.2 h
  refine ⟨hM.eigenvectorUnitary, hM.eigenvalues, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using this

theorem exp_diag {U : Mat d} {w : Fin d → ℝ} (h : U * Uᵀ = 1) :
    NormedSpace.exp (U * Matrix.diagonal w * Uᵀ) =
      U * Matrix.diagonal (fun i => Real.exp (w i)) * Uᵀ := by
  have hU : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv h
  have hu : IsUnit U := IsUnit.of_mul_eq_one _ h
  rw [← hU, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal]
  congr 3
  ext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

theorem sqrt_diag {U : Mat d} {w : Fin d → ℝ} (h : Uᵀ * U = 1) (hw : ∀ i, 0 ≤ w i) :
    CFC.sqrt (U * Matrix.diagonal w * Uᵀ) =
      U * Matrix.diagonal (fun i => √(w i)) * Uᵀ := by
  refine CFC.sqrt_unique ?_ ((diag_posSemidef_iff h).2 fun i => Real.sqrt_nonneg _).nonneg
  rw [show ∀ D : Mat d, U * D * Uᵀ * (U * D * Uᵀ) = U * (D * (Uᵀ * U) * D) * Uᵀ by
    intro D; noncomm_ring, h, mul_one, Matrix.diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (hw _)]

theorem smul_one_le_diag_iff {U : Mat d} {w : Fin d → ℝ} {c : ℝ} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) :
    c • (1 : Mat d) ≤ U * Matrix.diagonal w * Uᵀ ↔ ∀ i, c ≤ w i := by
  rw [Matrix.le_iff, diag_smul_one h, ← sub_mul, ← mul_sub, Matrix.diagonal_sub,
    diag_posSemidef_iff h']
  simp only [sub_nonneg]

theorem diag_le_smul_one_iff {U : Mat d} {w : Fin d → ℝ} {c : ℝ} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) :
    U * Matrix.diagonal w * Uᵀ ≤ c • (1 : Mat d) ↔ ∀ i, w i ≤ c := by
  rw [Matrix.le_iff, diag_smul_one h, ← sub_mul, ← mul_sub, Matrix.diagonal_sub,
    diag_posSemidef_iff h']
  simp only [sub_nonneg]

theorem trace_diag {U : Mat d} {w : Fin d → ℝ} (h : Uᵀ * U = 1) :
    (U * Matrix.diagonal w * Uᵀ).trace = ∑ i, w i := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul, Matrix.trace_diagonal]

theorem frobSq_diag {U : Mat d} {w : Fin d → ℝ} (h : Uᵀ * U = 1) :
    frobSq (U * Matrix.diagonal w * Uᵀ) = ∑ i, w i ^ 2 := by
  rw [frobSq_trace, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, show ∀ D : Mat d, U * (D * Uᵀ) * (U * D * Uᵀ) =
      U * (D * (Uᵀ * U) * D) * Uᵀ by intro D; noncomm_ring, h, mul_one,
    Matrix.diagonal_mul_diagonal, trace_diag h]
  simp only [sq]

theorem frobSq_eq_trace (M : Mat d) : frobSq M = (Mᵀ * M).trace := by
  exact frobSq_trace M

theorem frobSq_nonneg (M : Mat d) : 0 ≤ frobSq M := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem posDef_isSymm {C : Mat d} (h : C.PosDef) : C.IsSymm := by
  exact transpose_eq h.posSemidef

theorem sqrt_posDef {C : Mat d} (h : C.PosDef) : (CFC.sqrt C).PosDef := by
  refine (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).posDef_iff_isUnit.2 ?_
  have h2 : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C h.posSemidef.nonneg
  refine isUnit_of_mul_isUnit_left (y := CFC.sqrt C) ?_
  rw [h2]; exact h.isUnit

theorem sqrt_mul_sqrt {C : Mat d} (h : C.PosDef) : CFC.sqrt C * CFC.sqrt C = C := by
  exact CFC.sqrt_mul_sqrt_self C h.posSemidef.nonneg

theorem smul_one_le_iff {M : Mat d} (h : M.IsSymm) {c : ℝ} :
    c • (1 : Mat d) ≤ M ↔ ∀ v : Vec d, c * ‖v‖ ^ 2 ≤ inner ℝ v (act M v) := by
  rw [Matrix.le_iff, posSemidef_iff_inner (by simp [h.eq])]
  simp only [inner_act_sub_smul, sub_nonneg]

theorem le_smul_one_iff {M : Mat d} (h : M.IsSymm) {c : ℝ} :
    M ≤ c • (1 : Mat d) ↔ ∀ v : Vec d, inner ℝ v (act M v) ≤ c * ‖v‖ ^ 2 := by
  rw [Matrix.le_iff, posSemidef_iff_inner (by simp [h.eq])]
  simp only [inner_act_smul_sub, sub_nonneg]

theorem inv_anti {A B : Mat d} (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef (Matrix.le_iff.1 hAB)
  have hA1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit)
  have hA2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit)
  have hB1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hB.isUnit)
  have tA := transpose_eq hA.inv.posSemidef
  have tB := transpose_eq hB.inv.posSemidef
  have key : A⁻¹ - B⁻¹ = (A⁻¹ - B⁻¹)ᵀ * A * (A⁻¹ - B⁻¹) + (B⁻¹)ᵀ * (B - A) * B⁻¹ := by
    rw [Matrix.transpose_sub, tA, tB]
    calc A⁻¹ - B⁻¹ = 1 * A⁻¹ - 1 * B⁻¹ - B⁻¹ * 1 + 1 * B⁻¹ := by noncomm_ring
      _ = (A⁻¹ * A) * A⁻¹ - (A⁻¹ * A) * B⁻¹ - B⁻¹ * (A * A⁻¹) + (B⁻¹ * B) * B⁻¹ := by
        rw [hA1, hA2, hB1]
      _ = _ := by noncomm_ring
  rw [Matrix.le_iff, key]
  exact (conj_posSemidef hA.posSemidef _).add (conj_posSemidef (Matrix.le_iff.1 hAB) _)

theorem conj_le {A B : Mat d} (T : Mat d) (h : A ≤ B) : Tᵀ * A * T ≤ Tᵀ * B * T := by
  rw [Matrix.le_iff, ← sub_mul, ← mul_sub]
  exact conj_posSemidef (Matrix.le_iff.1 h) T

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {A B : Mat d} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ (A * B).trace := by
  have h : (CFC.sqrt A * B * (CFC.sqrt A)ᵀ).PosSemidef := 
    conj_posSemidef' (Matrix.nonneg_iff_posSemidef.1 hB) _
  rw [← CFC.sqrt_mul_sqrt_self A hA, mul_assoc, Matrix.trace_mul_comm]
  simpa only [sqrt_transpose] using h.trace_nonneg

theorem trace_mul_mono {A B D : Mat d} (hAB : A ≤ B) (hD : 0 ≤ D) :
    (A * D).trace ≤ (B * D).trace := by
  rw [← sub_nonneg, ← Matrix.trace_sub, ← sub_mul]
  exact trace_mul_nonneg (sub_nonneg.2 hAB) hD

/-- `‖C^{1/2} D‖_F² ≤ Λ ‖D‖_F²` when `C ≼ Λ I`. -/
theorem frobSq_sqrt_mul_le {C : Mat d} {Λ : ℝ} (hC : C.PosDef) (h : C ≤ Λ • (1 : Mat d)) (D : Mat d) :
    frobSq (CFC.sqrt C * D) ≤ Λ * frobSq D := by
  have hD : 0 ≤ D * Dᵀ := by
    simpa using (conj_posSemidef' Matrix.PosSemidef.one D).nonneg
  have := trace_mul_mono h hD
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm D,
    ← mul_assoc, Matrix.trace_mul_comm _ Dᵀ, ← mul_assoc] at this
  rw [frobSq_trace, frobSq_trace, Matrix.transpose_mul, sqrt_transpose]
  rwa [show Dᵀ * CFC.sqrt C * (CFC.sqrt C * D) = Dᵀ * (CFC.sqrt C * CFC.sqrt C) * D by
    noncomm_ring, sqrt_mul_sqrt hC]

/-- `C^{1/2} H C^{1/2}` lies between the products of the bounds. -/
theorem conj_sqrt_bounds {C H : Mat d} {Λ β : ℝ} (hC : C.PosDef) (hCΛ : C ≤ Λ • (1 : Mat d))
    (hH0 : 0 ≤ H) (hH : H ≤ β • (1 : Mat d)) (hβ : 0 ≤ β) :
    0 ≤ CFC.sqrt C * H * CFC.sqrt C ∧
      CFC.sqrt C * H * CFC.sqrt C ≤ (β * Λ) • (1 : Mat d) := by
  have h1 := conj_le (CFC.sqrt C) hH0
  have h2 := conj_le (CFC.sqrt C) hH
  rw [sqrt_transpose] at h1 h2
  refine ⟨by simpa using h1, h2.trans ?_⟩
  rw [mul_smul_comm, mul_one, smul_mul_assoc, sqrt_mul_sqrt hC, mul_smul, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 hCΛ).smul hβ

end FisherRaoGVI
