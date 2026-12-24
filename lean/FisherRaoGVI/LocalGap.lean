module

public import FisherRaoGVI.LocalDefs
public import FisherRaoGVI.Remarks

/-! # Lemma D.3: a lower bound for the objective gap -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} [NeZero d] {V : Vec d → ℝ}

namespace LocalGapAux

omit [NeZero d] in
/-- All spectral quantities of `C` in terms of the eigenvalues of `C^{1/2}`. -/
theorem spectral {C : Mat d} (hC : C.PosDef) (hs : (CFC.sqrt C).IsHermitian) :
    (∀ i, 0 < hs.eigenvalues i) ∧ (CFC.sqrt C).trace = ∑ i, hs.eigenvalues i ∧
      frobSq (CFC.sqrt C - 1) = ∑ i, (hs.eigenvalues i - 1) ^ 2 ∧
      C.trace = ∑ i, hs.eigenvalues i ^ 2 ∧
      frobSq (C - 1) = ∑ i, (hs.eigenvalues i ^ 2 - 1) ^ 2 ∧
      Real.log C.det = 2 * ∑ i, Real.log (hs.eigenvalues i) := by
  set s := hs.eigenvalues with hsdef
  have hpos : ∀ i, 0 < s i := (sqrt_posDef hC).eigenvalues_pos
  set U : Mat d := (hs.eigenvectorUnitary : Mat d) with hU
  have h1 : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have h2 : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hs.eigenvectorUnitary
  have hS : CFC.sqrt C = U * Matrix.diagonal s * Uᵀ := by
    have := hs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have hC' : C = U * Matrix.diagonal (fun i => s i ^ 2) * Uᵀ := by
    conv_lhs => rw [← sqrt_mul_sqrt hC, hS]
    calc U * Matrix.diagonal s * Uᵀ * (U * Matrix.diagonal s * Uᵀ)
        = U * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s * Uᵀ := by noncomm_ring
      _ = _ := by
        rw [h2, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]; simp only [sq]
  have hsub : ∀ w : Fin d → ℝ, U * Matrix.diagonal w * Uᵀ - 1 =
      U * Matrix.diagonal (fun i => w i - 1) * Uᵀ := fun w => by
    rw [← Matrix.diagonal_sub w fun _ => 1, Matrix.diagonal_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, h1]
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS, trace_diag h2]
  · rw [hS, hsub, frobSq_diag h2]
  · rw [hC', trace_diag h2]
  · rw [hC', hsub, frobSq_diag h2]
  · have hd : (CFC.sqrt C).det = ∏ i, s i := by simpa using hs.det_eq_prod_eigenvalues
    rw [← sqrt_mul_sqrt hC, Matrix.det_mul, hd, ← sq, Real.log_pow,
      Real.log_prod fun i _ => (hpos i).ne']
    norm_num

theorem normalized (hV : UniformCurvature V) : Normalized V (alphaRel V 1) (betaRel V 1) := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hV Matrix.PosDef.one
  exact ⟨hV.contDiff, h2, h3, by simpa [CurvatureBounds] using h1⟩

theorem alphaRel_stdV : alphaRel (stdV d) 1 = 1 := by
  have hh : ∀ θ, hess (stdV d) θ = 1 := fun θ => by
    have := stdV_normalized.bounds θ
    exact le_antisymm (by simpa using this.2) (by simpa using this.1)
  have : {α : ℝ | ∀ θ, α • (1 : Mat d)⁻¹ ≤ hess (stdV d) θ} = Set.Iic 1 := by
    ext α
    simp [hh]
  rw [alphaRel, this, csSup_Iic]

end LocalGapAux

open LocalGapAux

/-- Lemma D.3. The numbers `s i` are the eigenvalues of `C^{1/2}`. -/
theorem gap_lower (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {a : Param d}
    (ha : a.2.PosDef) (hs : (CFC.sqrt a.2).IsHermitian) :
    alphaRel V 1 / 2 * ‖a.1‖ ^ 2 + ∑ i, (hs.eigenvalues i - 1 - Real.log (hs.eigenvalues i)
      + alphaRel V 1 / 2 * (hs.eigenvalues i - 1) ^ 2) ≤ gap V (0, 1) a := by
  have hN := normalized hV
  obtain ⟨-, htr, hfr, -, -, hdet⟩ := spectral ha hs
  obtain ⟨c, hc⟩ := objective_eq_energy hN
  obtain ⟨hg, hH⟩ := optimal_stationary hN ho
  have hS : (CFC.sqrt a.2)ᵀ = CFC.sqrt a.2 := posDef_isSymm (sqrt_posDef ha)
  have h := expected_lower hN 0 a.1 1 (CFC.sqrt a.2 - 1)
  have e1 : (1 : Mat d) * 1ᵀ = 1 := by simp
  have e2 : (1 + (CFC.sqrt a.2 - 1)) * (1 + (CFC.sqrt a.2 - 1))ᵀ = a.2 := by
    rw [add_sub_cancel, hS, sqrt_mul_sqrt ha]
  rw [e1, e2, zero_add, hg, ← hH, inv_one, inner_zero_left, Matrix.mul_one, Matrix.mul_one,
    Matrix.transpose_sub, hS, Matrix.transpose_one, Matrix.trace_sub, htr, hfr] at h
  rw [gap, hc _ ha, hc _ ho.posDef, energy, energy, hdet]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.det_one,
    Real.log_one, Matrix.trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Prod.mk.eta] at h ⊢
  linarith

/-- Lemma D.3, the consequence for small gaps. -/
theorem norm_le_of_gap (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {a : Param d}
    (ha : a.2.PosDef) (h : gap V (0, 1) a ≤ 1 / 32) :
    ‖Tan.ofParam a‖ ^ 2 ≤ 8 / alphaRel V 1 * gap V (0, 1) a := by
  have hα := (normalized hV).pos
  have hs : (CFC.sqrt a.2).IsHermitian := (sqrt_posDef ha).isHermitian
  have hg := gap_lower hV ho ha hs
  obtain ⟨hpos, -, -, -, hfr, -⟩ := spectral ha hs
  set s := hs.eigenvalues
  have hlog : ∀ i, 0 ≤ s i - 1 - Real.log (s i) := fun i => by
    linarith [Real.log_le_sub_one_of_pos (hpos i)]
  have hterm : ∀ i, 0 ≤ alphaRel V 1 / 2 * (s i - 1) ^ 2 := fun i => by positivity
  have hlt : ∀ i, s i ≤ 3 / 2 := fun i => by
    have h1 : s i - 1 - Real.log (s i) ≤ 1 / 32 := by
      have := Finset.single_le_sum (f := fun i => s i - 1 - Real.log (s i)
        + alphaRel V 1 / 2 * (s i - 1) ^ 2) (fun j _ => add_nonneg (hlog j) (hterm j))
        (Finset.mem_univ i)
      have h2 : 0 ≤ alphaRel V 1 / 2 * ‖a.1‖ ^ 2 := by positivity
      linarith [hterm i]
    -- `log s = 2 log √s ≤ 2 (√s - 1)`
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (hpos i))
    rw [Real.log_sqrt (hpos i).le] at h2
    have h3 := Real.sq_sqrt (hpos i).le
    nlinarith [Real.sqrt_nonneg (s i)]
  have hsym : (a.2 - 1)ᵀ = a.2 - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, show a.2ᵀ = a.2 from posDef_isSymm ha]
  have hsq : ∑ i, (s i ^ 2 - 1) ^ 2 ≤ 25 / 4 * ∑ i, (s i - 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have : (s i + 1) ^ 2 ≤ 25 / 4 := by nlinarith [hpos i, hlt i]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (s i - 1))]
  have hsum : alphaRel V 1 / 2 * (‖a.1‖ ^ 2 + ∑ i, (s i - 1) ^ 2) ≤ gap V (0, 1) a := by
    refine le_trans ?_ hg
    rw [mul_add, Finset.mul_sum]
    gcongr with i
    linarith [hlog i]
  have hn : ‖Tan.ofParam a‖ ^ 2 = ‖a.1‖ ^ 2 + (∑ i, (s i ^ 2 - 1) ^ 2) / 2 := by
    rw [Tan.norm_sq, Tan.ofParam, Tan.vec_mk, Tan.mat_mk hsym, hfr]
  rw [hn, div_mul_eq_mul_div, le_div_iff₀ hα]
  have h0 : 0 ≤ ∑ i, (s i - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg ‖a.1‖, mul_le_mul_of_nonneg_left hsq hα.le, mul_nonneg hα.le h0,
    mul_nonneg hα.le (sq_nonneg ‖a.1‖)]

/-- Lemma D.3, equality for the standard Gaussian target. -/
theorem gap_lower_eq {a : Param d} (ha : a.2.PosDef) (hs : (CFC.sqrt a.2).IsHermitian) :
    alphaRel (stdV d) 1 / 2 * ‖a.1‖ ^ 2 + ∑ i, (hs.eigenvalues i - 1 - Real.log (hs.eigenvalues i)
      + alphaRel (stdV d) 1 / 2 * (hs.eigenvalues i - 1) ^ 2) = gap (stdV d) (0, 1) a := by
  obtain ⟨-, -, -, htr, -, hdet⟩ := spectral ha hs
  have h0 := stdV_objective (d := d) (a := (0, 1)) Matrix.PosDef.one
  rw [alphaRel_stdV, gap, stdV_objective ha, h0, htr, hdet]
  have : ∀ i, hs.eigenvalues i - 1 - Real.log (hs.eigenvalues i)
      + 1 / 2 * (hs.eigenvalues i - 1) ^ 2 =
      hs.eigenvalues i ^ 2 / 2 - 1 / 2 - Real.log (hs.eigenvalues i) := fun i => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div, Matrix.det_one, Real.log_one,
    Matrix.trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    norm_zero]
  ring

end FisherRaoGVI
