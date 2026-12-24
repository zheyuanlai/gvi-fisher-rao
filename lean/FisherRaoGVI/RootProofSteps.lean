module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.ConvergenceComplements
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.LocalConvergence
public import FisherRaoGVI.Main
public import FisherRaoGVI.Normal
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Taylor
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

/-! # Section 3: displayed steps in the proof of Lemma 3.3

The two lower bounds behind (3.3), the bound on `∇_R f` used after (3.5), the last display, and the convex
set containing `C^{1/2}` and `C⋆^{1/2}`. The segment inequality
before (3.4) is `root_segment_inequality` in `GlobalProofSteps`. -/

@[expose] public section

open MeasureTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

/-- Proof of Lemma 3.3: `E[(u + D Z)ᵀ ∇²V(m + R Z) (u + D Z)] ≥ α (‖u‖² + ‖D‖_F²)`. -/
theorem root_potential_convexity (h : Normalized V α β) (m u : Vec d) (R D : Mat d) :
    α * (‖u‖ ^ 2 + frobSq D) ≤
      ∫ z, inner ℝ (u + act D z) (act (hess V (m + act R z)) (u + act D z)) ∂stdG d := by
  rw [← integral_norm_sq_affine, ← integral_const_mul]
  refine integral_mono ((ExpansionAux.integrable_affine_sq u D).const_mul α)
    (ConvergenceComplementsAux.pot_deriv_two h m u R D).1 fun z => ?_
  simpa only [ConvergenceComplementsAux.hess_inner] using
    TaylorAux.quad_lower h (m + act R z) (u + act D z)

/-- Proof of Lemma 3.3: `tr(R⁻¹ D R⁻¹ D) = ‖R^{-1/2} D R^{-1/2}‖_F² ≥ Λ⁻¹ ‖D‖_F²` when
`R ≼ √Λ I`. -/
theorem root_logDet_convexity {R D : Mat d} (hR : R.PosDef) (hD : D.IsSymm) {Λ : ℝ} (hΛ : 0 < Λ)
    (hRΛ : R ≤ √Λ • (1 : Mat d)) :
    (R⁻¹ * D * R⁻¹ * D).trace = frobSq ((CFC.sqrt R)⁻¹ * D * (CFC.sqrt R)⁻¹) ∧
      Λ⁻¹ * frobSq D ≤ frobSq ((CFC.sqrt R)⁻¹ * D * (CFC.sqrt R)⁻¹) := by
  refine ⟨by rw [AffineAux.frobSq_conj hR hD, mul_assoc (R⁻¹ * D)], ?_⟩
  have hu : IsUnit (CFC.sqrt R).det := (sqrt_posDef hR).det_pos.ne'.isUnit
  have h1 := (LocalConvergenceAux.frobSq_conj hR le_rfl (Real.sqrt_nonneg Λ)
    (by rw [zero_smul]; exact hR.posSemidef.nonneg) hRΛ
    ((CFC.sqrt R)⁻¹ * D * (CFC.sqrt R)⁻¹)).2
  rw [show CFC.sqrt R * ((CFC.sqrt R)⁻¹ * D * (CFC.sqrt R)⁻¹) * CFC.sqrt R = D by
    rw [mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one, ← mul_assoc,
      Matrix.mul_nonsing_inv _ hu, one_mul], Real.sq_sqrt hΛ.le] at h1
  rwa [inv_mul_le_iff₀ hΛ]

/-- Proof of Lemma 3.3: `‖∇_R f‖_F² ≤ ‖R⁻¹ (M - I)‖_F² ≤ ℓ⁻¹ ‖M - I‖_F²` when `C ≽ ℓ I`, for
`R = C^{1/2}` and `M = R H(a) R`. -/
theorem rootGrad_chain (h : Normalized V α β) {a : Param d} {l : ℝ} (hl : 0 < l)
    (h₁ : l • (1 : Mat d) ≤ a.2) {M : Mat d}
    (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) :
    frobSq (rootGrad V a) ≤ frobSq ((CFC.sqrt a.2)⁻¹ * (M - 1)) ∧
      frobSq ((CFC.sqrt a.2)⁻¹ * (M - 1)) ≤ l⁻¹ * frobSq (M - 1) := by
  have ha := NormalAux.posDef_of_ge hl h₁
  have hR := OptimumAux.sqrt_transpose ha
  have hu : IsUnit (CFC.sqrt a.2).det := (sqrt_posDef ha).det_pos.ne'.isUnit
  have hMs : Mᵀ = M := by
    rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, hR, (meanHess_isSymm h a).eq, mul_assoc]
  have e := (rootGrad_bound h hl h₁).1
  rw [← hM] at e
  constructor
  · set Y := (CFC.sqrt a.2)⁻¹ * (M - 1) with hY
    have hYt : (M - 1) * (CFC.sqrt a.2)⁻¹ = Yᵀ := by
      rw [hY, Matrix.transpose_mul, Matrix.transpose_sub, hMs, Matrix.transpose_one,
        Matrix.transpose_nonsing_inv, hR]
    have h2 : frobSq ((1 / 2 : ℝ) • (Y + Yᵀ)) ≤ (frobSq Y + frobSq Yᵀ) / 2 := by
      simp only [frobSq, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      nlinarith [sq_nonneg (Y i j - Yᵀ i j)]
    rw [LocalConvergenceAux.frobSq_transpose] at h2
    rw [e, hYt]
    linarith
  · have h3 := OptimumAux.le_frobSq_sqrt_mul ha h₁ ((CFC.sqrt a.2)⁻¹ * (M - 1))
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul] at h3
    rwa [le_inv_mul_iff₀ hl]

/-- Proof of Lemma 3.3, the last display:
`(α + Λ⁻¹) Δ(a) ≤ ℓ⁻¹ [gᵀ C g + ½ ‖M - I‖_F²] = ℓ⁻¹ ‖grad ℰ(a)‖_a²`. -/
theorem gradient_domination_chain (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    {l Λ : ℝ} (hl : 0 < l) (hΛ : α⁻¹ ≤ Λ) (h₁ : l • (1 : Mat d) ≤ a.2)
    (h₂ : a.2 ≤ Λ • (1 : Mat d)) {M : Mat d} (hM : M = CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) :
    (α + Λ⁻¹) * gap V opt a ≤
        l⁻¹ * (inner ℝ (score V a) (act a.2 (score V a)) + 1 / 2 * frobSq (M - 1)) ∧
      l⁻¹ * (inner ℝ (score V a) (act a.2 (score V a)) + 1 / 2 * frobSq (M - 1)) =
        l⁻¹ * gradNormSq V a := by
  have e : inner ℝ (score V a) (act a.2 (score V a)) + 1 / 2 * frobSq (M - 1) = gradNormSq V a := by
    have : frobSq (M - 1) = frobSq (1 - M) := by
      simp only [frobSq, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hM, gradNormSq]; ring
  rw [e, le_inv_mul_iff₀ hl, ← mul_assoc]
  exact ⟨gradient_domination h ho hl hΛ h₁ h₂, rfl⟩

/-- Proof of Lemma 3.3: `C_⋆ ≼ α⁻¹ I`, the square roots `R = C^{1/2}` and `R_⋆ = C_⋆^{1/2}` belong
to the convex set `{R ≻ 0 : R ≼ √Λ I}`, and so does the segment between them. -/
theorem root_convex_set (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) {Λ : ℝ} (hΛ : α⁻¹ ≤ Λ) (haΛ : a.2 ≤ Λ • (1 : Mat d)) :
    opt.2 ≤ α⁻¹ • (1 : Mat d) ∧
      Convex ℝ {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} ∧
      CFC.sqrt a.2 ∈ {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} ∧
      CFC.sqrt opt.2 ∈ {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} ∧
      segment ℝ (CFC.sqrt a.2) (CFC.sqrt opt.2) ⊆
        {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} := by
  have hc : Convex ℝ {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} := by
    intro x hx y hy s t hs ht hst
    refine ⟨?_, ?_⟩
    · rcases hs.eq_or_lt with rfl | hs
      · rw [zero_add] at hst; subst hst; simpa using hy.1
      · exact (hx.1.smul hs).add_posSemidef (hy.1.posSemidef.smul ht)
    · calc s • x + t • y ≤ s • (√Λ • (1 : Mat d)) + t • (√Λ • (1 : Mat d)) :=
          add_le_add (smul_le_smul_of_nonneg_left hx.2 hs) (smul_le_smul_of_nonneg_left hy.2 ht)
        _ = √Λ • (1 : Mat d) := by rw [← add_smul, hst, one_smul]
  have h1 : opt.2 ≤ α⁻¹ • (1 : Mat d) := (MainAux.optimal_bounds h ho).2
  have h2 : CFC.sqrt a.2 ∈ {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} :=
    ⟨sqrt_posDef ha, OptimumAux.sqrt_le ha haΛ⟩
  have h3 : CFC.sqrt opt.2 ∈ {R : Mat d | R.PosDef ∧ R ≤ √Λ • (1 : Mat d)} :=
    ⟨sqrt_posDef ho.posDef,
      OptimumAux.sqrt_le ho.posDef (h1.trans (NormalAux.smul_one_mono hΛ))⟩
  exact ⟨h1, hc, h2, h3, hc.segment_subset h2 h3⟩

end FisherRaoGVI
