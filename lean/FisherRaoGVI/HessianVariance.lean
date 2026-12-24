module

public import FisherRaoGVI.Sampling
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Optimum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! # Proposition 5.2: Hessian variance under curvature bounds -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d B : ℕ} [NeZero d] {V : Vec d → ℝ}

/-- `v_aff = (κ_aff - 1)² / (4 κ_aff)`. -/
noncomputable def vAff (V : Vec d → ℝ) : ℝ := (kappaAff V - 1) ^ 2 / (4 * kappaAff V)

namespace HessianVarianceAux

omit [NeZero d] in
theorem normalized (hV : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := hV.bounds
  exact ⟨α, β, hV.contDiff, h0, h1, fun θ => by simpa only [inv_one] using h2 θ⟩

omit [NeZero d] in
/-- Integration commutes with the linear functionals `D ↦ tr(N D)`. -/
theorem trace_hess {α β : ℝ} (h : Normalized V α β) (a : Param d) (N : Mat d) :
    Integrable (fun θ => (N * hess V θ).trace) (law a) ∧
      ∫ θ, (N * hess V θ).trace ∂law a = (N * meanHess V a).trace := by
  have : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  have hi (i j : Fin d) : Integrable (fun θ => hess V θ i j) (law a) :=
    Integrable.of_bound (h.hess_entry_continuous i j).aestronglyMeasurable β
      (.of_forall fun θ => h.hess_entry_bound θ i j)
  have hi' (i j : Fin d) : Integrable (fun θ => N i j * hess V θ j i) (law a) :=
    (hi j i).const_mul _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi' i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi' i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi' i j]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl

omit [NeZero d] in
/-- The trace inequality `0 ≤ tr((D - αA)(βA - D))`, rearranged so that the bound is affine in `D`. -/
theorem pointwise {A D M : Mat d} {α β : ℝ} (hD : D.IsSymm) (hM : M.IsSymm)
    (h₁ : α • A ≤ D) (h₂ : D ≤ β • A) :
    frobSq (D - M) ≤ (((α + β) • A - (2 : ℝ) • M) * D).trace - α * β * (A * A).trace
      + (M * M).trace := by
  have h := trace_mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)
  rw [frobSq_eq_trace, (hD.sub hM).eq]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm D] at h ⊢
  linarith

omit [NeZero d] in
/-- Completing the square. -/
theorem complete_square {A M : Mat d} {α β : ℝ} (hA : A.IsSymm) (hM : M.IsSymm)
    (hα : 0 < α) (hβ : 0 < β) :
    (((α + β) • A - (2 : ℝ) • M) * M).trace - α * β * (A * A).trace + (M * M).trace ≤
      (β / α - 1) ^ 2 / (4 * (β / α)) * frobSq M := by
  have h := frobSq_nonneg ((2 * α * β) • A - (α + β) • M)
  rw [frobSq_eq_trace, ((hA.smul _).sub (hM.smul _)).eq] at h
  rw [frobSq_eq_trace, hM.eq]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm M A] at h ⊢
  have e : (β / α - 1) ^ 2 / (4 * (β / α)) = (β - α) ^ 2 / (4 * α * β) := by field_simp
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

omit [NeZero d] in
theorem frobSq_one : frobSq (1 : Mat d) = d := by
  simp [frobSq_eq_trace]

omit [NeZero d] in
theorem frobSq_le (M : Mat d) : frobSq M ≤ 2 * d + 2 * frobSq (1 - M) := by
  rw [← frobSq_one (d := d)]
  simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (2 * (1 : Mat d) i j - M i j)]

theorem vAff_nonneg (hV : UniformCurvature V) : 0 ≤ vAff V := by
  have := one_le_kappaAff hV
  unfold vAff; positivity

omit [NeZero d] in
theorem optimal_eq_one (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    CFC.sqrt opt.2 * meanHess V opt * CFC.sqrt opt.2 = 1 := by
  obtain ⟨α, β, h⟩ := normalized hV
  have hu : IsUnit (CFC.sqrt opt.2).det := (sqrt_posDef ho.posDef).det_pos.ne'.isUnit
  rw [← (optimal_stationary h ho).2]
  nth_rw 2 [← sqrt_mul_sqrt ho.posDef]
  rw [Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.nonsing_inv_mul _ hu]

end HessianVarianceAux

open HessianVarianceAux

/-- Proposition 5.2, the weighted estimate. -/
theorem weighted_hessVar_le (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) {W : Mat d}
    (hW : W.PosDef) :
    ∫ θ, frobSq (CFC.sqrt W * (hess V θ - meanHess V a) * CFC.sqrt W) ∂law a ≤
      vAff V * frobSq (CFC.sqrt W * meanHess V a * CFC.sqrt W) := by
  have : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  obtain ⟨P, hP, hκ⟩ := exists_kappaAff hV
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  obtain ⟨_, _, h⟩ := normalized hV
  have hR := posDef_isSymm (sqrt_posDef hW)
  have hint := hessVar_integrable hV ha (CFC.sqrt W)
  rw [vAff, ← hκ, kappaRel]
  generalize alphaRel V P = α at *
  generalize betaRel V P = β at *
  generalize CFC.sqrt W = R at *
  have conj {X : Mat d} (hX : X.IsSymm) : (R * X * R).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, hR.eq, hX.eq, mul_assoc]
  have hA := conj (posDef_isSymm hP.inv)
  have hM := conj (meanHess_isSymm h a)
  set A := R * P⁻¹ * R with hAdef
  set M := R * meanHess V a * R with hMdef
  set N := (α + β) • A - (2 : ℝ) • M with hN
  have cyc (X : Mat d) : (N * (R * X * R)).trace = (R * N * R * X).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  obtain ⟨hi, he⟩ := trace_hess h a (R * N * R)
  have hle (θ : Vec d) : frobSq (R * (hess V θ - meanHess V a) * R) ≤
      (R * N * R * hess V θ).trace - α * β * (A * A).trace + (M * M).trace := by
    rw [mul_sub, sub_mul, ← cyc]
    refine pointwise (conj (h.hess_isSymm θ)) hM ?_ ?_
    · simpa [hR.eq, hAdef] using conj_le R (hb θ).1
    · simpa [hR.eq, hAdef] using conj_le R (hb θ).2
  refine (integral_mono hint ((hi.sub (integrable_const _)).add (integrable_const _)) hle).trans ?_
  rw [integral_add' (hi.sub (integrable_const _)) (integrable_const _),
    integral_sub' hi (integrable_const _), he, ← cyc]
  simpa using complete_square hA hM hα (hα.trans_le hαβ)

/-- (5.3), first inequality. -/
theorem hessVar_le (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    hessVar V a ≤ vAff V * frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) :=
  weighted_hessVar_le hV ha ha

/-- (5.3), second inequality. -/
theorem hessVar_le_grad (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    vAff V * frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) ≤
      2 * vAff V * d + 4 * vAff V * gradNormSq V a := by
  have h1 := frobSq_le (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
  have h2 : 0 ≤ inner ℝ (score V a) (act a.2 (score V a)) := by
    have := (smul_one_le_iff (posDef_isSymm ha) (c := 0)).1
      (by simpa using Matrix.nonneg_iff_posSemidef.2 ha.posSemidef) (score V a)
    simpa using this
  have h3 := mul_le_mul_of_nonneg_left h1 (vAff_nonneg hV)
  have h4 := mul_nonneg (vAff_nonneg hV) h2
  unfold gradNormSq
  linarith

/-- Proposition 5.2 at the optimizer. -/
theorem hessVar_optimal (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    hessVar V opt ≤ d * vAff V := by
  have h := hessVar_le hV ho.posDef
  rwa [optimal_eq_one hV ho, frobSq_one, mul_comm] at h

theorem samplingVar_stl_optimal (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (hB : 0 < B) :
    hessVar V opt / (2 * B) ≤ samplingVar .stl V B opt ∧
      samplingVar .stl V B opt ≤ 3 * hessVar V opt / (2 * B) := by
  refine ⟨hessVar_le_samplingVar hV ho.posDef hB _, (samplingVar_stl_le hV ho.posDef hB).trans_eq ?_⟩
  have h0 : frobSq (0 : Mat d) = 0 := by simp [frobSq]
  rw [optimal_eq_one hV ho, sub_self, h0]
  field_simp
  ring

/-- At the optimizer the plain variance exceeds the STL variance by `d / B`. -/
theorem samplingVar_sub_optimal (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (hB : 0 < B) : samplingVar .plain V B opt - samplingVar .stl V B opt = d / B := by
  rw [samplingVar_sub hV ho.posDef hB, optimal_eq_one hV ho, Matrix.trace_one, Fintype.card_fin]
  ring

end FisherRaoGVI
