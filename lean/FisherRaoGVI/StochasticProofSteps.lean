module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Basic
public import FisherRaoGVI.Complements
public import FisherRaoGVI.ConvergenceComplements
public import FisherRaoGVI.Descent
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.HessianVariance
public import FisherRaoGVI.KL
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Main
public import FisherRaoGVI.Normal
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.SampledDescent
public import FisherRaoGVI.Sampling
public import FisherRaoGVI.SamplingExamples
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Stochastic
public import FisherRaoGVI.Taylor
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Tactic

/-! # The displays in the proofs of Theorems 4.1 and 5.3 and of Appendices C.1 and C.2

The one-step contraction and the descent estimate of Theorem 5.3 are `conditional_contraction` and
`conditional_descent`; the completed square of Proposition 5.2 is `complete_square_eq`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ}

namespace StochasticProofStepsAux

theorem klDiv_pullA {S : Mat d} (hS : IsUnit S.det) (b : Vec d) {a a' : Param d}
    (ha : a.2.PosDef) (ha' : a'.2.PosDef) :
    klDiv (law (pullA S b a)) (law (pullA S b a')) = klDiv (law a) (law a') := by
  have : IsProbabilityMeasure (law (pullA S b a)) := by unfold law; infer_instance
  have : IsProbabilityMeasure (law (pullA S b a')) := by unfold law; infer_instance
  rw [← AffineAux.klDiv_map_equiv (AffineAux.phi hS b), AffineAux.coe_phi, law_pullA hS ha,
    law_pullA hS ha']

/-- The Bregman display in the proof of Theorem 4.1, in normalized coordinates. -/
theorem breg_kl {α β : ℝ} (h : Normalized V α β) (opt : Param d) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) :
    gap V opt (bregUpdate V (2 * (β / α))⁻¹ a) ≤ gap V opt a - 1 / (2 * (β / α))⁻¹ *
        (klDiv (law (bregUpdate V (2 * (β / α))⁻¹ a)) (law a)).toReal ∧
      ((2 * (β / α))⁻¹) ^ 2 / (2 * (1 + (2 * (β / α))⁻¹ * (β / α)) ^ 2) * gradNormSq V a ≤
        (klDiv (law (bregUpdate V (2 * (β / α))⁻¹ a)) (law a)).toReal := by
  have hκ := NormalAux.kappa_ge h
  have hβ := h.pos.trans_le h.le
  have h1 := (conj_sqrt_bounds ha hC (NormalAux.meanHess_nonneg h a)
    (meanHess_bounds h a).2 hβ.le).2
  have h2 := bregUpdate_descent h ha hC (by rwa [← div_eq_mul_inv])
    (by positivity : 0 < (2 * (β / α))⁻¹)
    (by rw [← div_eq_mul_inv]; exact inv_anti₀ (by positivity) (by linarith))
  rw [← div_eq_mul_inv] at h1
  exact ⟨by unfold gap; linarith, bregUpdate_size h ha hκ h1 (by positivity)⟩

/-- `E‖R ∇²V(X) R - K‖²_F = ‖M - K‖²_F + Ψ(a)` with `R = C^{1/2}` and `K` constant. -/
theorem second_moment (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (K : Mat d) :
    Integrable (fun θ => frobSq (CFC.sqrt a.2 * hess V θ * CFC.sqrt a.2 - K)) (law a) ∧
      ∫ θ, frobSq (CFC.sqrt a.2 * hess V θ * CFC.sqrt a.2 - K) ∂law a =
        frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - K) + hessVar V a := by
  have : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  obtain ⟨α, β, h⟩ := HessianVarianceAux.normalized hV
  have hΨ := hessVar_integrable hV ha (CFC.sqrt a.2)
  rw [hessVar]
  generalize CFC.sqrt a.2 = R at *
  set N := (R * meanHess V a * R - K)ᵀ with hN
  obtain ⟨hi, he⟩ := HessianVarianceAux.trace_hess h a (R * N * R)
  have cyc (X : Mat d) : (N * (R * X * R)).trace = (R * N * R * X).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  have key (θ : Vec d) : frobSq (R * hess V θ * R - K) = frobSq (R * meanHess V a * R - K) +
      2 * ((R * N * R * hess V θ).trace - (R * N * R * meanHess V a).trace) +
        frobSq (R * (hess V θ - meanHess V a) * R) := by
    rw [← cyc, ← cyc, ← Matrix.trace_sub, ← mul_sub, ← sub_mul, ← mul_sub, hN,
      ← SampledDescentAux.frobSq_add]
    congr 1
    rw [mul_sub, sub_mul]; abel
  have i0 : Integrable (fun θ => 2 * ((R * N * R * hess V θ).trace -
      (R * N * R * meanHess V a).trace)) (law a) := (hi.sub (integrable_const _)).const_mul 2
  have i1 : Integrable (fun θ => frobSq (R * meanHess V a * R - K) +
      2 * ((R * N * R * hess V θ).trace - (R * N * R * meanHess V a).trace)) (law a) :=
    (integrable_const _).add i0
  simp only [key]
  refine ⟨i1.add hΨ, ?_⟩
  rw [integral_add i1 hΨ, integral_add (integrable_const _) i0, integral_const_mul,
    integral_sub hi (integrable_const _), he, integral_const, integral_const, probReal_univ,
    one_smul, one_smul, sub_self, mul_zero, add_zero]

end StochasticProofStepsAux

open StochasticProofStepsAux

/-! ## Theorem 4.1, Bregman update -/

/-- Proof of Theorem 4.1, Bregman update with `Δt = (2 κ_aff)⁻¹`:
`Δ(aₙ₊₁) ≤ Δ(aₙ) - Δt⁻¹ KL(ρₙ₊₁ ‖ ρₙ)` and
`KL(ρₙ₊₁ ‖ ρₙ) ≥ Δt² / (2 (1 + Δt κ_aff)²) ‖grad ℰ(aₙ)‖² = (2 Δt² / 9) ‖grad ℰ(aₙ)‖²`. -/
theorem breg_hessian_init_kl [NeZero d] (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) (m x : Vec d) (n : ℕ) :
    let τ := (2 * kappaAff V)⁻¹
    let a := fun n => (bregUpdate V τ)^[n] (m, (hess V x)⁻¹)
    gap V opt (a (n + 1)) ≤
        gap V opt (a n) - 1 / τ * (klDiv (law (a (n + 1))) (law (a n))).toReal ∧
      τ ^ 2 / (2 * (1 + τ * kappaAff V) ^ 2) * gradNormSq V (a n) ≤
        (klDiv (law (a (n + 1))) (law (a n))).toReal ∧
      τ ^ 2 / (2 * (1 + τ * kappaAff V) ^ 2) * gradNormSq V (a n) =
        2 * τ ^ 2 / 9 * gradNormSq V (a n) := by
  intro τ a
  have hκ1 := one_le_kappaAff hV
  have hτ : 0 < τ := by positivity
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have ho' := isOptimal_pull (b := 0) hS hV.contDiff ho
  have hi := fun n => bregUpdate_iterate_pull (b := 0) (a := (m, (hess V x)⁻¹)) hS hV
    (ConvergenceComplementsAux.hess_inv_posDef hV x) hτ n
  have hP : ∀ k, β⁻¹ • (1 : Mat d) ≤ (pullA S 0 (a k)).2 ∧
      (pullA S 0 (a k)).2 ≤ α⁻¹ • (1 : Mat d) := by
    intro k
    induction k with
    | zero => exact MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV hS h rfl
    | succ k ih =>
      have := (ConvergenceComplementsAux.breg_band h ho' hκ.le ih.1 ih.2).1
      rwa [← (hi k).2, ← Function.iterate_succ_apply' (bregUpdate (pullV V S 0) _), (hi (k + 1)).2]
        at this
  have key := breg_kl h (pullA S 0 opt) ((pullA_posDef hS).2 (hi n).1) (hP n).2
  rw [hκ] at key
  change gap _ _ (bregUpdate _ τ _) ≤ _ - 1 / τ * _ ∧ τ ^ 2 / (2 * (1 + τ * _) ^ 2) * _ ≤ _ at key
  rw [← (hi n).2, ← Function.iterate_succ_apply' (bregUpdate (pullV V S 0) _), (hi (n + 1)).2,
    (hi n).2, gap_pull hS hV.contDiff ho.posDef (hi _).1,
    gap_pull hS hV.contDiff ho.posDef (hi _).1, gradNormSq_pull hS hV (hi n).1,
    klDiv_pullA hS 0 (hi _).1 (hi _).1] at key
  refine ⟨key.1, key.2, ?_⟩
  rw [show τ * kappaAff V = 1 / 2 by simp only [τ]; field_simp]
  ring

/-! ## The variance split -/

/-- Section 5.1: the covariance component contributes exactly `Ψ(a) / (2 B)` to `𝖵(a)`, the rest is
the mean component `E‖C^{1/2} (ĝ - g)‖²`, for both estimators. -/
theorem samplingVar_split (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B)
    (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d =>
        ‖act (CFC.sqrt a.2) (scoreHat e V a ξ - score V a)‖ ^ 2) (batch d B) ∧
      samplingVar e V B a =
        ∫ ξ : Fin B → Vec d, ‖act (CFC.sqrt a.2) (scoreHat e V a ξ - score V a)‖ ^ 2 ∂batch d B +
          hessVar V a / (2 * B) := by
  have hn (ξ : Fin B → Vec d) : ‖act (CFC.sqrt a.2) (scoreHat e V a ξ - score V a)‖ ^ 2 =
      ∑ i, ((B : ℝ)⁻¹ * ∑ k, SamplingAux.term (SamplingAux.whiten V a) (SamplingAux.coef e) i (ξ k)
        - ∫ z, SamplingAux.term (SamplingAux.whiten V a) (SamplingAux.coef e) i z ∂stdG d) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [SamplingAux.act_scoreHat hV ha, neg_sq]
  have hi : Integrable (fun ξ : Fin B → Vec d =>
        ‖act (CFC.sqrt a.2) (scoreHat e V a ξ - score V a)‖ ^ 2) (batch d B) := by
    simp only [hn]
    exact integrable_finsetSum _ fun i _ => SamplingAux.integrable_mean hV ha _ i
  refine ⟨hi, ?_⟩
  rw [samplingVar, ← covariance_variance hV ha hB,
    ← integral_add hi (SamplingAux.integrable_cov hV ha)]
  simp only [SamplingAux.integrand_eq hV ha, hn]

/-- Proof of Proposition 5.1: the second moments of the one-sample Jacobians are their squared means
plus variances, `E‖C^{1/2} ∇²V(X) C^{1/2}‖²_F = ‖M‖²_F + Ψ(a)` for plain sampling and
`E‖I - C^{1/2} ∇²V(X) C^{1/2}‖²_F = ‖I - M‖²_F + Ψ(a)` for STL. -/
theorem jacobian_second_moment (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    (Integrable (fun θ => frobSq (CFC.sqrt a.2 * hess V θ * CFC.sqrt a.2)) (law a) ∧
      ∫ θ, frobSq (CFC.sqrt a.2 * hess V θ * CFC.sqrt a.2) ∂law a =
        frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + hessVar V a) ∧
    Integrable (fun θ => frobSq (1 - CFC.sqrt a.2 * hess V θ * CFC.sqrt a.2)) (law a) ∧
      ∫ θ, frobSq (1 - CFC.sqrt a.2 * hess V θ * CFC.sqrt a.2) ∂law a =
        frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + hessVar V a := by
  have h0 := second_moment hV ha 0
  have h1 := second_moment hV ha 1
  simp only [sub_zero] at h0
  simp only [← neg_sub (1 : Mat d), SamplingAux.frobSq_neg] at h1
  exact ⟨h0, h1⟩

/-! ## Proposition 5.2 -/

/-- Proof of Proposition 5.2: for `L ≼ D ≼ κ L`,
`0 ≤ tr((D - L) (κ L - D)) = (κ + 1) tr(LD) - tr D² - κ tr L²`. -/
theorem trace_curvature_expand {L D : Mat d} {κ : ℝ} (h1 : L ≤ D) (h2 : D ≤ κ • L) :
    0 ≤ ((D - L) * (κ • L - D)).trace ∧
      ((D - L) * (κ • L - D)).trace =
        (κ + 1) * (L * D).trace - (D * D).trace - κ * (L * L).trace := by
  refine ⟨trace_mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), ?_⟩
  simp only [mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm D L]
  ring

/-- Proof of Proposition 5.2: with `L = α_P W^{1/2} P⁻¹ W^{1/2}`, `D = W^{1/2} ∇²V(X) W^{1/2}` and
`M = E D`, one has `L ≼ D ≼ κ_P L` and
`E‖D - M‖²_F ≤ (κ_P + 1) tr(LM) - κ_P tr L² - tr M²`. The paper takes `P = P_aff`. -/
theorem weighted_second_moment_le [NeZero d] (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) {P W : Mat d} (hP : P.PosDef) (hW : W.PosDef) :
    let L := alphaRel V P • (CFC.sqrt W * P⁻¹ * CFC.sqrt W)
    let D := fun θ => CFC.sqrt W * hess V θ * CFC.sqrt W
    let M := CFC.sqrt W * meanHess V a * CFC.sqrt W
    (∀ θ, L ≤ D θ ∧ D θ ≤ kappaRel V P • L) ∧
      Integrable (fun θ => frobSq (D θ - M)) (law a) ∧
      ∫ θ, frobSq (D θ - M) ∂law a ≤
        (kappaRel V P + 1) * (L * M).trace - kappaRel V P * (L * L).trace - (M * M).trace := by
  have : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  obtain ⟨_, _, h⟩ := HessianVarianceAux.normalized hV
  have hR := posDef_isSymm (sqrt_posDef hW)
  have hint := hessVar_integrable hV ha (CFC.sqrt W)
  have hκ : kappaRel V P * alphaRel V P = betaRel V P := div_mul_cancel₀ _ hα.ne'
  generalize kappaRel V P = κ at *
  generalize alphaRel V P = α at *
  generalize betaRel V P = β at *
  generalize CFC.sqrt W = R at *
  intro L D M
  have conj {X : Mat d} (hX : X.IsSymm) : (R * X * R).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, hR.eq, hX.eq, mul_assoc]
  have hM : M.IsSymm := conj (meanHess_isSymm h a)
  have hLD (θ : Vec d) : L ≤ D θ ∧ D θ ≤ κ • L := by
    refine ⟨?_, ?_⟩
    · simpa [hR.eq, L, D] using conj_le R (hb θ).1
    · simpa [hR.eq, L, D, smul_smul, hκ] using conj_le R (hb θ).2
  have e (θ : Vec d) : D θ - M = R * (hess V θ - meanHess V a) * R := by
    simp only [D, M, mul_sub, sub_mul]
  simp only [← e] at hint
  refine ⟨hLD, hint, ?_⟩
  set N := (κ + 1) • L - (2 : ℝ) • M with hN
  have cyc (X : Mat d) : (N * (R * X * R)).trace = (R * N * R * X).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  obtain ⟨hi, he⟩ := HessianVarianceAux.trace_hess h a (R * N * R)
  have hle (θ : Vec d) : frobSq (D θ - M) ≤
      (R * N * R * hess V θ).trace + ((M * M).trace - κ * (L * L).trace) := by
    obtain ⟨t1, t2⟩ := trace_curvature_expand (hLD θ).1 (hLD θ).2
    have hD : (D θ).IsSymm := conj (h.hess_isSymm θ)
    rw [← cyc, frobSq_eq_trace, (hD.sub hM).eq, hN]
    change _ ≤ (((κ + 1) • L - (2 : ℝ) • M) * D θ).trace + _
    simp only [mul_sub, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (D θ) M]
    linarith
  refine (integral_mono hint (hi.add (integrable_const _)) hle).trans_eq ?_
  rw [integral_add' hi (integrable_const _), he, ← cyc, integral_const, probReal_univ, one_smul]
  change (((κ + 1) • L - (2 : ℝ) • M) * M).trace + _ = _
  simp only [sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ## Theorem 5.3 -/

/-- Proof of Theorem 5.3 (and of (5.3)): `‖I - M‖²_F ≤ 2 ‖grad ℰ‖²` and
`‖M‖²_F ≤ 2 d + 2 ‖I - M‖²_F ≤ 2 d + 4 ‖grad ℰ‖²` for `M = C^{1/2} H(a) C^{1/2}`. -/
theorem conj_meanHess_frob_le {a : Param d} (ha : a.2.PosDef) :
    let M := CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2
    frobSq (1 - M) ≤ 2 * gradNormSq V a ∧ frobSq M ≤ 2 * d + 2 * frobSq (1 - M) ∧
      2 * d + 2 * frobSq (1 - M) ≤ 2 * d + 4 * gradNormSq V a := by
  intro M
  have h1 := StochasticAux.inner_act_nonneg ha (score V a)
  have h2 : gradNormSq V a = inner ℝ (score V a) (act a.2 (score V a)) + frobSq (1 - M) / 2 := rfl
  exact ⟨by linarith, HessianVarianceAux.frobSq_le M, by linarith⟩

/-- Proof of Theorem 5.3: for `Δt = (8 κ_aff)⁻¹` and `B ≥ 4 κ_aff`,
`κ_aff Δt (4 + 7 v_aff) / B ≤ 1 / (8 κ_aff) + 7 / 128 < 1 / 4`. -/
theorem stochastic_noise_coeff [NeZero d] (hV : UniformCurvature V) (hB : 4 * kappaAff V ≤ B) :
    kappaAff V * (8 * kappaAff V)⁻¹ * (4 + 7 * vAff V) / B ≤ 1 / (8 * kappaAff V) + 7 / 128 ∧
      1 / (8 * kappaAff V) + 7 / 128 < (1 / 4 : ℝ) := by
  have h1 := one_le_kappaAff hV
  have h2 := StochasticAux.vAff_le hV
  have hB0 : (0 : ℝ) < B := by linarith
  constructor
  · rw [show kappaAff V * (8 * kappaAff V)⁻¹ = 1 / 8 by field_simp, div_le_iff₀ hB0]
    have h3 : (1 / (8 * kappaAff V) + 7 / 128) * (4 * kappaAff V) ≤
        (1 / (8 * kappaAff V) + 7 / 128) * B := by gcongr
    have h4 : (1 / (8 * kappaAff V) + 7 / 128) * (4 * kappaAff V) =
      1 / 2 + 7 / 32 * kappaAff V := by field_simp; ring
    linarith
  · have : 1 / (8 * kappaAff V) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- Proof of Theorem 5.3: substituting `v_aff = (κ_aff - 1)² / (4 κ_aff)` in the residuals gives
those of (5.4), for plain sampling and for STL. -/
theorem stochastic_residual_eq [NeZero d] (hV : UniformCurvature V) (hB : 0 < B) :
    7 * kappaAff V * d * (1 + vAff V) / (8 * B) = 7 * d / (32 * B) * (kappaAff V + 1) ^ 2 ∧
      7 * kappaAff V * d * vAff V / (8 * B) = 7 * d / (32 * B) * (kappaAff V - 1) ^ 2 := by
  have h1 := one_le_kappaAff hV
  have : (0 : ℝ) < B := by exact_mod_cast hB
  constructor <;> rw [vAff] <;> field_simp <;> ring

section Process

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → Fin B → Vec d}

omit mΩ in
/-- `ℱₙ ⊆ ℱₘ` for `n ≤ m`. -/
theorem past_mono : Monotone (past ξ) := fun n m h => by
  have : (fun ω (k : Fin n) => ξ k ω) =
      (fun (x : Fin m → Fin B → Vec d) (k : Fin n) => x ⟨k, k.2.trans_le h⟩) ∘
        fun ω (k : Fin m) => ξ k ω := rfl
  rw [past, this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_iff.2 fun k => measurable_pi_apply _).comap_le

/-- `ℱₙ` is contained in the ambient σ-algebra. -/
theorem past_le (hm : ∀ n, Measurable (ξ n)) (n : ℕ) : past ξ n ≤ mΩ :=
  (measurable_pi_iff.2 fun k : Fin n => hm k).comap_le

/-- Proof of Theorem 5.3: the filtration `(ℱₙ)` generated by the Gaussian samples drawn before
iteration `n`; the initialization is deterministic. The iterates are adapted to it by
`sampledIter_adapted`. -/
def pastFiltration (hm : ∀ n, Measurable (ξ n)) : Filtration ℕ mΩ :=
  ⟨past ξ, past_mono, past_le hm⟩

/-- Proof of Theorem 5.3: taking expectations in the one-step contraction and summing the geometric
series, whose sum is at most `7 κ_aff d (1 + v_aff) / (8 B)` for plain sampling and
`7 κ_aff d v_aff / (8 B)` for STL. -/
theorem stochastic_geometric_sum [NeZero d] (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) (hB : 4 * kappaAff V ≤ B) (hm : ∀ n, Measurable (ξ n))
    (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ) (u : Update) (e : Estimator)
    (m₀ : Vec d) (n : ℕ) :
    let a := fun n ω => sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹) (fun k => ξ k ω) n
    let v := match e with | .plain => 1 + vAff V | .stl => vAff V
    let q := 1 - 1 / (16 * kappaAff V ^ 2)
    Integrable (fun ω => gap V opt (a n ω)) μ ∧
      ∫ ω, gap V opt (a n ω) ∂μ ≤ q ^ n * gap V opt (m₀, (hess V m₀)⁻¹) +
        ∑ k ∈ Finset.range n, q ^ k * (7 * d / (128 * kappaAff V * B) * v) ∧
      ∑ k ∈ Finset.range n, q ^ k * (7 * d / (128 * kappaAff V * B) * v) ≤
        7 * kappaAff V * d * v / (8 * B) := by
  intro a v q
  have hκ := one_le_kappaAff hV
  have hB0 : (0 : ℝ) < B := by linarith
  have hi := fun n => (stochastic_convergence hV ho hB hm hξ hind u e m₀ n).1
  have hc : 1 / (16 * kappaAff V ^ 2) ≤ 1 := by
    rw [div_le_one₀ (by positivity)]; nlinarith
  have hq : 0 ≤ q := sub_nonneg.2 hc
  have hv : 0 ≤ v := by
    have := HessianVarianceAux.vAff_nonneg hV
    cases e <;> simp only [v] <;> positivity
  refine ⟨hi n, ?_, ?_⟩
  · induction n with
    | zero => simp [a, sampledIter]
    | succ n ih =>
      have h1 := conditional_contraction hV ho hB hm hξ hind u e m₀ n
      have h2 := integral_mono_ae integrable_condExp
        (((hi n).const_mul q).add (integrable_const _)) h1
      rw [integral_condExp (past_le hm n), integral_add' ((hi n).const_mul q) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at h2
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_left ih hq
      rw [Finset.sum_range_succ', pow_succ' q n]
      simp only [pow_succ' q, mul_assoc q, ← Finset.mul_sum, pow_zero, one_mul]
      change q * _ + 7 * d / (128 * kappaAff V * B) * v ≤ _
      linarith
  · rw [← Finset.sum_mul]
    have h1 : (∑ k ∈ Finset.range n, q ^ k) * (1 - q) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [pow_nonneg hq n]
    have h2 : ∑ k ∈ Finset.range n, q ^ k ≤ 16 * kappaAff V ^ 2 := by
      rwa [show 1 - q = 1 / (16 * kappaAff V ^ 2) by simp only [q]; ring, mul_one_div,
        div_le_one₀ (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    field_simp
    ring

/-- Proof of Theorem 5.3: the prescribed `N` makes the first term of (5.4) at most `ε / 2`, and
`B ≥ 2 κ_aff² d / ε` and `(κ_aff + 1)² ≤ 4 κ_aff²` make the second term at most `7 ε / 16`. -/
theorem stochastic_parameter_bounds [NeZero d] (hV : UniformCurvature V) {ε Δ₀ : ℝ} (hε : 0 < ε)
    (hε' : ε < Δ₀) (hB : B = ⌈4 * kappaAff V * (1 + kappaAff V * d / (2 * ε))⌉₊) {N : ℕ}
    (hN : N = ⌈16 * kappaAff V ^ 2 * Real.log (2 * Δ₀ / ε)⌉₊) (e : Estimator) :
    Real.exp (-N / (16 * kappaAff V ^ 2)) * Δ₀ ≤ ε / 2 ∧ 2 * kappaAff V ^ 2 * d / ε ≤ B ∧
      (kappaAff V + 1) ^ 2 ≤ 4 * kappaAff V ^ 2 ∧
      7 * d / (32 * B) * residual e (kappaAff V) ≤ 7 * ε / 16 := by
  have hκ := one_le_kappaAff hV
  have hΔ : 0 < Δ₀ := hε.trans hε'
  have h1 : 4 * kappaAff V * (1 + kappaAff V * d / (2 * ε)) ≤ B := by rw [hB]; exact Nat.le_ceil _
  have h2 : 4 * kappaAff V * (1 + kappaAff V * d / (2 * ε)) =
    4 * kappaAff V + 2 * kappaAff V ^ 2 * d / ε := by field_simp; ring
  have h3 : 2 * kappaAff V ^ 2 * d / ε ≤ B := by linarith
  have h0 : 0 ≤ 2 * kappaAff V ^ 2 * d / ε := by positivity
  have hB0 : (0 : ℝ) < B := by linarith
  have h4 : (kappaAff V + 1) ^ 2 ≤ 4 * kappaAff V ^ 2 := by nlinarith
  have h5 : residual e (kappaAff V) ≤ 4 * kappaAff V ^ 2 := by
    cases e <;> simp only [residual] <;> nlinarith
  refine ⟨?_, h3, h4, ?_⟩
  · have hNl : 16 * kappaAff V ^ 2 * Real.log (2 * Δ₀ / ε) ≤ N := by rw [hN]; exact Nat.le_ceil _
    have : Real.exp (-N / (16 * kappaAff V ^ 2)) ≤ Real.exp (-Real.log (2 * Δ₀ / ε)) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc _ ≤ Real.exp (-Real.log (2 * Δ₀ / ε)) * Δ₀ := by gcongr
      _ = ε / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  · rw [div_le_iff₀ hε] at h3
    calc _ ≤ 7 * d / (32 * B) * (4 * kappaAff V ^ 2) := by gcongr
      _ = 7 / 16 * (2 * kappaAff V ^ 2 * d / B) := by field_simp; ring
      _ ≤ 7 / 16 * ε := by gcongr; rw [div_le_iff₀ hB0]; linarith
      _ = _ := by ring

end Process

namespace StochasticProofStepsAux

/-- The derivative of `z ↦ C^{1/2} (∇V(X) - δ C^{-1/2} z)`, `X = m + C^{1/2} z`. -/
theorem weighted_term_hasFDerivAt (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (e : Estimator) (z : Vec d) :
    HasFDerivAt (fun z => act (CFC.sqrt a.2) (scoreTerm e V a z))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2 * hess V (samplePt a z) * CFC.sqrt a.2 -
        SamplingAux.coef e • 1) : Vec d →L[ℝ] Vec d) z := by
  have hU := SamplingAux.whiten_contDiff hV a
  obtain ⟨α, β, h⟩ := SamplingAux.normalized hV
  have hR := posDef_isSymm (sqrt_posDef ha)
  have hs : (hess (SamplingAux.whiten V a) z).IsSymm := by
    rw [SamplingAux.hess_whiten hV ha, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hR.eq, (h.hess_isSymm _).eq, mul_assoc]
  rw [← SamplingAux.hess_whiten hV ha]
  refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
  simp only [SamplingAux.act_scoreTerm hV ha]
  have h1 := ((SamplingAux.term_contDiff hU (SamplingAux.coef e) i).differentiable one_ne_zero
    z).hasFDerivAt
  refine h1.hasFDerivWithinAt.congr_fderiv ?_
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun j => ?_
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, SamplingAux.fderiv_term hU, hs.apply]
  simp [Matrix.one_apply, eq_comm]

end StochasticProofStepsAux

/-- Proof of Proposition 5.1: the weighted one-sample scores are `-C^{1/2} ∇V(X)` for plain sampling
and `-C^{1/2} ∇V(X) + Z` for STL, with `X = m + C^{1/2} Z`, and their Jacobians with respect to `Z`
are `-C^{1/2} ∇²V(X) C^{1/2}` and `I - C^{1/2} ∇²V(X) C^{1/2}`. -/
theorem weighted_score_jacobian (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (z : Vec d) :
    (-act (CFC.sqrt a.2) (scoreTerm .plain V a z) =
        -act (CFC.sqrt a.2) (gradient V (samplePt a z)) ∧
      HasFDerivAt (fun z => -act (CFC.sqrt a.2) (gradient V (samplePt a z)))
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (-(CFC.sqrt a.2 * hess V (samplePt a z) * CFC.sqrt a.2)) : Vec d →L[ℝ] Vec d) z) ∧
    -act (CFC.sqrt a.2) (scoreTerm .stl V a z) =
        -act (CFC.sqrt a.2) (gradient V (samplePt a z)) + z ∧
      HasFDerivAt (fun z => -act (CFC.sqrt a.2) (gradient V (samplePt a z)) + z)
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (1 - CFC.sqrt a.2 * hess V (samplePt a z) * CFC.sqrt a.2) : Vec d →L[ℝ] Vec d) z := by
  have e (z : Vec d) : -act (CFC.sqrt a.2) (scoreTerm .stl V a z) =
      -act (CFC.sqrt a.2) (gradient V (samplePt a z)) + z := by
    rw [scoreTerm, SamplingAux.act_sub, ← SamplingAux.act_mul,
      Matrix.mul_nonsing_inv _ (SamplingAux.isUnit_det_sqrt ha), SamplingAux.act_one, neg_sub]
    abel
  have h1 := (weighted_term_hasFDerivAt hV ha .plain z).neg
  have h2 := (weighted_term_hasFDerivAt hV ha .stl z).neg
  rw [← map_neg] at h1 h2
  refine ⟨⟨rfl, ?_⟩, e z, ?_⟩
  · rwa [SamplingAux.coef, zero_smul, sub_zero] at h1
  · rw [← funext e]
    rwa [SamplingAux.coef, one_smul, neg_sub] at h2

/-- Proof of Proposition C.1: when the transformed samples are `X̂ⱼ = S⁻¹ (Xⱼ - b)`, both sampled
mean estimates transform by `Sᵀ` and the sampled Hessian transforms by congruence with `S`. The
noise vectors `ξ'` producing `X̂ⱼ` exist by `transformed_samples_rotation`. -/
theorem sampled_estimates_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) {a : Param d} (ha : a.2.PosDef) (e : Estimator) (ξ ξ' : Fin B → Vec d)
    (hξ : ∀ j, samplePt (pullA S b a) (ξ' j) = act S⁻¹ (samplePt a (ξ j) - b)) :
    scoreHat e (pullV V S b) (pullA S b a) ξ' = act Sᵀ (scoreHat e V a ξ) ∧
      hessHat (pullV V S b) (pullA S b a) ξ' = Sᵀ * hessHat V a ξ * S := by
  have hx (j) : b + act S (samplePt (pullA S b a) (ξ' j)) = samplePt a (ξ j) := by
    rw [hξ, ← AffineAux.act_mul, Matrix.mul_nonsing_inv _ hS, AffineAux.act_one]; abel
  have hw {a : Param d} (ha : a.2.PosDef) (z : Vec d) :
      act (CFC.sqrt a.2)⁻¹ z = act a.2⁻¹ (samplePt a z - a.1) :=
    neg_injective ((gradient_log_gaussDensity_samplePt ha z).symm.trans
      (gradient_log_gaussDensity ha _))
  have ht (j) : scoreTerm e (pullV V S b) (pullA S b a) (ξ' j) =
      act Sᵀ (scoreTerm e V a (ξ j)) := by
    cases e with
    | plain => simp only [scoreTerm, gradient_pullV hV.contDiff, hx]
    | stl =>
      simp only [scoreTerm, gradient_pullV hV.contDiff, hx]
      rw [hw ((pullA_posDef hS).2 ha), hw ha, hξ, transformed_score hS]
      exact (AffineAux.act_sub ..).symm
  constructor
  · simp only [scoreHat, ht, SamplingAux.act_neg, SamplingAux.act_smul, SamplingAux.act_sum]
  · simp only [hessHat, hess_pullV hV.contDiff, hx, Matrix.mul_smul, Matrix.smul_mul,
      Finset.mul_sum, Finset.sum_mul]

/-! ## Theorem 4.1, Riemannian update -/

/-- Proof of Theorem 4.1, Riemannian update with `Δt = (2 κ_aff)⁻¹`:
`Δ(aₙ₊₁) ≤ Δ(aₙ) - (Δt / 2) ‖grad ℰ(aₙ)‖² ≤ (1 - 1 / (4 κ_aff²)) Δ(aₙ)`. -/
theorem riem_hessian_init_descent [NeZero d] (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) (m x : Vec d) (n : ℕ) :
    let τ := (2 * kappaAff V)⁻¹
    let a := fun n => (riemUpdate V τ)^[n] (m, (hess V x)⁻¹)
    gap V opt (a (n + 1)) ≤ gap V opt (a n) - τ / 2 * gradNormSq V (a n) ∧
      gap V opt (a n) - τ / 2 * gradNormSq V (a n) ≤
        (1 - 1 / (4 * kappaAff V ^ 2)) * gap V opt (a n) := by
  intro τ a
  have hκ1 := one_le_kappaAff hV
  have hτ : 0 < τ := by positivity
  have hκ0 : 0 < kappaAff V := by linarith
  constructor
  · obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
    have hi := fun n => riemUpdate_iterate_pull (b := 0) (a := (m, (hess V x)⁻¹)) hS hV
      (ConvergenceComplementsAux.hess_inv_posDef hV x) τ n
    have hP := fun k => (riem_cov_band (a := fun n => pullA S 0 (a n)) h.pos h.le
      (MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV hS h rfl)
      (g := fun n => score (pullV V S 0) (pullA S 0 (a n)))
      (H := fun n => meanHess (pullV V S 0) (pullA S 0 (a n))) (fun n => by
        have h1 := (hi (n + 1)).2
        rw [Function.iterate_succ_apply', (hi n).2] at h1
        exact h1.symm) (fun n => meanHess_bounds h _) hτ (by
          rw [← div_eq_mul_inv, hκ]; exact inv_anti₀ hκ0 (by linarith)) k).2
    have key := riemUpdate_descent (Λ := α⁻¹) h ((pullA_posDef (b := 0) hS).2 (hi n).1) (hP n)
      (by rw [← div_eq_mul_inv, hκ]; exact hκ1) hτ (by rw [← div_eq_mul_inv, hκ])
    have h1 := (hi (n + 1)).2
    rw [Function.iterate_succ_apply', (hi n).2] at h1
    have e : riemUpdate (pullV V S 0) τ (pullA S 0 (a n)) = pullA S 0 (a (n + 1)) := h1
    change objective _ (riemUpdate _ τ (pullA S 0 (a n))) ≤
      objective _ (pullA S 0 (a n)) - τ / 2 * gradNormSq _ (pullA S 0 (a n)) at key
    rw [e, objective_pull hS hV.contDiff (hi _).1, objective_pull hS hV.contDiff (hi _).1,
      gradNormSq_pull hS hV (hi n).1] at key
    simp only [gap]
    linarith
  · have h1 := (riem_hessian_init_step hV ho m x le_rfl n).1
    have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hτ).le
    have h3 : τ / 2 * (1 / kappaAff V * gap V opt (a n)) =
      1 / (4 * kappaAff V ^ 2) * gap V opt (a n) := by simp only [τ]; field_simp; ring
    change τ / 2 * (1 / kappaAff V * gap V opt (a n)) ≤ τ / 2 * gradNormSq V (a n) at h2
    linarith

/-! ## Theorem 5.3 -/

/-- Proof of Theorem 5.3: `B 𝖵(a) + Ψ(a) / 4 ≤ (4 + 7 v_aff) ‖grad ℰ(a)‖² + (7 d / 2) (1 + v_aff)`
for plain sampling, with `v_aff` in place of `1 + v_aff` for STL. The integrands of `𝖵(a)` and
`Ψ(a)` are integrable. -/
theorem variance_noise_bound [NeZero d] (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d => metricSq a
        (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).1
        (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).2)
        (batch d B) ∧
      Integrable (fun θ => frobSq (CFC.sqrt a.2 * (hess V θ - meanHess V a) * CFC.sqrt a.2))
        (law a) ∧
      B * samplingVar e V B a + 1 / 4 * hessVar V a ≤ (4 + 7 * vAff V) * gradNormSq V a +
        7 * d / 2 * (match e with | .plain => 1 + vAff V | .stl => vAff V) := by
  refine ⟨samplingVar_integrable hV ha e, hessVar_integrable hV ha _, ?_⟩
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h := StochasticAux.variance_bound hV ha hB e
  rw [le_div_iff₀ hB', add_mul, show hessVar V a / (4 * B) * B = 1 / 4 * hessVar V a by
    field_simp] at h
  cases e <;> simp only [StochasticAux.varFactor] at h ⊢ <;> linarith

/-- Proof of Theorem 5.3: `v_aff ≤ κ_aff / 4`. -/
theorem vAff_le_kappaAff_div_four [NeZero d] (hV : UniformCurvature V) :
    vAff V ≤ kappaAff V / 4 :=
  StochasticAux.vAff_le hV

end FisherRaoGVI
