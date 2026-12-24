module

public import FisherRaoGVI.Main
public import FisherRaoGVI.Sampling
public import FisherRaoGVI.LocalConvergence
public import FisherRaoGVI.LocalDeficit

/-! # Complements: the remaining forms of Lemmas 3.1, B.1 and B.2, Corollary 6.6, and the
introduction's Theorems 1.1, 1.2 and 1.4 -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β Λ τ : ℝ}

/-! ## Lemma 3.1 for the covariance -/

/-- Lemma 3.1. -/
theorem flow_cov_bounds (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ}
    (ht : 0 ≤ t) :
    (Real.exp (-t) • (a 0).2⁻¹ + (β * (1 - Real.exp (-t))) • (1 : Mat d))⁻¹ ≤ (a t).2 ∧
      (a t).2 ≤ (Real.exp (-t) • (a 0).2⁻¹ + (α * (1 - Real.exp (-t))) • (1 : Mat d))⁻¹ := by
  have hA := hf.posDef t ht
  have hinv := Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit)
  have h1 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hP := ((hf.posDef 0 le_rfl).inv.smul (Real.exp_pos (-t))).add_posSemidef
    ((Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (mul_nonneg h.pos.le h1))
  obtain ⟨l, u⟩ := flow_precision_bounds h hf ht
  constructor
  · have := inv_anti hA.inv u
    rwa [hinv] at this
  · have := inv_anti hP l
    rwa [hinv] at this

/-- Lemma 3.1, "in particular": the band `β⁻¹ I ≼ C ≼ α⁻¹ I` is invariant. -/
theorem flow_cov_band (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a)
    (h0 : β⁻¹ • (1 : Mat d) ≤ (a 0).2 ∧ (a 0).2 ≤ α⁻¹ • (1 : Mat d)) {t : ℝ} (ht : 0 ≤ t) :
    β⁻¹ • (1 : Mat d) ≤ (a t).2 ∧ (a t).2 ≤ α⁻¹ • (1 : Mat d) := by
  have hβ := h.pos.trans_le h.le
  have hA := hf.posDef t ht
  have hinv := Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit)
  have hi := MainAux.inv_bounds (inv_pos.2 hβ) (inv_anti₀ h.pos h.le) h0
  rw [inv_inv, inv_inv] at hi
  have e : ∀ c : ℝ, Real.exp (-t) • c • (1 : Mat d) + (c * (1 - Real.exp (-t))) • (1 : Mat d) =
      c • (1 : Mat d) := fun c => by
    rw [smul_smul, ← add_smul]; congr 1; ring
  obtain ⟨l, u⟩ := flow_precision_bounds h hf ht
  have := MainAux.inv_bounds (M := (a t).2⁻¹) h.pos h.le
    ⟨by
      rw [← e α]
      exact (add_le_add_left (MainAux.smul_mono_right hi.1 (Real.exp_pos _).le) _).trans l,
    by
      rw [← e β]
      exact u.trans (add_le_add_left (MainAux.smul_mono_right hi.2 (Real.exp_pos _).le) _)⟩
  rwa [hinv] at this

/-! ## Lemma B.1 along the whole iteration, with arbitrary supplied estimates -/

namespace ComplementsAux

theorem nonneg_of_ge {H : Mat d} (hα : 0 < α) (hH : α • (1 : Mat d) ≤ H) : 0 ≤ H :=
  (Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.one.smul hα.le)).trans hH

theorem isSymm_of_ge {H : Mat d} (hα : 0 < α) (hH : α • (1 : Mat d) ≤ H) : H.IsSymm := by
  have := (Matrix.nonneg_iff_posSemidef.1 (nonneg_of_ge hα hH)).isHermitian.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

end ComplementsAux

open ComplementsAux

variable {a : ℕ → Param d} {g : ℕ → Vec d} {H : ℕ → Mat d}

/-- Lemma B.1, upper bound, Riemannian update. -/
theorem riem_cov_le (hα : 0 < α) (hαβ : α ≤ β) (h0 : (a 0).2.PosDef)
    (hs : ∀ n, a (n + 1) = riemStep τ (g n) (H n) (a n))
    (hH : ∀ n, α • (1 : Mat d) ≤ H n ∧ H n ≤ β • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ)
    (h0Λ : (a 0).2 ≤ Λ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹) (n : ℕ) :
    (a n).2.PosDef ∧ (a n).2 ≤ Λ • (1 : Mat d) := by
  induction n with
  | zero => exact ⟨h0, h0Λ⟩
  | succ n ih =>
    rw [hs n]
    exact ⟨riemStep_posDef ih.1 (isSymm_of_ge hα (hH n).1),
      riemStep_le hα ih.1 ih.2 hΛ (hH n) hτ hτ' hαβ⟩

/-- Lemma B.1, upper bound, Bregman update, for every step size. -/
theorem breg_cov_le (hα : 0 < α) (h0 : (a 0).2.PosDef)
    (hs : ∀ n, a (n + 1) = bregStep τ (g n) (H n) (a n))
    (hH : ∀ n, α • (1 : Mat d) ≤ H n) (hΛ : α⁻¹ ≤ Λ)
    (h0Λ : (a 0).2 ≤ Λ • (1 : Mat d)) (hτ : 0 < τ) (n : ℕ) :
    (a n).2.PosDef ∧ (a n).2 ≤ Λ • (1 : Mat d) := by
  induction n with
  | zero => exact ⟨h0, h0Λ⟩
  | succ n ih =>
    rw [hs n]
    exact ⟨(bregStep_inv ih.1 (nonneg_of_ge hα (hH n)) hτ).1,
      bregStep_le hα ih.1 ih.2 hΛ (hH n) hτ⟩

/-- Lemma B.1, (B.1), Riemannian update. -/
theorem riem_cov_band (hα : 0 < α) (hαβ : α ≤ β)
    (h0 : β⁻¹ • (1 : Mat d) ≤ (a 0).2 ∧ (a 0).2 ≤ α⁻¹ • (1 : Mat d))
    (hs : ∀ n, a (n + 1) = riemStep τ (g n) (H n) (a n))
    (hH : ∀ n, α • (1 : Mat d) ≤ H n ∧ H n ≤ β • (1 : Mat d))
    (hτ : 0 < τ) (hτ' : τ ≤ (β * α⁻¹)⁻¹) (n : ℕ) :
    (2 * β)⁻¹ • (1 : Mat d) ≤ (a n).2 ∧ (a n).2 ≤ α⁻¹ • (1 : Mat d) := by
  have hβ := hα.trans_le hαβ
  have hp := MainAux.posDef_of_le (MainAux.one_posDef_smul (inv_pos.2 hβ)) h0.1
  have hu := riem_cov_le hα hαβ hp hs hH le_rfl h0.2 hτ hτ'
  refine ⟨?_, (hu n).2⟩
  induction n with
  | zero =>
    exact (MainAux.smul_mono_left (Matrix.nonneg_iff_posSemidef.2 Matrix.PosSemidef.one)
      (inv_anti₀ hβ (by linarith))).trans h0.1
  | succ n ih =>
    rw [hs n]
    exact riemStep_ge hα (hu n).1 ih (hu n).2 (hH n) hαβ hτ hτ'

/-- Lemma B.1, (B.1), Bregman update, for every step size. -/
theorem breg_cov_band (hα : 0 < α) (hαβ : α ≤ β)
    (h0 : β⁻¹ • (1 : Mat d) ≤ (a 0).2 ∧ (a 0).2 ≤ α⁻¹ • (1 : Mat d))
    (hs : ∀ n, a (n + 1) = bregStep τ (g n) (H n) (a n))
    (hH : ∀ n, α • (1 : Mat d) ≤ H n ∧ H n ≤ β • (1 : Mat d)) (hτ : 0 < τ) (n : ℕ) :
    β⁻¹ • (1 : Mat d) ≤ (a n).2 ∧ (a n).2 ≤ α⁻¹ • (1 : Mat d) := by
  have hβ := hα.trans_le hαβ
  have hp := MainAux.posDef_of_le (MainAux.one_posDef_smul (inv_pos.2 hβ)) h0.1
  have hu := breg_cov_le hα hp hs (fun n => (hH n).1) le_rfl h0.2 hτ
  refine ⟨?_, (hu n).2⟩
  induction n with
  | zero => exact h0.1
  | succ n ih =>
    rw [hs n]
    exact bregStep_ge hβ (hu n).1 ih (nonneg_of_ge hα (hH n).1) (hH n).2 hτ

/-! ## Lemma B.2 with the metric inner product -/

/-- The Fisher–Rao inner product `⟨ξ, η⟩_a` on `ℝᵈ × Sym(d)`. -/
noncomputable def metricInner (a : Param d) (ξ η : Vec d × Mat d) : ℝ :=
  inner ℝ ξ.1 (act a.2⁻¹ η.1) + (a.2⁻¹ * ξ.2 * (a.2⁻¹ * η.2)).trace / 2

theorem metricInner_self {a : Param d} (ha : a.2.PosDef) (u : Vec d) {U : Mat d} (hU : U.IsSymm) :
    metricInner a (u, U) (u, U) = metricSq a u U := by
  rw [metricInner, metricSq, AffineAux.frobSq_conj ha hU]

/-- Proposition 2.3 for the metric: affine maps are isometries. -/
theorem metricInner_pull {S : Mat d} (hS : IsUnit S.det) (b : Vec d) (a : Param d)
    (ξ η : Vec d × Mat d) :
    metricInner (pullA S b a) (act S⁻¹ ξ.1, S⁻¹ * ξ.2 * S⁻¹ᵀ) (act S⁻¹ η.1, S⁻¹ * η.2 * S⁻¹ᵀ) =
      metricInner a ξ η := by
  have h1 := Matrix.mul_nonsing_inv _ hS
  have hT : S⁻¹ᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hm : inner ℝ (act S⁻¹ ξ.1) (act (Sᵀ * a.2⁻¹ * S) (act S⁻¹ η.1)) =
      inner ℝ ξ.1 (act a.2⁻¹ η.1) := by
    rw [← AffineAux.act_mul, mul_assoc, h1, mul_one, AffineAux.act_mul, AffineAux.inner_act,
      Matrix.transpose_transpose, ← AffineAux.act_mul, h1, AffineAux.act_one]
  have ht : (Sᵀ * a.2⁻¹ * S * (S⁻¹ * ξ.2 * S⁻¹ᵀ) * (Sᵀ * a.2⁻¹ * S * (S⁻¹ * η.2 * S⁻¹ᵀ))).trace =
      (a.2⁻¹ * ξ.2 * (a.2⁻¹ * η.2)).trace := by
    have e : Sᵀ * a.2⁻¹ * S * (S⁻¹ * ξ.2 * S⁻¹ᵀ) * (Sᵀ * a.2⁻¹ * S * (S⁻¹ * η.2 * S⁻¹ᵀ)) =
        Sᵀ * (a.2⁻¹ * (S * S⁻¹) * ξ.2 * (S⁻¹ᵀ * Sᵀ) * a.2⁻¹ * (S * S⁻¹) * η.2 * S⁻¹ᵀ) := by
      noncomm_ring
    rw [e, h1, hT, Matrix.trace_mul_comm, mul_assoc _ S⁻¹ᵀ, hT]
    simp only [mul_one, mul_assoc]
  rw [metricInner, AffineAux.pullA_inv hS, hm, ht, metricInner]

/-- The slope in Lemma B.2 is the inner product with the Fisher–Rao gradient. -/
theorem slope_eq {a : Param d} (ha : a.2.PosDef) (u : Vec d) (W : Mat d) :
    slope V a u W = metricInner a (gradOf a (score V a) (meanHess V a))
      (u, CFC.sqrt a.2 * W * CFC.sqrt a.2) := by
  have hC := (Matrix.isUnit_iff_isUnit_det _).1 ha.isUnit
  have hRd := (sqrt_posDef ha).det_pos.ne'.isUnit
  have hR := sqrt_mul_sqrt ha
  have hsym : a.2ᵀ = a.2 := posDef_isSymm ha
  have h1 : inner ℝ (act a.2 (score V a)) (act a.2⁻¹ u) = inner ℝ (score V a) u := by
    have := AffineAux.inner_act a.2 (act a.2⁻¹ u) (score V a)
    rw [hsym, ← AffineAux.act_mul, Matrix.mul_nonsing_inv _ hC, AffineAux.act_one] at this
    rw [real_inner_comm, this, real_inner_comm]
  set R := CFC.sqrt a.2
  have hRC : R * a.2⁻¹ * R = 1 := by
    rw [← hR, Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ hRd, one_mul,
      Matrix.nonsing_inv_mul _ hRd]
  have h2 : (a.2⁻¹ * (a.2 * meanHess V a * a.2 - a.2) * (a.2⁻¹ * (R * W * R))).trace =
      ((R * meanHess V a * R - 1) * W).trace := by
    have e : a.2⁻¹ * (a.2 * meanHess V a * a.2 - a.2) * (a.2⁻¹ * (R * W * R)) =
        (meanHess V a - a.2⁻¹) * R * W * R := by
      rw [mul_sub, Matrix.nonsing_inv_mul _ hC, mul_assoc a.2, Matrix.nonsing_inv_mul_cancel_left _ _ hC]
      calc _ = (meanHess V a * (a.2 * a.2⁻¹) - a.2⁻¹) * R * W * R := by noncomm_ring
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hC, mul_one]
    rw [e, Matrix.trace_mul_comm]
    congr 1
    calc R * ((meanHess V a - a.2⁻¹) * R * W) = (R * meanHess V a * R - R * a.2⁻¹ * R) * W := by
          noncomm_ring
      _ = _ := by rw [hRC]
  rw [slope, metricInner, gradOf]
  simp only [inner_neg_left]
  rw [h1, h2]

/-- Lemma B.2 as stated in the paper: `W = C^{-1/2} U C^{-1/2}` with `‖W‖ ≤ 1`. -/
theorem retraction_smoothness (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hΛ : a.2 ≤ Λ • (1 : Mat d)) (hL : 1 ≤ β * Λ) (u : Vec d) {U : Mat d} (hU : U.IsSymm)
    (h₁ : (-1 : ℝ) • (1 : Mat d) ≤ (CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹)
    (h₂ : (CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹ ≤ (1 : ℝ) • (1 : Mat d)) :
    objective V (retr a u ((CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹)) ≤
      objective V a + metricInner a (gradOf a (score V a) (meanHess V a)) (u, U)
        + β * Λ * metricSq a u U := by
  have hRd := (sqrt_posDef ha).det_pos.ne'.isUnit
  have hRs := posDef_isSymm (sqrt_posDef ha)
  have hW : ((CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hRs.eq, hU.eq,
      mul_assoc]
  have e : CFC.sqrt a.2 * ((CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹) * CFC.sqrt a.2 = U := by
    rw [mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ hRd, mul_one,
      Matrix.mul_nonsing_inv_cancel_left _ _ hRd]
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have := retraction_upper h ha hΛ hL u hW h₁ h₂
  rw [slope_eq ha, e] at this
  rw [hc _ ha, hc _ (retr_posDef ha u hW), metricSq]
  linarith

/-! ## Theorems 1.1 and 1.2: complexity from the inverse-Hessian initialization -/

variable [NeZero d]

/-- Theorem 1.1: time `(κ_aff / 2) log (Δ₀ / ε)` suffices. -/
theorem flow_time_hessian_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) (x : Vec d) (h0 : (a 0).2 = (hess V x)⁻¹) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < gap V opt (a 0)) {t : ℝ}
    (ht : kappaAff V / 2 * Real.log (gap V opt (a 0) / ε) ≤ t) : gap V opt (a t) ≤ ε := by
  have hκ : 0 < kappaAff V := one_pos.trans_le (one_le_kappaAff hV)
  have hG := hε.trans hε'
  have hlog : 0 < Real.log (gap V opt (a 0) / ε) := Real.log_pos ((one_lt_div hε).2 hε')
  refine (flow_hessian_init hV ho hf x h0 (le_trans (by positivity) ht)).trans ?_
  have : -2 * t / kappaAff V ≤ -Real.log (gap V opt (a 0) / ε) := by
    rw [div_le_iff₀ hκ]; linarith
  calc _ ≤ Real.exp (-Real.log (gap V opt (a 0) / ε)) * gap V opt (a 0) := by gcongr
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- Theorem 1.2: `(9 / 2) κ_aff² log (Δ₀ / ε)` iterations of either update suffice. -/
theorem hessian_init_count (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (u : Update) (m x : Vec d) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt (m, (hess V x)⁻¹)) {n : ℕ}
    (hn : 9 / 2 * kappaAff V ^ 2 * Real.log (gap V opt (m, (hess V x)⁻¹) / ε) ≤ n) :
    gap V opt ((exactUpdate u V (2 * kappaAff V)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤ ε := by
  have hκ := one_le_kappaAff hV
  have hG := hε.trans hε'
  have key : gap V opt ((exactUpdate u V (2 * kappaAff V)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤
      (1 - 2 / (9 * kappaAff V ^ 2)) ^ n * gap V opt (m, (hess V x)⁻¹) := by
    cases u
    · exact riem_hessian_init hV ho m x n
    · exact breg_hessian_init hV ho m x n
  refine key.trans ?_
  set G := gap V opt (m, (hess V x)⁻¹)
  have h1 : 2 / (9 * kappaAff V ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have h2 : Real.log (G / ε) ≤ n * (2 / (9 * kappaAff V ^ 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ Real.exp (-(2 / (9 * kappaAff V ^ 2))) ^ n * G := by
        gcongr
        linarith [Real.add_one_le_exp (-(2 / (9 * kappaAff V ^ 2)))]
    _ = Real.exp (-(n * (2 / (9 * kappaAff V ^ 2)))) * G := by
        rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ Real.exp (-Real.log (G / ε)) * G := by gcongr
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-! ## Theorem 1.4: local rates for a general target -/

omit [NeZero d] in
/-- Theorem 1.4, in the original coordinates. With `κ_⋆ = κ_{C⋆}`, both local rates hold as soon as
`Δ₀ ≤ c₁ κ_⋆^{-5/2}`; the constants depend on neither the dimension nor the target. -/
theorem local_rates :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      ∀ opt : Param d, IsOptimal V opt → ∀ κ L : ℝ, κ = kappaRel V opt.2 →
        L = Real.log (Real.exp 1 * κ) →
      (∀ a : ℝ → Param d, IsFlow V a → gap V opt (a 0) ≤ c₁ * κ ^ (-(5 / 2) : ℝ) →
        ∀ t, 0 ≤ t → gap V opt (a t) ≤
          Real.exp (-(c * t / min √κ (L + √(d * L)))) * gap V opt (a 0)) ∧
      ∃ h : ℝ, 0 < h ∧ ∀ (u : Update) (a : Param d), a.2.PosDef →
        gap V opt a ≤ c₁ * κ ^ (-(5 / 2) : ℝ) → ∀ n : ℕ,
          gap V opt ((exactUpdate u V h)^[n] a) ≤
            Real.exp (-(c * n / min κ (L ^ 2 + d * L))) * gap V opt a := by
  obtain ⟨c₀, hc₀, HC⟩ := local_convergence
  obtain ⟨c₁, hc₁, HT⟩ := threshold_sufficient c₀ hc₀
  obtain ⟨cb, hcb, HB⟩ := local_spectral_bounds
  obtain ⟨cs, hcs, HS⟩ := local_spectral_condition
  refine ⟨min cb⁻¹ (8 * cs)⁻¹, c₁, by positivity, hc₁, ?_⟩
  intro d _ V hV opt ho κ L hκ hL
  have hS : IsUnit (CFC.sqrt opt.2).det := (sqrt_posDef ho.posDef).det_pos.ne'.isUnit
  have hN := normalized_pull hV ho.posDef opt.1
  have hW : UniformCurvature (pullV V (CFC.sqrt opt.2) opt.1) :=
    ⟨hN.contDiff, _, _, hN.pos, hN.le, fun θ => by simpa only [inv_one] using hN.bounds θ⟩
  have hoW : IsOptimal (pullV V (CFC.sqrt opt.2) opt.1) (0, 1) := by
    have := isOptimal_pull (b := opt.1) hS hV.contDiff ho
    rwa [SamplingAux.pullA_self ho.posDef] at this
  have hκW : kappaRel (pullV V (CFC.sqrt opt.2) opt.1) 1 = κ := by
    rw [KappaAux.kappaRel_pull hV.contDiff hS, mul_one, (posDef_isSymm (sqrt_posDef ho.posDef)).eq,
      sqrt_mul_sqrt ho.posDef, hκ]
  have hLW : logKappa (pullV V (CFC.sqrt opt.2) opt.1) = L := by rw [logKappa, hκW, hL]
  have hgap : ∀ a : Param d, a.2.PosDef → gap (pullV V (CFC.sqrt opt.2) opt.1) (0, 1)
      (pullA (CFC.sqrt opt.2) opt.1 a) = gap V opt a := fun a ha => by
    have := gap_pull (b := opt.1) hS hV.contDiff ho.posDef ha
    rwa [SamplingAux.pullA_self ho.posDef] at this
  have hnn : ∀ a : Param d, a.2.PosDef → 0 ≤ gap V opt a := fun a ha => sub_nonneg.2 (ho.le a ha)
  obtain ⟨F, D⟩ := HC d _ hW hoW
  have hT := (HT d _ hW hoW).1
  obtain ⟨b1, -⟩ := HB d _ hW hoW
  have b2 := HS d _ hW hoW
  rw [hκW] at hT
  rw [hκW, hLW] at b1 b2
  obtain ⟨g0, g1, g2⟩ := gammaStar_le_one hW hoW
  set γ := gammaStar (pullV V (CFC.sqrt opt.2) opt.1)
  set Λ := lambdaStar (pullV V (CFC.sqrt opt.2) opt.1)
  have hΛ : 0 < Λ := by linarith
  constructor
  · intro a hf h0 t ht
    have h1 := F _ (isFlow_pull (b := opt.1) hS hV hf)
      (by rw [hgap _ (hf.posDef 0 le_rfl)]; exact h0.trans hT) t ht
    rw [hgap _ (hf.posDef t ht), hgap _ (hf.posDef 0 le_rfl)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hnn _ (hf.posDef 0 le_rfl)))
    set M := min √κ (L + √(d * L))
    have hM : 0 < M := pos_of_mul_pos_right ((inv_pos.2 g0).trans_le b1) hcb.le
    have h2 : min cb⁻¹ (8 * cs)⁻¹ / M ≤ γ := by
      calc _ ≤ cb⁻¹ / M := by gcongr; exact min_le_left _ _
        _ = (cb * M)⁻¹ := by field_simp
        _ ≤ γ := inv_le_of_inv_le₀ g0 b1
    have h3 := mul_le_mul_of_nonneg_right h2 ht
    rw [div_mul_eq_mul_div] at h3
    linarith
  · refine ⟨(2 * Λ)⁻¹, by positivity, fun u a ha h0 n => ?_⟩
    have h1 := D u _ ((pullA_posDef (b := opt.1) hS).2 ha) (by rw [hgap a ha]; exact h0.trans hT) n
    have hi : ((exactUpdate u V (2 * Λ)⁻¹)^[n] a).2.PosDef ∧
        (exactUpdate u (pullV V (CFC.sqrt opt.2) opt.1) (2 * Λ)⁻¹)^[n]
          (pullA (CFC.sqrt opt.2) opt.1 a) =
          pullA (CFC.sqrt opt.2) opt.1 ((exactUpdate u V (2 * Λ)⁻¹)^[n] a) := by
      cases u
      · exact riemUpdate_iterate_pull hS hV ha _ n
      · exact bregUpdate_iterate_pull hS hV ha (by positivity) n
    rw [hi.2, hgap _ hi.1, hgap a ha] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hnn a ha))
    set M := min κ (L ^ 2 + d * L)
    have hχ : 1 ≤ Λ / γ := (one_le_div g0).2 (by linarith)
    have hM : 0 < M := pos_of_mul_pos_right (one_pos.trans_le (hχ.trans b2)) hcs.le
    have h2 : min cb⁻¹ (8 * cs)⁻¹ / M ≤ 1 / (8 * (Λ / γ)) := by
      calc _ ≤ (8 * cs)⁻¹ / M := by gcongr; exact min_le_right _ _
        _ = 1 / (8 * (cs * M)) := by field_simp
        _ ≤ _ := by gcongr
    have h3 : 1 / (8 * (Λ / γ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc _ ≤ Real.exp (-(1 / (8 * (Λ / γ)))) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / (8 * (Λ / γ))))]) n
      _ = Real.exp (-(1 / (8 * (Λ / γ)) * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by
          have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
          rw [div_mul_eq_mul_div] at h4
          linarith)

/-! ## Corollary 6.6: the count for the best stable step -/

omit [NeZero d] in
/-- Every step whose spectral radius is at most `(1 + bestRate) / 2` attains the iteration count of
Corollary 6.6. This includes a step attaining the infimum `bestRate`, and such steps exist. -/
theorem iteration_count_best :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → ∀ u : Update,
        (∃ h : ℝ, 0 < h ∧ specRad (linUpdate u V h) ≤ (1 + bestRate u V) / 2) ∧
        ∀ h : ℝ, 0 < h → specRad (linUpdate u V h) ≤ (1 + bestRate u V) / 2 →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ n : ℕ,
            c * (lambdaStar V / gammaStar V * Real.log (1 / ε)) ≤ n →
              ∀ ξ, updateNorm u h ((linUpdate u V h ^ n) ξ) ≤ ε * updateNorm u h ξ := by
  refine ⟨16, by norm_num, fun d _ V hV ho u => ?_⟩
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  have hl : 0 < lambdaStar V := by linarith
  have hr := LocalDeficitAux.ratio_pos hV ho
  have hr1 : gammaStar V / lambdaStar V ≤ 1 := (div_le_one hl).2 (by linarith)
  have hgood := LocalDeficitAux.specRad_good hV ho u
  have hmem : specRad (linUpdate u V (lambdaStar V)⁻¹) ∈
      {r | ∃ h, 0 < h ∧ specRad (linUpdate u V h) < 1 ∧ r = specRad (linUpdate u V h)} :=
    ⟨_, inv_pos.2 hl, by linarith, rfl⟩
  have hbdd : BddBelow
      {r | ∃ h, 0 < h ∧ specRad (linUpdate u V h) < 1 ∧ r = specRad (linUpdate u V h)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨h, -, -, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro r ⟨c, -, rfl⟩
    exact abs_nonneg c
  have hbest : bestRate u V ≤ 1 - gammaStar V / lambdaStar V / 2 :=
    (csInf_le hbdd hmem).trans hgood
  constructor
  · have hlt : bestRate u V < (1 + bestRate u V) / 2 := by linarith
    obtain ⟨r, ⟨h, h0, -, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ⟨_, hmem⟩ hlt
    exact ⟨h, h0, h2.le⟩
  · intro h h0 hs ε hε hε1 n hn ξ
    obtain ⟨S, h1, h2, -⟩ := LocalDeficitAux.exists_isometry hV ho u h0
    have hJ : ∀ x y, inner ℝ (S (linUpdate u V h x)) (S y) = inner ℝ (S x) (S (linUpdate u V h y)) :=
      fun x y => by
        simp only [linUpdate, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub,
          map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1,
          conj_trivial]
    set r := 1 - gammaStar V / lambdaStar V / 4 with hrdef
    have hr0 : 0 ≤ r := by linarith
    have heig : ∀ c, Module.End.HasEigenvalue (linUpdate u V h) c → |c| ≤ r := fun c hc =>
      (LocalDeficitAux.abs_le_specRad hc).trans (by linarith)
    have hpow : ∀ n : ℕ, ‖S ((linUpdate u V h ^ n) ξ)‖ ≤ r ^ n * ‖S ξ‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
        exact (LocalDeficitAux.norm_le_of_eigenvalues S hJ hr0 heig _).trans
          (mul_le_mul_of_nonneg_left ih hr0)
    rw [h2, h2]
    refine (hpow n).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 (by linarith))
    have h3 : Real.log (1 / ε) ≤ n * (gammaStar V / lambdaStar V / 4) := by
      have := mul_le_mul_of_nonneg_right hn hr.le
      have e : 16 * (lambdaStar V / gammaStar V * Real.log (1 / ε)) *
          (gammaStar V / lambdaStar V) = 16 * Real.log (1 / ε) := by field_simp
      rw [e] at this
      linarith
    calc r ^ n ≤ Real.exp (-(gammaStar V / lambdaStar V / 4)) ^ n :=
          pow_le_pow_left₀ hr0
            (by linarith [Real.add_one_le_exp (-(gammaStar V / lambdaStar V / 4))]) n
      _ = Real.exp (-(n * (gammaStar V / lambdaStar V / 4))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

end FisherRaoGVI
