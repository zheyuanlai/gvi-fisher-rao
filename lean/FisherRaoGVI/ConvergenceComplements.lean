module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Complements
public import FisherRaoGVI.Covariance
public import FisherRaoGVI.Descent
public import FisherRaoGVI.Existence
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Flow
public import FisherRaoGVI.KL
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.LogDet
public import FisherRaoGVI.Main
public import FisherRaoGVI.Normal
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Remarks
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Stein
public import FisherRaoGVI.Stochastic
public import FisherRaoGVI.Taylor
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! # Sections 3 and 4: the precision equation, Lemma 3.3 in root coordinates, `T_glob`, `N_glob`
and the remaining claims around Theorems 3.4, 4.1 and 4.2 -/

@[expose] public section

open Set MeasureTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

/-! ## Lemma 3.3 -/

/-- Lemma 3.3, "in particular": `‖grad ℰ(a)‖²_a ≥ 2 α ℓ Δ(a)` when `ℓ I ≼ C ≼ α⁻¹ I`. -/
theorem gradient_domination_band (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    {l : ℝ} (hl : 0 < l) (h₁ : l • (1 : Mat d) ≤ a.2) (h₂ : a.2 ≤ α⁻¹ • (1 : Mat d)) :
    2 * α * l * gap V opt a ≤ gradNormSq V a := by
  have := gradient_domination h ho hl le_rfl h₁ h₂
  rw [inv_inv] at this
  linarith

/-! ## Lemma 3.3 in mean and square-root covariance coordinates -/

/-- `f(m, R) = E[V(m + R Z)] - log det R` with `Z ∼ N(0, I)`. -/
noncomputable def rootObjective (V : Vec d → ℝ) (m : Vec d) (R : Mat d) : ℝ :=
  ∫ z, V (m + act R z) ∂stdG d - Real.log R.det

/-- `∇_R f(m, R) = ½ (H R + R H) - R⁻¹` at `R = C^{1/2}`. -/
noncomputable def rootGrad (V : Vec d → ℝ) (a : Param d) : Mat d :=
  (1 / 2 : ℝ) • (meanHess V a * CFC.sqrt a.2 + CFC.sqrt a.2 * meanHess V a) - (CFC.sqrt a.2)⁻¹

/-- Up to an additive constant, `f(m, C^{1/2}) = ℰ(m, C)`. -/
theorem objective_eq_rootObjective (h : Normalized V α β) :
    ∃ c : ℝ, ∀ a : Param d, a.2.PosDef →
      objective V a = rootObjective V a.1 (CFC.sqrt a.2) + c := by
  obtain ⟨c, hc⟩ := objective_eq_energy h
  refine ⟨c, fun a ha => ?_⟩
  have h1 := ExpansionAux.integral_law h.contDiff.continuous a.1 (CFC.sqrt a.2)
  rw [OptimumAux.sqrt_mul_transpose ha] at h1
  rw [hc a ha, energy, rootObjective, ← h1, OptimumAux.log_det_sqrt ha]
  ring

namespace ConvergenceComplementsAux

theorem line_shift (m u z : Vec d) (R D : Mat d) (s : ℝ) :
    m + s • u + act (R + s • D) z = m + act R z + s • (u + act D z) := by
  rw [ExpansionAux.act_add, smul_add]
  simp only [act, map_smul, smul_apply]
  abel

theorem pot_deriv (h : Normalized V α β) (m u : Vec d) (R D : Mat d) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ z, V (m + s • u + act (R + s • D) z) ∂stdG d)
      (∫ z, inner ℝ (gradient V (m + act R z + s₀ • (u + act D z))) (u + act D z) ∂stdG d) s₀ := by
  simp only [line_shift]
  have hx := ExpansionAux.memLp_gradient h m R
  have hw := ExpansionAux.memLp_affine u D
  have hβ := h.pos.le.trans h.le
  have hc := ExpansionAux.act_continuous D
  have hc' := ExpansionAux.act_continuous R
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ one_pos)
    (F := fun s z => V (m + act R z + s • (u + act D z)))
    (F' := fun s z => inner ℝ (gradient V (m + act R z + s • (u + act D z))) (u + act D z))
    (bound := fun z => ‖gradient V (m + act R z)‖ * ‖u + act D z‖
      + β * (|s₀| + 1) * ‖u + act D z‖ ^ 2)
    (.of_forall fun s => (h.contDiff.continuous.comp (by fun_prop)).aestronglyMeasurable) ?_
    (((h.gradient_lipschitz.continuous.comp (by fun_prop)).inner
      (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun z s hs => ?_) ?_ (.of_forall fun z s _ => ?_)).2
  · simpa only [line_shift] using ExpansionAux.integrable_V h (m + s₀ • u) (R + s₀ • D)
  · have h1 := h.gradient_lipschitz.dist_le_mul (m + act R z + s • (u + act D z)) (m + act R z)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.coe_toNNReal _ hβ,
      Real.norm_eq_abs] at h1
    have h2 := norm_le_norm_add_norm_sub' (gradient V (m + act R z + s • (u + act D z)))
      (gradient V (m + act R z))
    have h3 : |s| ≤ |s₀| + 1 := by
      have := abs_sub_abs_le_abs_sub s s₀
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ (‖gradient V (m + act R z)‖ + β * ((|s₀| + 1) * ‖u + act D z‖)) * ‖u + act D z‖ := by
          gcongr
          exact h2.trans (by gcongr; exact h1.trans (by gcongr))
      _ = _ := by ring
  · exact (hx.norm.integrable_mul hw.norm).add
      ((ExpansionAux.integrable_affine_sq u D).const_mul _)
  · simpa only [TaylorAux.gradient_inner] using
      TaylorAux.line_hasDerivAt h (m + act R z) (u + act D z) s

theorem hess_inner (V : Vec d → ℝ) (θ v : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ v v = inner ℝ v (act (hess V θ) v) := by
  rw [TaylorAux.hess_bilin]
  simp only [PiLp.inner_apply, ExpansionAux.act_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pot_deriv_two (h : Normalized V α β) (m u : Vec d) (R D : Mat d) :
    Integrable (fun z => inner ℝ (u + act D z) (act (hess V (m + act R z)) (u + act D z)))
      (stdG d) ∧
    HasDerivAt (fun s : ℝ =>
        ∫ z, inner ℝ (gradient V (m + act R z + s • (u + act D z))) (u + act D z) ∂stdG d)
      (∫ z, inner ℝ (u + act D z) (act (hess V (m + act R z)) (u + act D z)) ∂stdG d) 0 := by
  have hc := ExpansionAux.act_continuous D
  have hc' := ExpansionAux.act_continuous R
  have hβ := h.pos.le.trans h.le
  have hcd := (TaylorAux.contDiff_fderiv h).continuous_fderiv one_ne_zero
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdG d) (x₀ := (0 : ℝ))
    Filter.univ_mem
    (F := fun s z => inner ℝ (gradient V (m + act R z + s • (u + act D z))) (u + act D z))
    (F' := fun s z => fderiv ℝ (fderiv ℝ V) (m + act R z + s • (u + act D z)) (u + act D z)
      (u + act D z))
    (bound := fun z => β * ‖u + act D z‖ ^ 2)
    (.of_forall fun s => ((h.gradient_lipschitz.continuous.comp (by fun_prop)).inner
      (by fun_prop)).aestronglyMeasurable)
    (by simpa using ExpansionAux.integrable_pairing h m u R D)
    ((((hcd.comp (by fun_prop)).clm_apply (by fun_prop)).clm_apply
      (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun z s _ => by
      have h1 := TaylorAux.quad_lower h (m + act R z + s • (u + act D z)) (u + act D z)
      have h2 := TaylorAux.quad_upper h (m + act R z + s • (u + act D z)) (u + act D z)
      rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg h.pos.le (sq_nonneg _)).trans h1)]
      exact h2)
    ((ExpansionAux.integrable_affine_sq u D).const_mul β)
    (.of_forall fun z s _ => by
      simpa only [TaylorAux.gradient_inner] using
        TaylorAux.line_hasDerivAt_two h (m + act R z) (u + act D z) s)
  simpa only [zero_smul, add_zero, hess_inner] using this

theorem trace_swap {R H X : Mat d} (hR : Rᵀ = R) (hH : Hᵀ = H) (hX : Xᵀ = X) :
    (R * H * X).trace = (H * R * X).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hX, hR, hH,
    Matrix.trace_mul_comm]

theorem line_hasDerivWithinAt (R D : Mat d) (S : Set ℝ) (s : ℝ) :
    HasDerivWithinAt (fun s : ℝ => R + s • D) D S s :=
  FlowAux.mat_iff.2 fun i j => by
    simpa using (((hasDerivAt_id s).mul_const (D i j)).const_add (R i j)).hasDerivWithinAt

/-- A symmetric perturbation of a positive definite matrix stays positive definite. -/
theorem exists_posDef_line {R D : Mat d} (hR : R.PosDef) (hD : D.IsSymm) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ioo (-r) r, (R + s • D).PosDef := by
  obtain ⟨c, hc, h1⟩ := MainAux.scalar_le hR
  obtain ⟨K, hK, h2⟩ := OptimumAux.exists_bound hD
  obtain ⟨L, hL, h3⟩ := OptimumAux.exists_bound hD.neg
  have hM : 0 < max K L := lt_max_of_lt_left hK
  refine ⟨c / (2 * max K L), by positivity, fun s hs => ?_⟩
  have h4 : |s| * max K L ≤ c / 2 := by
    have := mul_le_mul_of_nonneg_right (abs_lt.2 hs).le hM.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have h5 : -(|s| * max K L) • (1 : Mat d) ≤ s • D := by
    have e : ∀ {X : Mat d}, X ≤ max K L • (1 : Mat d) → |s| • X ≤ (|s| * max K L) • (1 : Mat d) :=
      fun hX => by rw [mul_smul]; exact NormalAux.smul_mono (abs_nonneg s) hX
    rw [neg_smul]
    rcases le_total 0 s with h0 | h0
    · have := e (h3 _ (le_max_right K L))
      rw [abs_of_nonneg h0, smul_neg] at this
      rw [abs_of_nonneg h0]
      exact neg_le.1 this
    · have := e (h2 _ (le_max_left K L))
      rw [abs_of_nonpos h0, neg_smul] at this
      rw [abs_of_nonpos h0]
      exact neg_le.1 this
  refine NormalAux.posDef_of_ge (half_pos hc) ?_
  calc (c / 2) • (1 : Mat d) ≤ c • (1 : Mat d) + -(|s| * max K L) • (1 : Mat d) := by
        rw [← add_smul]; exact NormalAux.smul_one_mono (by linarith)
    _ ≤ _ := add_le_add h1 h5

end ConvergenceComplementsAux

open ConvergenceComplementsAux

/-- Proof of Lemma 3.3: `∇_m f = -g(a)` and `∇_R f = ½ (H R + R H) - R⁻¹` at `R = C^{1/2}`,
as the derivative of `f` in every direction `(u, D) ∈ ℝᵈ × Sym(d)`. -/
theorem rootObjective_deriv (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) (u : Vec d)
    {D : Mat d} (hD : D.IsSymm) :
    HasDerivAt (fun s : ℝ => rootObjective V (a.1 + s • u) (CFC.sqrt a.2 + s • D))
      (inner ℝ (-score V a) u + (rootGrad V a * D).trace) 0 := by
  have hR := sqrt_posDef ha
  obtain ⟨r, hr, hp⟩ := exists_posDef_line hR hD
  have h1 := (FlowAux.logDet_deriv (line_hasDerivWithinAt _ D _ 0) hp
    ⟨neg_lt_zero.2 hr, hr⟩).hasDerivAt (Ioo_mem_nhds (neg_lt_zero.2 hr) hr)
  have h2 := (pot_deriv h a.1 u (CFC.sqrt a.2) D 0).fun_add h1
  simp only [zero_smul, add_zero, ← sub_eq_add_neg] at h2
  refine h2.congr_deriv ?_
  have h3 := integral_gradient_pairing h a.1 u (CFC.sqrt a.2) D
  rw [OptimumAux.sqrt_mul_transpose ha] at h3
  rw [h3, hD.eq, mul_assoc, Matrix.trace_mul_comm D, rootGrad, sub_mul, smul_mul_assoc, add_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    trace_swap (OptimumAux.sqrt_transpose ha) (meanHess_isSymm h a).eq hD.eq, inner_neg_left,
    smul_eq_mul]
  ring

/-- Proof of Lemma 3.3: the second derivative of `f` along `(m + s u, R + s D)` at `s = 0` is
`E[(u + D Z)ᵀ ∇²V(m + R Z) (u + D Z)] + tr(R⁻¹ D R⁻¹ D)`. -/
theorem rootObjective_deriv_two (h : Normalized V α β) (m u : Vec d) {R D : Mat d} (hR : R.PosDef)
    (hD : D.IsSymm) :
    ∃ φ : ℝ → ℝ, (∀ᶠ s in nhds 0,
        HasDerivAt (fun s : ℝ => rootObjective V (m + s • u) (R + s • D)) (φ s) s) ∧
      HasDerivAt φ (∫ z, inner ℝ (u + act D z) (act (hess V (m + act R z)) (u + act D z)) ∂stdG d
        + (R⁻¹ * D * R⁻¹ * D).trace) 0 := by
  obtain ⟨r, hr, hp⟩ := exists_posDef_line hR hD
  have hl := line_hasDerivWithinAt R D
  refine ⟨fun s => ∫ z, inner ℝ (gradient V (m + act R z + s • (u + act D z))) (u + act D z) ∂stdG d
    + -((R + s • D)⁻¹ * D).trace, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr) hr] with s hs
    have h1 := (FlowAux.logDet_deriv (hl _ s) hp hs).hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
    simpa only [rootObjective, sub_eq_add_neg] using (pot_deriv h m u R D s).fun_add h1
  · refine (pot_deriv_two h m u R D).2.fun_add ?_
    have h2 := FlowAux.mat_trace (FlowAux.mat_mul_const D (FlowAux.mat_inv (hl univ 0)
      (by simpa using hR.isUnit)))
    rw [hasDerivWithinAt_univ] at h2
    simpa using h2.fun_neg

/-- (3.3): `D²f(m, R)[(u, D), (u, D)] ≥ α ‖u‖² + (α + Λ⁻¹) ‖D‖_F²` when `R ≼ √Λ I`. -/
theorem root_strong_convexity (h : Normalized V α β) (m u : Vec d) {R D : Mat d} (hR : R.PosDef)
    (hD : D.IsSymm) {Λ : ℝ} (hΛ : 0 < Λ) (hRΛ : R ≤ √Λ • (1 : Mat d)) :
    α * ‖u‖ ^ 2 + (α + Λ⁻¹) * frobSq D ≤
      ∫ z, inner ℝ (u + act D z) (act (hess V (m + act R z)) (u + act D z)) ∂stdG d
        + (R⁻¹ * D * R⁻¹ * D).trace := by
  have h1 : α * (‖u‖ ^ 2 + frobSq D) ≤
      ∫ z, inner ℝ (u + act D z) (act (hess V (m + act R z)) (u + act D z)) ∂stdG d := by
    rw [← integral_norm_sq_affine, ← integral_const_mul]
    refine integral_mono ((ExpansionAux.integrable_affine_sq u D).const_mul α)
      (pot_deriv_two h m u R D).1 fun z => ?_
    simpa only [hess_inner] using TaylorAux.quad_lower h (m + act R z) (u + act D z)
  have hs := Real.sqrt_pos.2 hΛ
  have h2 : (√Λ)⁻¹ • (1 : Mat d) ≤ R⁻¹ := by
    rw [← NormalAux.smul_one_inv hs]; exact inv_anti hR hRΛ
  have h3 : 0 ≤ D * R⁻¹ * D := by
    have := hR.inv.posSemidef.conjTranspose_mul_mul_same D
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD.eq] at this
    exact this.nonneg
  have h4 : 0 ≤ D * D := by
    have := Matrix.posSemidef_conjTranspose_mul_self D
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD.eq] at this
    exact this.nonneg
  have h5 := trace_mul_mono h2 h3
  have h6 := trace_mul_mono h2 h4
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul] at h5 h6
  have e1 : (D * R⁻¹ * D).trace = (R⁻¹ * (D * D)).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  have e2 : frobSq D = (D * D).trace := by rw [frobSq_eq_trace, hD.eq]
  have e3 : Λ⁻¹ * frobSq D = (√Λ)⁻¹ * ((√Λ)⁻¹ * (D * D).trace) := by
    rw [e2, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hΛ.le]
  have h7 := mul_le_mul_of_nonneg_left h6 (inv_pos.2 hs).le
  rw [e1] at h5
  have e4 : (R⁻¹ * D * R⁻¹ * D).trace = (R⁻¹ * (D * R⁻¹ * D)).trace := by simp only [mul_assoc]
  rw [e4]
  linarith

/-- (3.4) and (3.5): the gradient-domination inequality in root coordinates, for `C ≼ Λ I` and
`Λ ≥ α⁻¹`. -/
theorem root_gradient_domination (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) {Λ : ℝ} (hΛ : α⁻¹ ≤ Λ) (haΛ : a.2 ≤ Λ • (1 : Mat d)) :
    gap V opt a ≤ ‖score V a‖ ^ 2 / (2 * α) + frobSq (rootGrad V a) / (2 * (α + Λ⁻¹)) ∧
      (α + Λ⁻¹) * gap V opt a ≤ ‖score V a‖ ^ 2 + 1 / 2 * frobSq (rootGrad V a) := by
  have hα := h.pos
  have hΛ0 : 0 < Λ := (inv_pos.2 hα).trans_le hΛ
  have hk : 0 < α + Λ⁻¹ := by positivity
  have key := OptimumAux.energy_lower h ha ho.posDef (Real.sqrt_pos.2 hΛ0)
    (OptimumAux.sqrt_le ha haΛ) (OptimumAux.sqrt_le ho.posDef
      ((MainAux.optimal_bounds h ho).2.trans (NormalAux.smul_one_mono hΛ)))
  rw [Real.sq_sqrt hΛ0.le] at key
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hgap : gap V opt a = energy V a - energy V opt := by
    rw [gap, hc a ha, hc opt ho.posDef]; ring
  have hR := OptimumAux.sqrt_transpose ha
  have hR' := OptimumAux.sqrt_transpose ho.posDef
  have hH := (meanHess_isSymm h a).eq
  have e : (((CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2)ᵀ *
      (CFC.sqrt opt.2 - CFC.sqrt a.2)).trace =
      ((-rootGrad V a)ᵀ * (CFC.sqrt opt.2 - CFC.sqrt a.2)).trace := by
    set X := CFC.sqrt opt.2 - CFC.sqrt a.2 with hX
    have hXs : Xᵀ = X := by rw [hX, Matrix.transpose_sub, hR, hR']
    have e1 := trace_swap hR hH hXs
    simp only [rootGrad, Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hR, hH,
      Matrix.neg_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_neg,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, e1, smul_eq_mul]
    ring
  have y1 := OptimumAux.young_vec (score V a) (opt.1 - a.1) hα
  have y2 := OptimumAux.young (-rootGrad V a) (CFC.sqrt opt.2 - CFC.sqrt a.2) hk
  have e2 : frobSq (-rootGrad V a) = frobSq (rootGrad V a) := by simp [frobSq]
  rw [e2] at y2
  rw [e] at key
  have h1 : gap V opt a ≤ ‖score V a‖ ^ 2 / (2 * α) + frobSq (rootGrad V a) / (2 * (α + Λ⁻¹)) := by
    rw [hgap]; linarith
  refine ⟨h1, (mul_le_mul_of_nonneg_left h1 hk.le).trans ?_⟩
  have h2 : α + Λ⁻¹ ≤ 2 * α := by linarith [inv_le_of_inv_le₀ hα hΛ]
  calc _ = (α + Λ⁻¹) / (2 * α) * ‖score V a‖ ^ 2 + 1 / 2 * frobSq (rootGrad V a) := by field_simp
    _ ≤ 1 * ‖score V a‖ ^ 2 + 1 / 2 * frobSq (rootGrad V a) := by
        gcongr; exact (div_le_one (by positivity)).2 h2
    _ = _ := by rw [one_mul]

/-- Proof of Lemma 3.3: with `M = R H R`, `∇_R f` is the symmetric part of `R⁻¹ (M - I)`, and
`‖∇_R f‖_F² ≤ ℓ⁻¹ ‖M - I‖_F²` when `C ≽ ℓ I`. -/
theorem rootGrad_bound (h : Normalized V α β) {a : Param d} {l : ℝ} (hl : 0 < l)
    (h₁ : l • (1 : Mat d) ≤ a.2) :
    rootGrad V a = (1 / 2 : ℝ) •
        ((CFC.sqrt a.2)⁻¹ * (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) +
          (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) * (CFC.sqrt a.2)⁻¹) ∧
      frobSq (rootGrad V a) ≤
        l⁻¹ * frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) := by
  have ha := NormalAux.posDef_of_ge hl h₁
  have hR := OptimumAux.sqrt_transpose ha
  have hH := (meanHess_isSymm h a).eq
  have hu : IsUnit (CFC.sqrt a.2).det := (sqrt_posDef ha).det_pos.ne'.isUnit
  have e1 : (CFC.sqrt a.2)⁻¹ * (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) =
      meanHess V a * CFC.sqrt a.2 - (CFC.sqrt a.2)⁻¹ := by
    rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  have e2 : (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) * (CFC.sqrt a.2)⁻¹ =
      CFC.sqrt a.2 * meanHess V a - (CFC.sqrt a.2)⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc _ (CFC.sqrt a.2), Matrix.mul_nonsing_inv _ hu, mul_one]
  have e3 : rootGrad V a = (1 / 2 : ℝ) •
      ((CFC.sqrt a.2)⁻¹ * (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) +
        (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) * (CFC.sqrt a.2)⁻¹) := by
    rw [e1, e2, rootGrad]; module
  refine ⟨e3, ?_⟩
  set Y := (CFC.sqrt a.2)⁻¹ * (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) with hY
  have e4 : (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1) * (CFC.sqrt a.2)⁻¹ = Yᵀ := by
    rw [e1, e2, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hR, hH]
  have h1 : frobSq (rootGrad V a) ≤ frobSq Y := by
    rw [e3, e4]
    have h2 : frobSq ((1 / 2 : ℝ) • (Y + Yᵀ)) ≤ ∑ i, ∑ j, (Y i j ^ 2 / 2 + Y j i ^ 2 / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        nlinarith [sq_nonneg (Y i j - Y j i)]
    refine h2.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => Y j i ^ 2), frobSq]
    ring
  have h3 := OptimumAux.le_frobSq_sqrt_mul ha h₁ Y
  rw [hY, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, ← hY] at h3
  rw [← div_eq_inv_mul, le_div_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_left h1 hl.le]

/-! ## The precision equation and (3.1) -/

/-- The precision equation `d/dt C_t⁻¹ = H(a_t) - C_t⁻¹` in the proof of Lemma 3.1. -/
theorem flow_precision_deriv {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (a s).2⁻¹) (meanHess V (a t) - (a t).2⁻¹) (Ici 0) t :=
  FlowAux.prec_deriv hf ht

namespace ConvergenceComplementsAux

section
open scoped Matrix.Norms.Frobenius

/-- `s ↦ H(a_s)` is continuous along the flow. -/
theorem meanHess_continuousOn (hV : UniformCurvature V) {a : ℝ → Param d} (hf : IsFlow V a)
    (T : ℝ) : ContinuousOn (fun s => meanHess V (a s)) (Icc 0 T) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  obtain ⟨N, hN⟩ := ExistenceAux.flow_mem_region h hf T
  obtain ⟨K, hK⟩ := ExistenceAux.region_lipschitz h N
  have ha : ContinuousOn a (Icc 0 T) := fun s hs =>
    (ExistenceAux.flow_deriv hf hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have h1 : ContinuousOn (fun s => (ExistenceAux.flowField V (ExistenceAux.psi (a s))).2)
      (Icc 0 T) :=
    (hK.continuousOn.comp ha hN).snd
  have h2 : ContinuousOn (fun s => (a s).2⁻¹) (Icc 0 T) := fun s hs =>
    (FlowAux.prec_deriv hf hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  refine (h2.sub ((h2.mul h1).mul h2)).congr fun s hs => ?_
  have hp := hf.posDef s hs.1
  have hu := hp.det_pos.ne'.isUnit
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [ExistenceAux.flowField_psi hp]
  simp only [mul_sub, sub_mul, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one, sub_sub_cancel]

end

theorem meanHess_entry_continuousOn (hV : UniformCurvature V) {a : ℝ → Param d} (hf : IsFlow V a)
    (T : ℝ) (i j : Fin d) : ContinuousOn (fun s => meanHess V (a s) i j) (Icc 0 T) :=
  (continuous_id.matrix_elem i j).comp_continuousOn (meanHess_continuousOn hV hf T)

/-- One step of either update from `C ≼ Λ I`, for the step sizes of Theorem 4.2. -/
theorem step_descent (h : Normalized V α β) (opt : Param d) (s : Update) {Λ τ : ℝ} (hΛ : α⁻¹ ≤ Λ)
    (hτ : 0 < τ) (hτ' : τ ≤ match s with
      | .riemannian => (2 * (β * Λ))⁻¹
      | .bregman => (β * Λ)⁻¹)
    {b : Param d} (hb : b.2.PosDef) (hbΛ : b.2 ≤ Λ • (1 : Mat d)) :
    (exactUpdate s V τ b).2.PosDef ∧ (exactUpdate s V τ b).2 ≤ Λ • (1 : Mat d) ∧
      gap V opt (exactUpdate s V τ b) ≤ gap V opt b - τ / 8 * gradNormSq V b := by
  have hL := NormalAux.one_le_mul h hΛ
  have hG := NormalAux.gradNormSq_nonneg (V := V) hb
  cases s
  · have hτ1 : τ ≤ (β * Λ)⁻¹ := hτ'.trans (inv_anti₀ (by linarith) (by linarith))
    refine ⟨riemStep_posDef (m := b.1) hb (meanHess_isSymm h b),
      riemStep_le (m := b.1) h.pos hb hbΛ hΛ (meanHess_bounds h b) hτ hτ1 h.le, ?_⟩
    have d1 := riemUpdate_descent h hb hbΛ hL hτ hτ'
    have d2 := mul_nonneg hτ.le hG
    simp only [exactUpdate, gap]
    linarith
  · refine ⟨(bregStep_inv (m := b.1) hb (NormalAux.meanHess_nonneg h b) hτ).1,
      bregStep_le (m := b.1) h.pos hb hbΛ hΛ (meanHess_bounds h b).1 hτ, ?_⟩
    have d1 := NormalAux.breg_descent h opt hb hbΛ hΛ hτ hτ'
    have hL0 : 0 < β * Λ := by linarith
    have hτL : τ * (β * Λ) ≤ 1 := by
      calc τ * (β * Λ) ≤ (β * Λ)⁻¹ * (β * Λ) := by gcongr
        _ = 1 := inv_mul_cancel₀ hL0.ne'
    have d3 : τ / 8 ≤ τ / (2 * (1 + τ * (β * Λ)) ^ 2) := by
      have : 0 < τ * (β * Λ) := by positivity
      exact div_le_div_of_nonneg_left hτ.le (by positivity) (by nlinarith)
    have d4 := mul_le_mul_of_nonneg_right d3 hG
    simp only [exactUpdate]
    linarith

/-- One Riemannian step on the band (B.1) with step size `(2K)⁻¹`. -/
theorem riem_band (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt) {K : ℝ}
    (hK : β / α ≤ K) {b : Param d} (b1 : (2 * β)⁻¹ • (1 : Mat d) ≤ b.2)
    (b2 : b.2 ≤ α⁻¹ • (1 : Mat d)) :
    ((2 * β)⁻¹ • (1 : Mat d) ≤ (riemUpdate V (2 * K)⁻¹ b).2 ∧
        (riemUpdate V (2 * K)⁻¹ b).2 ≤ α⁻¹ • (1 : Mat d)) ∧
      1 / (β / α) * gap V opt b ≤ gradNormSq V b ∧
      gap V opt (riemUpdate V (2 * K)⁻¹ b) ≤ (1 - 1 / (4 * (β / α) * K)) * gap V opt b := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hκ : 0 < β / α := by positivity
  have hK0 : 0 < K := hκ.trans_le hK
  have hτ : 0 < (2 * K)⁻¹ := by positivity
  have hτ2 : (2 * K)⁻¹ ≤ (2 * (β * α⁻¹))⁻¹ := by
    rw [← div_eq_mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
  have hτ1 : (2 * K)⁻¹ ≤ (β * α⁻¹)⁻¹ :=
    hτ2.trans (inv_anti₀ (by positivity) (by rw [← div_eq_mul_inv]; linarith))
  have hb := NormalAux.posDef_of_ge (by positivity) b1
  have d2 := gradient_domination_band h ho (by positivity) b1 b2
  have d4 : 2 * α * (2 * β)⁻¹ = 1 / (β / α) := by field_simp
  rw [d4] at d2
  refine ⟨⟨riemStep_ge (m := b.1) hα hb b1 b2 (meanHess_bounds h b) h.le hτ hτ1,
    riemStep_le (m := b.1) hα hb b2 le_rfl (meanHess_bounds h b) hτ hτ1 h.le⟩, d2, ?_⟩
  have d1 := riemUpdate_descent h hb b2 (NormalAux.one_le_mul h le_rfl) hτ hτ2
  have d5 := mul_le_mul_of_nonneg_left d2 (half_pos hτ).le
  have d6 : (2 * K)⁻¹ / 2 * (1 / (β / α) * gap V opt b) = 1 / (4 * (β / α) * K) * gap V opt b := by
    field_simp; ring
  unfold gap at *
  linarith

/-- One Bregman step on the band (B.1) with step size `(2K)⁻¹`. -/
theorem breg_band (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt) {K : ℝ}
    (hK : β / α ≤ K) {b : Param d} (b1 : β⁻¹ • (1 : Mat d) ≤ b.2)
    (b2 : b.2 ≤ α⁻¹ • (1 : Mat d)) :
    (β⁻¹ • (1 : Mat d) ≤ (bregUpdate V (2 * K)⁻¹ b).2 ∧
        (bregUpdate V (2 * K)⁻¹ b).2 ≤ α⁻¹ • (1 : Mat d)) ∧
      2 / (β / α) * gap V opt b ≤ gradNormSq V b ∧
      gap V opt (bregUpdate V (2 * K)⁻¹ b) ≤ (1 - 2 / (9 * (β / α) * K)) * gap V opt b := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hκ : 0 < β / α := by positivity
  have hK0 : 0 < K := hκ.trans_le hK
  have hτ : 0 < (2 * K)⁻¹ := by positivity
  have hτ1 : (2 * K)⁻¹ ≤ (β * α⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
  have hb := NormalAux.posDef_of_ge (by positivity) b1
  have d2 := gradient_domination_band h ho (by positivity) b1 b2
  have d4 : 2 * α * β⁻¹ = 2 / (β / α) := by field_simp
  rw [d4] at d2
  refine ⟨⟨bregStep_ge (m := b.1) hβ hb b1 (NormalAux.meanHess_nonneg h b)
      (meanHess_bounds h b).2 hτ,
    bregStep_le (m := b.1) hα hb b2 le_rfl (meanHess_bounds h b).1 hτ⟩, d2, ?_⟩
  have d1 := NormalAux.breg_descent h opt hb b2 le_rfl hτ hτ1
  have d3 : 1 / (9 * K) ≤ (2 * K)⁻¹ / (2 * (1 + (2 * K)⁻¹ * (β * α⁻¹)) ^ 2) := by
    have e1 : (2 * K)⁻¹ * (β * α⁻¹) ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, inv_mul_le_iff₀ (by positivity)]; linarith
    have e2 : 0 ≤ (2 * K)⁻¹ * (β * α⁻¹) := by positivity
    calc 1 / (9 * K) = (2 * K)⁻¹ / (2 * (1 + 1 / 2) ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have d5 := mul_le_mul_of_nonneg_right d3 (NormalAux.gradNormSq_nonneg (V := V) hb)
  have d6 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ 1 / (9 * K))
  have d7 : 1 / (9 * K) * (2 / (β / α) * gap V opt b) = 2 / (9 * (β / α) * K) * gap V opt b := by
    field_simp
  linarith

theorem iterate_pull {S : Mat d} (hS : IsUnit S.det) (hV : UniformCurvature V) (s : Update)
    {a : Param d} (ha : a.2.PosDef) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ((exactUpdate s V τ)^[n] a).2.PosDef ∧
      (exactUpdate s (pullV V S 0) τ)^[n] (pullA S 0 a) =
        pullA S 0 ((exactUpdate s V τ)^[n] a) := by
  cases s
  · exact riemUpdate_iterate_pull hS hV ha τ n
  · exact bregUpdate_iterate_pull hS hV ha hτ n

theorem iterate_posDef (hV : UniformCurvature V) (s : Update) {a : Param d} (ha : a.2.PosDef)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : ((exactUpdate s V τ)^[n] a).2.PosDef :=
  (iterate_pull (S := 1) (by simp) hV s ha hτ n).1

theorem hess_inv_posDef (hV : UniformCurvature V) (x : Vec d) : (hess V x)⁻¹.PosDef := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  exact (NormalAux.posDef_of_ge h.pos (h.bounds x).1).inv

end ConvergenceComplementsAux

open ConvergenceComplementsAux

/-- (3.1): `C_t⁻¹ = e^{-t} C₀⁻¹ + ∫₀ᵗ e^{-(t-s)} H(a_s) ds`, with the integral taken entry by entry;
the integrand is continuous on `[0, t]`. -/
theorem flow_precision_duhamel (hV : UniformCurvature V) {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ}
    (ht : 0 ≤ t) :
    (∀ i j, ContinuousOn (fun s => Real.exp (-(t - s)) * meanHess V (a s) i j) (Icc 0 t)) ∧
    (a t).2⁻¹ = Real.exp (-t) • (a 0).2⁻¹ +
      Matrix.of fun i j => ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * meanHess V (a s) i j := by
  have hc : ∀ i j, ContinuousOn (fun s => Real.exp (-(t - s)) * meanHess V (a s) i j) (Icc 0 t) :=
    fun i j => (by fun_prop : Continuous fun s : ℝ => Real.exp (-(t - s))).continuousOn.mul
      (meanHess_entry_continuousOn hV hf t i j)
  refine ⟨hc, ?_⟩
  ext i j
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp (-(t - s)) * (a s).2⁻¹ i j)
      (Real.exp (-(t - s)) * meanHess V (a s) i j) (Ici 0) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(t - s))) (Real.exp (-(t - s))) s := by
      simpa using (((hasDerivAt_id s).const_sub t).fun_neg).exp
    refine (h1.hasDerivWithinAt.fun_mul
      (FlowAux.mat_iff.1 (flow_precision_deriv hf hs) i j)).congr_deriv ?_
    rw [Matrix.sub_apply]; ring
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1.le).mono (Ioi_subset_Ici hs.1.le))
    ((hc i j).intervalIntegrable_of_Icc ht)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, key]
  simp

/-! ## Theorem 3.4: the first hitting time -/

/-- `T_glob(ε)`, the first time at which `Δ(a_t) ≤ ε`. -/
noncomputable def globalTime (V : Vec d → ℝ) (opt : Param d) (a : ℝ → Param d) (ε : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ gap V opt (a t) ≤ ε}

/-- The objective gap is nonincreasing along the flow. -/
theorem flow_gap_antitone (hV : UniformCurvature V) (opt : Param d) {a : ℝ → Param d}
    (hf : IsFlow V a) : AntitoneOn (fun t => gap V opt (a t)) (Ici 0) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (NormalAux.gap_deriv h opt hf s hs).continuousWithinAt)
    (fun s hs => (NormalAux.gap_deriv h opt hf s (interior_subset hs)).mono interior_subset)
    fun s hs => neg_nonpos.2 (NormalAux.gradNormSq_nonneg (hf.posDef s (interior_subset hs)))

section
variable [NeZero d]

/-- `T_glob(ε)` is a time at which the gap is at most `ε`, and it is the first one. -/
theorem globalTime_isLeast (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {t | 0 ≤ t ∧ gap V opt (a t) ≤ ε} (globalTime V opt a ε) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hne : {t | 0 ≤ t ∧ gap V opt (a t) ≤ ε}.Nonempty := by
    rcases le_or_gt (gap V opt (a 0)) ε with h0 | h0
    · exact ⟨0, le_rfl, h0⟩
    · exact ⟨_, le_max_left 0 _, flow_time hV ho hf hε h0 (le_max_right 0 _)⟩
  have hb : BddBelow {t | 0 ≤ t ∧ gap V opt (a t) ≤ ε} := ⟨0, fun t ht => ht.1⟩
  have hc : ContinuousOn (fun t => gap V opt (a t)) (Ici 0) := fun s hs =>
    (NormalAux.gap_deriv h opt hf s hs).continuousWithinAt
  have hcl : IsClosed {t | 0 ≤ t ∧ gap V opt (a t) ≤ ε} :=
    hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  exact ⟨hcl.csInf_mem hne hb, fun t ht => csInf_le hb ht⟩

/-- The gap is at most `ε` exactly from time `T_glob(ε)` on. -/
theorem gap_le_iff_globalTime_le (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    gap V opt (a t) ≤ ε ↔ globalTime V opt a ε ≤ t :=
  have h := globalTime_isLeast hV ho hf hε
  ⟨fun h1 => h.2 ⟨ht, h1⟩, fun h1 => (flow_gap_antitone hV opt hf h.1.1 ht h1).trans h.1.2⟩

/-- Theorem 3.4, (3.8): `T_glob(ε) ≤ log₊(1/λ₀) + (κ_aff/2) log(Δ(a₀)/ε) + 1/2` for every initial
covariance. -/
theorem globalTime_le (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt (a 0)) :
    globalTime V opt a ε ≤ max 0 (Real.log (1 / lambdaMinRel opt.2 (a 0).2))
      + kappaAff V / 2 * Real.log (gap V opt (a 0) / ε) + 1 / 2 := by
  have h1 := Real.log_pos ((one_lt_div hε).2 hε')
  have h2 := one_le_kappaAff hV
  have h3 := le_max_left 0 (Real.log (1 / lambdaMinRel opt.2 (a 0).2))
  exact (globalTime_isLeast hV ho hf hε).2 ⟨by positivity, flow_time hV ho hf hε hε' le_rfl⟩

/-- Theorem 1.1: `T_glob(ε) ≤ (κ_aff/2) log(Δ(a₀)/ε)` for the inverse-Hessian initialization. -/
theorem globalTime_le_hessian_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) (x : Vec d) (h0 : (a 0).2 = (hess V x)⁻¹) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < gap V opt (a 0)) :
    globalTime V opt a ε ≤ kappaAff V / 2 * Real.log (gap V opt (a 0) / ε) := by
  have h1 := Real.log_pos ((one_lt_div hε).2 hε')
  have h2 := one_le_kappaAff hV
  exact (globalTime_isLeast hV ho hf hε).2
    ⟨by positivity, flow_time_hessian_init hV ho hf x h0 hε hε' le_rfl⟩

/-! ## Theorem 4.2: the number of iterations -/

/-- The largest step size allowed in Theorem 4.2. -/
noncomputable def maxStep (s : Update) (V : Vec d → ℝ) (opt a₀ : Param d) : ℝ :=
  match s with
  | .riemannian => (2 * kappaAff V * max 1 (lambdaMaxRel opt.2 a₀.2))⁻¹
  | .bregman => (kappaAff V * max 1 (lambdaMaxRel opt.2 a₀.2))⁻¹

/-- `N^s_glob(ε) = inf {n ≥ 0 : Δ(a_n) ≤ ε}` for the update `s` with step size `τ` from `a₀`. -/
noncomputable def globalCount (s : Update) (V : Vec d → ℝ) (opt : Param d) (τ : ℝ) (a₀ : Param d)
    (ε : ℝ) : ℕ :=
  sInf {n | gap V opt ((exactUpdate s V τ)^[n] a₀) ≤ ε}

/-- The infimum defining `N^s_glob(ε)` is attained, and it is at most the explicit count at the end
of the proof of Theorem 4.2. -/
theorem globalCount_isLeast (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ maxStep s V opt a₀) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt a₀) :
    IsLeast {n | gap V opt ((exactUpdate s V τ)^[n] a₀) ≤ ε} (globalCount s V opt τ a₀ ε) ∧
      globalCount s V opt τ a₀ ε ≤ ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))⌉₊
        + ⌈24 * kappaAff V / τ * Real.log (gap V opt a₀ / ε)⌉₊ := by
  have hmem : ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))⌉₊
      + ⌈24 * kappaAff V / τ * Real.log (gap V opt a₀ / ε)⌉₊ ∈
      {n | gap V opt ((exactUpdate s V τ)^[n] a₀) ≤ ε} := by
    cases s
    · exact riem_arbitrary_init hV ho ha hτ hτ' hε hε' le_rfl
    · exact breg_arbitrary_init hV ho ha hτ hτ' hε hε' le_rfl
  exact ⟨⟨Nat.sInf_mem ⟨_, hmem⟩, fun n hn => Nat.sInf_le hn⟩, Nat.sInf_le hmem⟩

/-- Theorem 4.2: `N^s_glob(ε) = O(1 + Δt⁻¹ log₊(1/λ₀) + κ_aff Δt⁻¹ log(Δ(a₀)/ε))`, with the
numerical constant `24` for every dimension, target, initialization, step size and accuracy. -/
theorem globalCount_le (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ maxStep s V opt a₀) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt a₀) :
    (globalCount s V opt τ a₀ ε : ℝ) ≤
      24 * (1 + 1 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))
        + kappaAff V / τ * Real.log (gap V opt a₀ / ε)) := by
  have h1 := Real.log_pos ((one_lt_div hε).2 hε')
  have h2 := one_le_kappaAff hV
  have h3 := le_max_left 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))
  have h4 : (globalCount s V opt τ a₀ ε : ℝ) ≤ _ :=
    Nat.cast_le.2 (globalCount_isLeast hV ho s ha hτ hτ' hε hε').2
  push_cast at h4
  have h5 := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2)))
  have h6 := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 24 * kappaAff V / τ * Real.log (gap V opt a₀ / ε))
  have h7 : 0 ≤ 1 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2)) := by positivity
  have e1 : 2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2)) =
    2 * (1 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))) := by ring
  have e2 : 24 * kappaAff V / τ * Real.log (gap V opt a₀ / ε) =
    24 * (kappaAff V / τ * Real.log (gap V opt a₀ / ε)) := by ring
  linarith

/-- After Theorem 4.2: if `λ_max(C⋆^{-1/2} C₀ C⋆^{-1/2}) ≤ M`, a step of order `κ_aff⁻¹` is
admissible for both updates. -/
theorem maxStep_ge (hV : UniformCurvature V) (s : Update) (opt a₀ : Param d) {M : ℝ}
    (hM : lambdaMaxRel opt.2 a₀.2 ≤ M) :
    0 < (2 * kappaAff V * max 1 M)⁻¹ ∧ (2 * kappaAff V * max 1 M)⁻¹ ≤ maxStep s V opt a₀ := by
  have hκ := one_le_kappaAff hV
  have h1 := le_max_left 1 (lambdaMaxRel opt.2 a₀.2)
  have h2 : max 1 (lambdaMaxRel opt.2 a₀.2) ≤ max 1 M := max_le_max le_rfl hM
  refine ⟨by positivity, ?_⟩
  cases s
  · exact inv_anti₀ (by positivity) (by gcongr)
  · exact inv_anti₀ (by positivity) (by nlinarith [mul_le_mul h2 hκ zero_le_one (by positivity)])

/-- Theorem 4.2 when `λ_max(C⋆^{-1/2} C₀ C⋆^{-1/2}) ≤ M`, with a step of order `κ_aff⁻¹`. -/
theorem globalCount_le_of_lambdaMax (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) {M : ℝ} (hM : lambdaMaxRel opt.2 a₀.2 ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt a₀) :
    (globalCount s V opt (2 * kappaAff V * max 1 M)⁻¹ a₀ ε : ℝ) ≤
      48 * max 1 M * (1 + kappaAff V * max 0 (Real.log (1 / lambdaMinRel opt.2 a₀.2))
        + kappaAff V ^ 2 * Real.log (gap V opt a₀ / ε)) := by
  obtain ⟨h1, h2⟩ := maxStep_ge hV s opt a₀ hM
  refine (globalCount_le hV ho s ha h1 h2 hε hε').trans ?_
  rw [div_inv_eq_mul, div_inv_eq_mul]
  have h3 := le_max_left 1 M
  linarith

/-- The descent inequality in the proof of Theorem 4.2, along the whole iteration. -/
theorem iterate_descent (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ maxStep s V opt a₀) (n : ℕ) :
    gap V opt ((exactUpdate s V τ)^[n + 1] a₀) ≤ gap V opt ((exactUpdate s V τ)^[n] a₀)
      - τ / 8 * gradNormSq V ((exactUpdate s V τ)^[n] a₀) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hb := MainAux.init_bounds hS hV h ho ha
  have hi := iterate_pull hS hV s ha hτ
  have hΛ : α⁻¹ ≤ max 1 (lambdaMaxRel opt.2 a₀.2) / α := by
    rw [← one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) h.pos.le
  have hτ2 : τ ≤ match (generalizing := false) s with
      | .riemannian => (2 * (β * (max 1 (lambdaMaxRel opt.2 a₀.2) / α)))⁻¹
      | .bregman => (β * (max 1 (lambdaMaxRel opt.2 a₀.2) / α))⁻¹ := by
    cases s <;> (convert hτ' using 1; simp only [maxStep]; rw [← hκ]; congr 1; ring)
  have hP : ∀ k : ℕ, (pullA S 0 ((exactUpdate s V τ)^[k] a₀)).2 ≤
      (max 1 (lambdaMaxRel opt.2 a₀.2) / α) • (1 : Mat d) := by
    intro k
    induction k with
    | zero => exact hb.2
    | succ k ih =>
      have := (step_descent h (pullA S 0 opt) s hΛ hτ hτ2 ((pullA_posDef hS).2 (hi k).1) ih).2.1
      rwa [← (hi k).2, ← Function.iterate_succ_apply' (exactUpdate s (pullV V S 0) τ),
        (hi (k + 1)).2] at this
  have := (step_descent h (pullA S 0 opt) s hΛ hτ hτ2 ((pullA_posDef hS).2 (hi n).1) (hP n)).2.2
  rwa [← (hi n).2, ← Function.iterate_succ_apply' (exactUpdate s (pullV V S 0) τ),
    (hi (n + 1)).2, (hi n).2, gap_pull hS hV.contDiff ho.posDef (hi _).1,
    gap_pull hS hV.contDiff ho.posDef (hi _).1, gradNormSq_pull hS hV (hi n).1] at this

/-- Under the step sizes of Theorem 4.2 the gap is at most `ε` exactly from iteration
`N^s_glob(ε)` on. -/
theorem gap_le_iff_globalCount_le (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ maxStep s V opt a₀) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt a₀) (n : ℕ) :
    gap V opt ((exactUpdate s V τ)^[n] a₀) ≤ ε ↔ globalCount s V opt τ a₀ ε ≤ n := by
  have h := (globalCount_isLeast hV ho s ha hτ hτ' hε hε').1
  have hm : Antitone fun n => gap V opt ((exactUpdate s V τ)^[n] a₀) :=
    antitone_nat_of_succ_le fun n => by
      have h1 := iterate_descent hV ho s ha hτ hτ' n
      have h2 := mul_nonneg hτ.le
        (NormalAux.gradNormSq_nonneg (V := V) (iterate_posDef hV s ha hτ n))
      linarith
  exact ⟨fun h1 => h.2 h1, fun h1 => (hm h1).trans h.1⟩

/-! ## Theorem 4.1: the one-step bounds, and an upper bound `K` in place of `κ_aff` -/

/-- Proof of Theorem 4.1, Riemannian update, with the step size `(2K)⁻¹` for any `K ≥ κ_aff`:
`‖grad ℰ(a_n)‖² ≥ κ_aff⁻¹ Δ(a_n)` and `Δ(a_{n+1}) ≤ (1 - 1/(4 κ_aff K)) Δ(a_n)`. -/
theorem riem_hessian_init_step (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (m x : Vec d) {K : ℝ} (hK : kappaAff V ≤ K) (n : ℕ) :
    1 / kappaAff V * gap V opt ((riemUpdate V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤
        gradNormSq V ((riemUpdate V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ∧
      gap V opt ((riemUpdate V (2 * K)⁻¹)^[n + 1] (m, (hess V x)⁻¹)) ≤
        (1 - 1 / (4 * kappaAff V * K)) *
          gap V opt ((riemUpdate V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hβ := h.pos.trans_le h.le
  have hb := MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV hS h rfl
  have ha := hess_inv_posDef hV x
  have hi := fun n => riemUpdate_iterate_pull (b := 0) (a := (m, (hess V x)⁻¹)) hS hV ha (2 * K)⁻¹ n
  have ho' := isOptimal_pull (b := 0) hS hV.contDiff ho
  rw [← hκ] at hK
  have hP : ∀ k, (2 * β)⁻¹ • (1 : Mat d) ≤
        (pullA S 0 ((riemUpdate V (2 * K)⁻¹)^[k] (m, (hess V x)⁻¹))).2 ∧
      (pullA S 0 ((riemUpdate V (2 * K)⁻¹)^[k] (m, (hess V x)⁻¹))).2 ≤ α⁻¹ • (1 : Mat d) := by
    intro k
    induction k with
    | zero => exact ⟨(NormalAux.smul_one_mono (inv_anti₀ hβ (by linarith))).trans hb.1, hb.2⟩
    | succ k ih =>
      have := (riem_band h ho' hK ih.1 ih.2).1
      rwa [← (hi k).2, ← Function.iterate_succ_apply' (riemUpdate (pullV V S 0) _), (hi (k + 1)).2]
        at this
  have := (riem_band h ho' hK (hP n).1 (hP n).2).2
  rwa [← (hi n).2, ← Function.iterate_succ_apply' (riemUpdate (pullV V S 0) _), (hi (n + 1)).2,
    (hi n).2, gap_pull hS hV.contDiff ho.posDef (hi _).1,
    gap_pull hS hV.contDiff ho.posDef (hi _).1, gradNormSq_pull hS hV (hi n).1, hκ] at this

/-- Proof of Theorem 4.1, Bregman update, with the step size `(2K)⁻¹` for any `K ≥ κ_aff`:
`‖grad ℰ(a_n)‖² ≥ 2 κ_aff⁻¹ Δ(a_n)` and `Δ(a_{n+1}) ≤ (1 - 2/(9 κ_aff K)) Δ(a_n)`. -/
theorem breg_hessian_init_step (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (m x : Vec d) {K : ℝ} (hK : kappaAff V ≤ K) (n : ℕ) :
    2 / kappaAff V * gap V opt ((bregUpdate V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤
        gradNormSq V ((bregUpdate V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ∧
      gap V opt ((bregUpdate V (2 * K)⁻¹)^[n + 1] (m, (hess V x)⁻¹)) ≤
        (1 - 2 / (9 * kappaAff V * K)) *
          gap V opt ((bregUpdate V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hK0 : 0 < K := (one_pos.trans_le (one_le_kappaAff hV)).trans_le hK
  have hb := MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV hS h rfl
  have ha := hess_inv_posDef hV x
  have hi := fun n => bregUpdate_iterate_pull (b := 0) (a := (m, (hess V x)⁻¹)) hS hV ha
    (τ := (2 * K)⁻¹) (by positivity) n
  have ho' := isOptimal_pull (b := 0) hS hV.contDiff ho
  rw [← hκ] at hK
  have hP : ∀ k, β⁻¹ • (1 : Mat d) ≤
        (pullA S 0 ((bregUpdate V (2 * K)⁻¹)^[k] (m, (hess V x)⁻¹))).2 ∧
      (pullA S 0 ((bregUpdate V (2 * K)⁻¹)^[k] (m, (hess V x)⁻¹))).2 ≤ α⁻¹ • (1 : Mat d) := by
    intro k
    induction k with
    | zero => exact hb
    | succ k ih =>
      have := (breg_band h ho' hK ih.1 ih.2).1
      rwa [← (hi k).2, ← Function.iterate_succ_apply' (bregUpdate (pullV V S 0) _), (hi (k + 1)).2]
        at this
  have := (breg_band h ho' hK (hP n).1 (hP n).2).2
  rwa [← (hi n).2, ← Function.iterate_succ_apply' (bregUpdate (pullV V S 0) _), (hi (n + 1)).2,
    (hi n).2, gap_pull hS hV.contDiff ho.posDef (hi _).1,
    gap_pull hS hV.contDiff ho.posDef (hi _).1, gradNormSq_pull hS hV (hi n).1, hκ] at this

/-- Theorem 4.1 with the step size `(2K)⁻¹` for any `K ≥ κ_aff`. -/
theorem hessian_init_rate_upper (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) (m x : Vec d) {K : ℝ} (hK : kappaAff V ≤ K) (n : ℕ) :
    gap V opt ((exactUpdate s V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤
      (1 - 2 / (9 * kappaAff V * K)) ^ n * gap V opt (m, (hess V x)⁻¹) := by
  have hκ := one_le_kappaAff hV
  have hK0 : 1 ≤ K := hκ.trans hK
  have hκK := one_le_mul_of_one_le_of_one_le hκ hK0
  have hq : 0 ≤ 1 - 2 / (9 * kappaAff V * K) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hg : 0 ≤ gap V opt ((exactUpdate s V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) :=
      NormalAux.gap_nonneg ho (iterate_posDef hV s (hess_inv_posDef hV x) (by positivity) n)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih hq).trans (le_of_eq (by ring)))
    cases s
    · refine (riem_hessian_init_step hV ho m x hK n).2.trans (mul_le_mul_of_nonneg_right ?_ hg)
      have : 2 / (9 * kappaAff V * K) ≤ 1 / (4 * kappaAff V * K) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · exact (breg_hessian_init_step hV ho m x hK n).2

/-- Theorem 1.2 for `N^s_glob(ε)`: from the inverse-Hessian initialization and with the step size
`(2K)⁻¹`, `K ≥ κ_aff`, the first iteration with gap at most `ε` is attained and is at most
`⌈(9/2) κ_aff K log(Δ₀/ε)⌉`. For `K = κ_aff` this is the prescribed step. -/
theorem globalCount_hessian_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (s : Update) (m x : Vec d) {K : ℝ} (hK : kappaAff V ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < gap V opt (m, (hess V x)⁻¹)) :
    IsLeast {n | gap V opt ((exactUpdate s V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤ ε}
        (globalCount s V opt (2 * K)⁻¹ (m, (hess V x)⁻¹) ε) ∧
      globalCount s V opt (2 * K)⁻¹ (m, (hess V x)⁻¹) ε ≤
        ⌈9 / 2 * kappaAff V * K * Real.log (gap V opt (m, (hess V x)⁻¹) / ε)⌉₊ := by
  have hκ := one_le_kappaAff hV
  have hK0 : 1 ≤ K := hκ.trans hK
  have hκK := one_le_mul_of_one_le_of_one_le hκ hK0
  have hG := hε.trans hε'
  have hmem : ⌈9 / 2 * kappaAff V * K * Real.log (gap V opt (m, (hess V x)⁻¹) / ε)⌉₊ ∈
      {n | gap V opt ((exactUpdate s V (2 * K)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤ ε} := by
    set G := gap V opt (m, (hess V x)⁻¹)
    refine (hessian_init_rate_upper hV ho s m x hK _).trans ?_
    set n := ⌈9 / 2 * kappaAff V * K * Real.log (G / ε)⌉₊
    have h1 : 2 / (9 * kappaAff V * K) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h2 : Real.log (G / ε) ≤ n * (2 / (9 * kappaAff V * K)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith [Nat.le_ceil (9 / 2 * kappaAff V * K * Real.log (G / ε))]
    calc _ ≤ Real.exp (-(2 / (9 * kappaAff V * K))) ^ n * G := by
          gcongr
          linarith [Real.add_one_le_exp (-(2 / (9 * kappaAff V * K)))]
      _ = Real.exp (-(n * (2 / (9 * kappaAff V * K)))) * G := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ Real.exp (-Real.log (G / ε)) * G := by gcongr
      _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  exact ⟨⟨Nat.sInf_mem ⟨_, hmem⟩, fun n hn => Nat.sInf_le hn⟩, Nat.sInf_le hmem⟩

/-! ## The differential inequality for Theorem 3.4, and Remark 3.2 -/

/-- Proof of Theorem 3.4 for the inverse-Hessian initialization:
`d/dt Δ(a_t) = -‖grad ℰ(a_t)‖² ≤ -(2/κ_aff) Δ(a_t)`. -/
theorem flow_hessian_init_deriv (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) (x : Vec d) (h0 : (a 0).2 = (hess V x)⁻¹) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => gap V opt (a s)) (-gradNormSq V (a t)) (Ici 0) t ∧
      2 / kappaAff V * gap V opt (a t) ≤ gradNormSq V (a t) := by
  obtain ⟨α', β', h'⟩ := AffineAux.normalized hV
  refine ⟨NormalAux.gap_deriv h' opt hf t ht, ?_⟩
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hα := h.pos
  have hβ := hα.trans_le h.le
  have hb := flow_cov_band h (isFlow_pull (b := 0) hS hV hf) (MainAux.hess_init_pull hV hS h h0) ht
  have := gradient_domination_band h (isOptimal_pull (b := 0) hS hV.contDiff ho) (inv_pos.2 hβ)
    hb.1 hb.2
  rw [gap_pull hS hV.contDiff ho.posDef (hf.posDef t ht), gradNormSq_pull hS hV (hf.posDef t ht)]
    at this
  refine le_trans (le_of_eq ?_) this
  rw [← hκ]; field_simp

/-- Remark 3.2, in the original coordinates: with `λ₀ = λ_min(C⋆^{-1/2} C₀ C⋆^{-1/2})` and
`β_⋆ = β_{C⋆}`, `C_t ≽ λ₀ eᵗ / (1 + β_⋆ λ₀ (eᵗ - 1)) C⋆` for `t ≥ 0`, and `C_t ≽ (2 β_⋆)⁻¹ C⋆` for
`t ≥ log₊(1/(β_⋆ λ₀))`. -/
theorem flow_cov_recovery_optimal (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) :
    (∀ t, 0 ≤ t → (lambdaMinRel opt.2 (a 0).2 * Real.exp t /
        (1 + betaRel V opt.2 * lambdaMinRel opt.2 (a 0).2 * (Real.exp t - 1))) • opt.2 ≤ (a t).2) ∧
      ∀ t, max 0 (Real.log (1 / (betaRel V opt.2 * lambdaMinRel opt.2 (a 0).2))) ≤ t →
        (2 * betaRel V opt.2)⁻¹ • opt.2 ≤ (a t).2 := by
  have hS : IsUnit (CFC.sqrt opt.2).det := (sqrt_posDef ho.posDef).det_pos.ne'.isUnit
  have h := normalized_pull hV ho.posDef 0
  have hf' := isFlow_pull (b := 0) hS hV hf
  have h1 : (CFC.sqrt opt.2)⁻¹ * opt.2 * (CFC.sqrt opt.2)⁻¹ᵀ = 1 := by
    have h2 : (CFC.sqrt opt.2)ᵀ = CFC.sqrt opt.2 := posDef_isSymm (sqrt_posDef ho.posDef)
    rw [Matrix.transpose_nonsing_inv, h2]
    nth_rw 2 [← sqrt_mul_sqrt ho.posDef]
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul, Matrix.mul_nonsing_inv _ hS]
  have e : ∀ (c : ℝ) (b : Param d), c • (1 : Mat d) ≤ (pullA (CFC.sqrt opt.2) 0 b).2 ↔
      c • opt.2 ≤ b.2 := fun c b => by
    rw [← h1, AffineAux.smul_conj]; exact AffineAux.conj_le_iff hS
  obtain ⟨l1, l2⟩ := MainAux.lambdaMinRel_spec ho.posDef (hf.posDef 0 le_rfl)
  exact ⟨fun t ht => (e _ _).1 (flow_cov_lower h hf' l1 ((e _ _).2 l2) ht),
    fun t ht => (e _ _).1 (flow_cov_recovery h hf' l1 ((e _ _).2 l2) ht)⟩

end

/-- Remark 3.2: for the standard Gaussian target the covariance equation is `C' = C - C²`. -/
theorem gaussian_cov_deriv {a : ℝ → Param d} (hf : IsFlow (stdV d) a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (a s).2) ((a t).2 - (a t).2 ^ 2) (Ici 0) t := by
  have := hf.cov t ht
  rwa [(stdV_score_meanHess (a t)).2, mul_one, ← sq] at this

/-- Remark 3.2: in dimension one, from `m₀ = 0` and `c₀ > 0`, the flow of the standard Gaussian
target is `(0, c_t)` with `c_t ≤ c₀ eᵗ` and `Δ(a_t) = (c_t - 1 - log c_t) / 2`. -/
theorem gaussian_gap_eq {a : ℝ → Param 1} (hf : IsFlow (stdV 1) a) {c₀ : ℝ} (hc : 0 < c₀)
    (h0 : a 0 = (0, c₀ • (1 : Mat 1))) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, a t = (0, c • (1 : Mat 1)) ∧ 0 < c ∧ c ≤ c₀ * Real.exp t ∧
      gap (stdV 1) (0, 1) (a t) = (c - 1 - Real.log c) / 2 := by
  have hm : (a t).1 = 0 := by
    have h1 := NormalAux.gronwall (f := fun s => ‖(a s).1‖ ^ 2) (φ := fun _ => 0) (φ' := fun _ => 0)
      (g := fun s => 2 * inner ℝ (a s).1 (act (a s).2 (a s).1))
      (fun s hs => (hf.mean s hs).norm_sq.congr_deriv (by
        rw [(stdV_score_meanHess (a s)).1, AffineAux.act_neg, inner_neg_right]; ring))
      (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs => by
        have := (SpectralAux.posSemidef_iff_inner (SpectralAux.transpose_eq
          (hf.posDef s hs.le).posSemidef)).1 (hf.posDef s hs.le).posSemidef (a s).1
        linarith) ht
    simp only [h0, norm_zero] at h1
    norm_num at h1
    exact h1
  have h1 := gaussian_flow_eigenvalue hf hc (v := EuclideanSpace.single 0 1)
    (by rw [h0]; simp [act]) ht
  have h2 : (a t).2 0 0 = c₀ * Real.exp t / (1 + c₀ * (Real.exp t - 1)) := by
    simpa [act] using congrArg (fun w : Vec 1 => w 0) h1
  have h3 : (a t).2 = (a t).2 0 0 • (1 : Mat 1) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  refine ⟨(a t).2 0 0, Prod.ext hm h3, (hf.posDef t ht).diag_pos, ?_, ?_⟩
  · rw [h2]
    have := mul_nonneg hc.le (sub_nonneg.2 (Real.one_le_exp ht))
    exact div_le_self (by positivity) (by linarith)
  · have h5 : objective (stdV 1) (0, 1) = 0 := by
      rw [stdV_objective (a := (0, 1)) Matrix.PosDef.one]; simp
    rw [gap, h5, stdV_objective (hf.posDef t ht), Matrix.det_fin_one, Matrix.trace_fin_one, hm]
    simp

/-- Remark 3.2: `T_glob(ε) ≥ log(1/c₀) - 1 - 2ε` for this target and initialization. -/
theorem gaussian_globalTime_ge {a : ℝ → Param 1} (hf : IsFlow (stdV 1) a) {c₀ ε : ℝ} (hc : 0 < c₀)
    (hc' : c₀ < 1) (h0 : a 0 = (0, c₀ • (1 : Mat 1))) (hε : 0 < ε) :
    Real.log (1 / c₀) - 1 - 2 * ε ≤ globalTime (stdV 1) (0, 1) a ε := by
  have hV : UniformCurvature (stdV 1) := by
    refine ⟨stdV_normalized.contDiff, 1, 1, one_pos, le_rfl, fun θ => ?_⟩
    simpa using stdV_normalized.bounds θ
  have h := (globalTime_isLeast hV stdV_optimal hf hε).1
  exact gaussian_time_lower hf hc hc' h0 h.1 h.2

end FisherRaoGVI
