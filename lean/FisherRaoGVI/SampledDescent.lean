module

public import FisherRaoGVI.Sampling
public import FisherRaoGVI.Retraction
public import FisherRaoGVI.Covariance
public import FisherRaoGVI.KL
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Lemma C.2: stochastic descent -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ} {α β τ : ℝ}

namespace SampledDescentAux
open scoped Matrix.Norms.L2Operator in
theorem continuousOn_sqrt : ContinuousOn (CFC.sqrt : Mat d → Mat d) {A | 0 ≤ A} :=
  CFC.continuousOn_sqrt

open scoped Matrix.Norms.L2Operator in
theorem continuous_exp : Continuous (NormedSpace.exp : Mat d → Mat d) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  exact NormedSpace.exp_continuous

theorem continuous_act {X : Type*} [TopologicalSpace X] {S : X → Mat d} {z : X → Vec d}
    (hS : Continuous S) (hz : Continuous z) : Continuous fun x => act (S x) (z x) := by
  have : (fun x => act (S x) (z x)) = fun x => WithLp.toLp 2 ((S x).mulVec (z x).ofLp) := rfl
  rw [this]
  exact (PiLp.continuous_toLp 2 _).comp (hS.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hz))

/-- The energy is measurable along a continuous family of parameters. -/
theorem energy_measurable (h : Normalized V α β) {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {m : X → Vec d} {C : X → Mat d} (hm : Continuous m)
    (hC : Continuous C) (hp : ∀ x, (C x).PosDef) :
    StronglyMeasurable fun x => energy V (m x, C x) := by
  have hS : Continuous fun x => CFC.sqrt (C x) :=
    continuousOn_sqrt.comp_continuous hC fun x => (hp x).posSemidef.nonneg
  have he : ∀ x, ∫ θ, V θ ∂law (m x, C x) = ∫ z, V (m x + act (CFC.sqrt (C x)) z) ∂stdG d := by
    intro x
    have e : CFC.sqrt (C x) * (CFC.sqrt (C x))ᵀ = C x := by
      rw [(posDef_isSymm (sqrt_posDef (hp x))).eq, sqrt_mul_sqrt (hp x)]
    conv_lhs => rw [← e, law_factor]
    exact integral_map (by exact (continuous_const.add
      (continuous_act continuous_const continuous_id)).aemeasurable)
      h.contDiff.continuous.aestronglyMeasurable
  simp only [energy, he]
  refine StronglyMeasurable.sub ?_ ?_
  · refine StronglyMeasurable.integral_prod_right (f := fun x z => V (m x + act (CFC.sqrt (C x)) z)) ?_
    exact (h.contDiff.continuous.comp ((hm.comp continuous_fst).add
      (continuous_act (hS.comp continuous_fst) continuous_snd))).stronglyMeasurable
  · exact ((hC.matrix_det.measurable.log).div_const 2).stronglyMeasurable

theorem scoreHat_continuous (h : Normalized V α β) (e : Estimator) (a : Param d) :
    Continuous fun ξ : Fin B → Vec d => scoreHat e V a ξ := by
  have hg : Continuous (gradient V) := h.gradient_lipschitz.continuous
  have hs : Continuous (samplePt a) :=
    continuous_const.add (continuous_act continuous_const continuous_id)
  have ht : Continuous (scoreTerm e V a) := by
    cases e
    · exact hg.comp hs
    · exact (hg.comp hs).sub (continuous_act continuous_const continuous_id)
  exact ((continuous_finsetSum _ fun j _ => ht.comp (continuous_apply j)).const_smul (B : ℝ)⁻¹).neg

theorem hessHat_continuous (h : Normalized V α β) (a : Param d) :
    Continuous fun ξ : Fin B → Vec d => hessHat V a ξ := by
  have hs : Continuous (samplePt a) :=
    continuous_const.add (continuous_act continuous_const continuous_id)
  have ht : Continuous (hess V) := continuous_matrix fun i j => h.hess_entry_continuous i j
  exact (continuous_finsetSum _ fun j _ => (ht.comp hs).comp (continuous_apply j)).const_smul (B : ℝ)⁻¹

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

theorem frobSq_add (X Y : Mat d) :
    frobSq (X + Y) = frobSq X + 2 * (Xᵀ * Y).trace + frobSq Y := by
  have : (Xᵀ * Y).trace = ∑ i, ∑ j, X i j * Y i j := by
    rw [Finset.sum_comm]; rfl
  rw [this]
  simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem frobSq_smul (c : ℝ) (X : Mat d) : frobSq (c • X) = c ^ 2 * frobSq X := by
  simp only [frobSq, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_pow]

theorem act_mul (M N : Mat d) (v : Vec d) : act (M * N) v = act M (act N v) := by
  rw [act, map_mul]; rfl

theorem act_one (v : Vec d) : act 1 v = v := by rw [act, map_one]; rfl

theorem act_add_right (M : Mat d) (u v : Vec d) : act M (u + v) = act M u + act M v :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℝ) M) u v

theorem act_smul_right (M : Mat d) (c : ℝ) (v : Vec d) : act M (c • v) = c • act M v :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ) M) c v

theorem act_inv_act {C : Mat d} (hC : C.PosDef) (g : Vec d) : act C⁻¹ (act C g) = g := by
  rw [← act_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit), act_one]

/-- `⟪τ C g, C⁻¹ (τ C g)⟫ = τ² ⟪g, C g⟫`. -/
theorem inner_step {C : Mat d} (hC : C.PosDef) (τ : ℝ) (g : Vec d) :
    inner ℝ (τ • act C g) (act C⁻¹ (τ • act C g)) = τ ^ 2 * inner ℝ g (act C g) := by
  rw [act_smul_right, act_inv_act hC, inner_smul_left, inner_smul_right, real_inner_comm]
  simp only [conj_trivial]; ring

theorem inner_nonneg {C : Mat d} (hC : C.PosDef) (g : Vec d) : 0 ≤ inner ℝ g (act C g) := by
  have := (smul_one_le_iff (posDef_isSymm hC) (c := 0)).1
    (by rw [zero_smul]; exact hC.posSemidef.nonneg) g
  simpa using this

theorem inner_act_symm {C : Mat d} (hC : C.IsSymm) (u v : Vec d) :
    inner ℝ u (act C v) = inner ℝ v (act C u) := by
  have e : ∀ x y : Vec d, inner ℝ x (act C y) = ∑ i, ∑ j, x i * (C i j * y j) := by
    intro x y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change act C y i * x i = _
    change (∑ j, C i j * y j) * x i = _
    rw [mul_comm, Finset.mul_sum]
  rw [e, e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hC.apply i j]; ring

theorem quad_add {C : Mat d} (hC : C.IsSymm) (g δ : Vec d) :
    inner ℝ (g + δ) (act C (g + δ)) =
      inner ℝ g (act C g) + 2 * inner ℝ g (act C δ) + inner ℝ δ (act C δ) := by
  rw [act_add_right, inner_add_left, inner_add_right, inner_add_right, inner_act_symm hC δ g]
  ring

/-- The sampling error in the metric norm. -/
theorem metricSq_diff {a : Param d} (ha : a.2.PosDef) (g g' : Vec d) (H H' : Mat d) :
    metricSq a (gradOf a g' H' - gradOf a g H).1 (gradOf a g' H' - gradOf a g H).2 =
      inner ℝ (g' - g) (act a.2 (g' - g)) +
        frobSq (CFC.sqrt a.2 * (H' - H) * CFC.sqrt a.2) / 2 := by
  have e1 : (gradOf a g' H' - gradOf a g H).1 = (-1 : ℝ) • act a.2 (g' - g) := by
    change -act a.2 g' - -act a.2 g = _
    rw [sub_eq_add_neg g' g, act_add_right, ← neg_one_smul ℝ g, act_smul_right]
    module
  have e2 : (gradOf a g' H' - gradOf a g H).2 = a.2 * (H' - H) * a.2 := by
    change a.2 * H' * a.2 - a.2 - (a.2 * H * a.2 - a.2) = _
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [metricSq, e1, e2, inner_step ha]
  have hRu : IsUnit (CFC.sqrt a.2).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef ha).isUnit
  have e3 : (CFC.sqrt a.2)⁻¹ * (a.2 * (H' - H) * a.2) * (CFC.sqrt a.2)⁻¹ =
      CFC.sqrt a.2 * (H' - H) * CFC.sqrt a.2 := by
    have e : a.2 * (H' - H) * a.2 =
        CFC.sqrt a.2 * (CFC.sqrt a.2 * (H' - H) * CFC.sqrt a.2) * CFC.sqrt a.2 := by
      conv_lhs => rw [← sqrt_mul_sqrt ha]
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc (CFC.sqrt a.2), Matrix.nonsing_inv_mul_cancel_left _ _ hRu,
      Matrix.mul_nonsing_inv_cancel_right _ _ hRu]
  rw [e3]; ring

theorem isSymm_of_bound {H : Mat d} {c : ℝ} (hH : c • (1 : Mat d) ≤ H) : H.IsSymm := by
  have h1 : (H - c • (1 : Mat d)).IsSymm := by
    have := (Matrix.le_iff.1 hH).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 : (c • (1 : Mat d)).IsSymm := by simp [Matrix.IsSymm]
  simpa using h1.add h2

/-- `M̂ = C^{1/2} Ĥ C^{1/2}` diagonalized, with eigenvalues in `[0, κ]`. -/
theorem diag_M (hα : 0 < α) (hαβ : α ≤ β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) {H : Mat d} (hH : α • (1 : Mat d) ≤ H ∧ H ≤ β • (1 : Mat d)) :
    ∃ (U : Mat d) (μ : Fin d → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      CFC.sqrt a.2 * H * CFC.sqrt a.2 = dg U μ ∧ (∀ i, 0 ≤ μ i) ∧ ∀ i, μ i ≤ β / α := by
  have hR : (CFC.sqrt a.2)ᵀ = CFC.sqrt a.2 := (posDef_isSymm (sqrt_posDef ha)).eq
  have hs : (CFC.sqrt a.2 * H * CFC.sqrt a.2).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hR,
      (isSymm_of_bound hH.1).eq, Matrix.mul_assoc]
  have hH0 : 0 ≤ H := le_trans
    (by rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.PosSemidef.one.smul hα.le) hH.1
  obtain ⟨U, μ, h1, h2, h3⟩ := exists_diag hs
  have hb := conj_sqrt_bounds ha hC hH0 hH.2 (hα.le.trans hαβ)
  rw [h3, ← zero_smul ℝ (1 : Mat d), smul_one_le_diag_iff h1 h2, diag_le_smul_one_iff h1 h2,
    ← div_eq_mul_inv] at hb
  exact ⟨U, μ, h1, h2, h3, hb⟩

/-- `C₊ = R diag(r) R` in the eigenbasis of `M`. -/
theorem breg_cov {a : Param d} (ha : a.2.PosDef) {U : Mat d} {μ : Fin d → ℝ} {g : Vec d}
    {H : Mat d} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (hτ : 0 < τ)
    (hM : CFC.sqrt a.2 * H * CFC.sqrt a.2 = dg U μ) (hμ : ∀ i, 0 ≤ μ i) :
    (bregStep τ g H a).2 =
      CFC.sqrt a.2 * dg U (fun i => (1 + τ) / (1 + τ * μ i)) * CFC.sqrt a.2 := by
  set R := CFC.sqrt a.2 with hRdef
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef ha).isUnit
  have r1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
  have r2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRu
  have hC : a.2⁻¹ = R⁻¹ * R⁻¹ := by rw [← sqrt_mul_sqrt ha, Matrix.mul_inv_rev]
  have hinv : (a.2⁻¹ + τ • H)⁻¹ = R * dg U (fun i => 1 / (1 + τ * μ i)) * R := by
    refine Matrix.inv_eq_left_inv ?_
    have e1 : R * (a.2⁻¹ + τ • H) * R = dg U fun i => 1 + τ * μ i := by
      rw [Matrix.mul_add, Matrix.add_mul, hC, Matrix.mul_smul, Matrix.smul_mul, hM, dg_smul,
        show R * (R⁻¹ * R⁻¹) * R = (R * R⁻¹) * (R⁻¹ * R) by simp only [Matrix.mul_assoc], r1, r2,
        Matrix.one_mul, ← dg_one h1, eq_comm, ← sub_eq_iff_eq_add, dg_sub]
      congr 1; ext i; ring
    have e2 : dg U (fun i => 1 / (1 + τ * μ i)) * dg U (fun i => 1 + τ * μ i) = 1 := by
      rw [dg_mul h2, ← dg_one h1]
      congr 1; ext i
      have : 0 < 1 + τ * μ i := by have := hμ i; positivity
      field_simp
    calc _ = R * (dg U (fun i => 1 / (1 + τ * μ i)) * (R * (a.2⁻¹ + τ • H) * R)) * R⁻¹ := by
          simp only [Matrix.mul_assoc, r1, Matrix.mul_one]
      _ = 1 := by rw [e1, e2, Matrix.mul_one, r1]
  change (1 + τ) • (a.2⁻¹ + τ • H)⁻¹ = _
  rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, dg_smul]
  simp only [mul_one_div]

/-- What both updates have in common: `W` is close to `τ (1 - M̂)`, with remainder size `s`. -/
structure GoodW (τ κ s : ℝ) (M' W : Mat d) : Prop where
  symm : W.IsSymm
  lower : (-1 : ℝ) • (1 : Mat d) ≤ W
  upper : W ≤ (1 : ℝ) • (1 : Mat d)
  frob : frobSq W ≤ τ ^ 2 * frobSq (1 - M')
  rem : frobSq (W - τ • (1 - M')) ≤ s ^ 2 * frobSq (1 - M')

theorem abs_one_sub_le {κ x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ κ) (hκ : 1 ≤ κ) : |1 - x| ≤ κ :=
  abs_le.2 ⟨by linarith, by linarith⟩

theorem riem_good (hα : 0 < α) (hαβ : α ≤ β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹) {H : Mat d}
    (hH : α • (1 : Mat d) ≤ H ∧ H ≤ β • (1 : Mat d)) :
    GoodW τ (β / α) 0 (CFC.sqrt a.2 * H * CFC.sqrt a.2)
      (τ • (1 - CFC.sqrt a.2 * H * CFC.sqrt a.2)) := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_M hα hαβ ha hC hH
  have hκ : 1 ≤ β / α := (one_le_div hα).2 hαβ
  have hτκ : τ * (β / α) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hτ' (one_pos.trans_le hκ).le
    rwa [inv_mul_cancel₀ (one_pos.trans_le hκ).ne'] at this
  have hw : ∀ i, |τ * (1 - μ i)| ≤ 1 := fun i => by
    rw [abs_mul, abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_left (abs_one_sub_le (h4 i) (h5 i) hκ) hτ.le).trans hτκ
  have e : τ • (1 - dg U μ) = dg U fun i => τ * (1 - μ i) := by
    rw [← dg_one h1, dg_sub, dg_smul]
  rw [h3]
  refine ⟨e ▸ dg_isSymm _ _, ?_, ?_, (frobSq_smul _ _).le, ?_⟩
  · rw [e]; exact (smul_one_le_diag_iff h1 h2).2 fun i => (abs_le.1 (hw i)).1
  · rw [e]; exact (diag_le_smul_one_iff h1 h2).2 fun i => (abs_le.1 (hw i)).2
  · rw [sub_self]; simp [frobSq]

theorem breg_good (hα : 0 < α) (hαβ : α ≤ β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹) {H : Mat d}
    (hH : α • (1 : Mat d) ≤ H ∧ H ≤ β • (1 : Mat d)) (g : Vec d) :
    ∃ W : Mat d, bregStep τ g H a = retr a (τ • act a.2 g) W ∧
      GoodW τ (β / α) (β / α * τ ^ 2) (CFC.sqrt a.2 * H * CFC.sqrt a.2) W := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := diag_M hα hαβ ha hC hH
  have hκ : 1 ≤ β / α := (one_le_div hα).2 hαβ
  have hτκ : τ * (β / α) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hτ' (one_pos.trans_le hκ).le
    rwa [inv_mul_cancel₀ (one_pos.trans_le hκ).ne'] at this
  have hb := fun i => Scalar.log_ratio_bound hτ (h4 i) (h5 i) hκ
  have hw : ∀ i, |Real.log ((1 + τ) / (1 + τ * μ i))| ≤ 1 := fun i =>
    ((hb i).trans (mul_le_mul_of_nonneg_left (abs_one_sub_le (h4 i) (h5 i) hκ) hτ.le)).trans hτκ
  have hr : ∀ i, 0 < (1 + τ) / (1 + τ * μ i) := fun i => by have := h4 i; positivity
  have e : τ • (1 - dg U μ) = dg U fun i => τ * (1 - μ i) := by
    rw [← dg_one h1, dg_sub, dg_smul]
  have e' : (1 : Mat d) - dg U μ = dg U fun i => 1 - μ i := by rw [← dg_one h1, dg_sub]
  refine ⟨dg U fun i => Real.log ((1 + τ) / (1 + τ * μ i)), ?_, dg_isSymm _ _, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext rfl ?_
    rw [breg_cov ha h1 h2 hτ h3 h4, retr, exp_diag h1]
    simp only [Real.exp_log (hr _)]
  · exact (smul_one_le_diag_iff h1 h2).2 fun i => (abs_le.1 (hw i)).1
  · exact (diag_le_smul_one_iff h1 h2).2 fun i => (abs_le.1 (hw i)).2
  · rw [h3, e', frobSq_diag h2, frobSq_diag h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, ← sq_abs, ← sq_abs (τ * _), abs_mul, abs_of_pos hτ]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
  · rw [h3, e, e', dg_sub, frobSq_diag h2, frobSq_diag h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : 0 ≤ β / α * τ ^ 2 := by positivity
    rw [← mul_pow, ← sq_abs, ← sq_abs (_ * (1 - μ i)), abs_mul, abs_of_nonneg hs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (Scalar.log_ratio_remainder hτ (h4 i) (h5 i) hκ) 2

/-- The descent estimate for one realization, before taking expectations. With `s = 0` the
remainder terms vanish. -/
theorem pointwise (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef)
    (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) {s : ℝ} (hs : 0 ≤ s) (g' : Vec d) (H' : Mat d) {W : Mat d}
    (hW : GoodW τ (β / α) s (CFC.sqrt a.2 * H' * CFC.sqrt a.2) W) :
    energy V (retr a (τ • act a.2 g') W) ≤ energy V a
      - τ * (1 - β / α * τ) * inner ℝ (score V a) (act a.2 (score V a))
      - (τ * (1 / 2 - β / α * τ / 2) - s / 2) *
        frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
      + β / α * τ ^ 2 * metricSq a
        (gradOf a g' H' - gradOf a (score V a) (meanHess V a)).1
        (gradOf a g' H' - gradOf a (score V a) (meanHess V a)).2
      + s / 4 * frobSq (CFC.sqrt a.2 * (H' - meanHess V a) * CFC.sqrt a.2)
      + (2 * (β / α) * τ ^ 2 - τ) * inner ℝ (score V a) (act a.2 (g' - score V a))
      + (τ / 2 - β / α * τ ^ 2 - s / 2) *
        ((1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) *
          (CFC.sqrt a.2 * (H' - meanHess V a) * CFC.sqrt a.2)).trace := by
  have hκ : 1 ≤ β * α⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div h.pos).2 h.le
  have key := retraction_upper h ha hC hκ (τ • act a.2 g') hW.symm hW.lower hW.upper
  rw [← div_eq_mul_inv] at key hκ
  rw [inner_step ha, slope, inner_smul_right] at key
  rw [metricSq_diff ha]
  have hfr := hW.frob
  have hrem := hW.rem
  set g := score V a
  set R := CFC.sqrt a.2
  set M := R * meanHess V a * R with hMdef
  have hR : Rᵀ = R := (posDef_isSymm (sqrt_posDef ha)).eq
  have hAt : (1 - M)ᵀ = 1 - M := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hMdef, Matrix.transpose_mul,
      Matrix.transpose_mul, hR, (meanHess_isSymm h a).eq, Matrix.mul_assoc]
  set D := R * (H' - meanHess V a) * R with hD
  set A := 1 - M with hA
  have e1 : 1 - R * H' * R = A + (-1 : ℝ) • D := by
    rw [hA, hMdef, hD, Matrix.mul_sub, Matrix.sub_mul, neg_one_smul]; abel
  rw [e1] at hfr hrem
  set E := W - τ • (A + (-1 : ℝ) • D) with hE
  have e2 : W = τ • (A + (-1 : ℝ) • D) + E := by rw [hE]; abel
  have e3 : ((M - 1) * W).trace = -τ * frobSq A + τ * (A * D).trace - (A * E).trace := by
    have : M - 1 = -A := by rw [hA]; abel
    rw [this, e2, frobSq_eq_trace, hAt]
    simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  have e4 : frobSq (A + (-1 : ℝ) • D) = frobSq A - 2 * (A * D).trace + frobSq D := by
    rw [frobSq_add, frobSq_smul, hAt, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have e5 : -(A * E).trace ≤ s / 2 * (frobSq A + frobSq (A + (-1 : ℝ) • D)) := by
    rcases hs.eq_or_lt with rfl | hs
    · have hE0 : frobSq E = 0 := le_antisymm (by simpa using hrem) (frobSq_nonneg E)
      have : E = 0 := by
        ext i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg (E i j)).1 hE0 i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (E i j)).1 h1 j
          (Finset.mem_univ j)
        simpa using h2
      simp [this]
    · have h1 := frobSq_nonneg (s • A + E)
      rw [frobSq_add, frobSq_smul, Matrix.transpose_smul, hAt, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul] at h1
      refine le_of_mul_le_mul_left (a := 2 * s) ?_ (by positivity)
      linarith
  have e6 := quad_add (posDef_isSymm ha) g (g' - g)
  rw [add_sub_cancel] at e6
  have e7 : inner ℝ g (act a.2 g') = inner ℝ g (act a.2 g) + inner ℝ g (act a.2 (g' - g)) := by
    rw [← inner_add_right, ← act_add_right, add_sub_cancel]
  rw [e3, e6, e7] at key
  rw [e4] at hfr e5
  have hfr' := mul_le_mul_of_nonneg_left hfr (one_pos.trans_le hκ).le
  linarith

theorem curvature (h : Normalized V α β) : CurvatureBounds V 1 α β := by
  intro θ; rw [inv_one]; exact h.bounds θ

theorem uniform (h : Normalized V α β) : UniformCurvature V :=
  ⟨h.contDiff, α, β, h.pos, h.le, curvature h⟩

instance : IsProbabilityMeasure (batch d B) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ => stdG d))

theorem score_lin (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B)
    (e : Estimator) (v : Vec d) :
    Integrable (fun ξ : Fin B → Vec d => inner ℝ v (act a.2 (scoreHat e V a ξ - score V a)))
        (batch d B) ∧
      ∫ ξ : Fin B → Vec d, inner ℝ v (act a.2 (scoreHat e V a ξ - score V a)) ∂batch d B = 0 := by
  obtain ⟨h1, h2⟩ := scoreHat_unbiased (uniform h) ha hB e
  have h3 : Integrable (fun ξ : Fin B → Vec d => scoreHat e V a ξ - score V a) (batch d B) :=
    h1.sub (integrable_const _)
  let L : Vec d →L[ℝ] ℝ := (innerSL ℝ v).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) a.2)
  refine ⟨L.integrable_comp h3, ?_⟩
  refine (L.integral_comp_comm h3).trans ?_
  rw [integral_sub h1 (integrable_const _), h2, integral_const, probReal_univ, one_smul, sub_self,
    map_zero]

theorem hess_lin (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B)
    (A R : Mat d) :
    Integrable (fun ξ : Fin B → Vec d => (A * (R * (hessHat V a ξ - meanHess V a) * R)).trace)
        (batch d B) ∧
      ∫ ξ : Fin B → Vec d, (A * (R * (hessHat V a ξ - meanHess V a) * R)).trace ∂batch d B = 0 := by
  have e : ∀ X : Mat d, (A * (R * X * R)).trace = ∑ i, ∑ j, (R * A * R) i j * X j i := by
    intro X
    have : (A * (R * X * R)).trace = ((R * A * R) * X).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [this]; rfl
  have h1 : ∀ i j, Integrable (fun ξ : Fin B → Vec d =>
      (R * A * R) i j * (hessHat V a ξ - meanHess V a) j i) (batch d B) := fun i j =>
    ((hessHat_unbiased (uniform h) ha hB j i).1.sub (integrable_const _)).const_mul _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨h2, h3⟩ := hessHat_unbiased (uniform h) ha hB j i
  rw [integral_const_mul]
  simp only [Matrix.sub_apply]
  rw [integral_sub h2 (integrable_const _), h3, integral_const, probReal_univ, one_smul, sub_self,
    mul_zero]

theorem frob_int (h : Normalized V α β) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B) :
    Integrable (fun ξ : Fin B → Vec d =>
        frobSq (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2)) (batch d B) ∧
      ∫ ξ : Fin B → Vec d,
        frobSq (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2) ∂batch d B =
        hessVar V a / B := by
  constructor
  · have h1 := (samplingVar_integrable (B := B) (uniform h) ha .plain).const_mul 2
    have hc : Continuous fun ξ : Fin B → Vec d =>
        frobSq (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2) := by
      have hc1 : Continuous fun ξ : Fin B → Vec d =>
          CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2 :=
        (continuous_const.matrix_mul ((hessHat_continuous h a).sub continuous_const)).matrix_mul
          continuous_const
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hc1.matrix_elem i j).pow 2
    refine integrable_of_le_of_le (g₁ := 0) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => frobSq_nonneg _)
      (Filter.Eventually.of_forall fun ξ => ?_) (integrable_zero _ _ _) h1
    dsimp only
    rw [metricSq_diff ha]
    have := inner_nonneg ha (scoreHat .plain V a ξ - score V a)
    linarith
  · have h1 := covariance_variance (B := B) (uniform h) ha hB
    rw [integral_div] at h1
    have hB' : (B : ℝ) ≠ 0 := by positivity
    field_simp at h1 ⊢
    linarith

theorem expect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f F₁ F₂ F₃ F₄ : Ω → ℝ} {l K c₁ c₂ c₃ c₄ : ℝ} (hm : AEStronglyMeasurable f μ)
    (hlo : ∀ x, l ≤ f x) (i₁ : Integrable F₁ μ) (i₂ : Integrable F₂ μ) (i₃ : Integrable F₃ μ)
    (i₄ : Integrable F₄ μ) (j₃ : ∫ x, F₃ x ∂μ = 0) (j₄ : ∫ x, F₄ x ∂μ = 0)
    (hle : ∀ x, f x ≤ K + c₁ * F₁ x + c₂ * F₂ x + c₃ * F₃ x + c₄ * F₄ x) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ K + c₁ * ∫ x, F₁ x ∂μ + c₂ * ∫ x, F₂ x ∂μ := by
  have k₁ := (integrable_const (μ := μ) K).fun_add (i₁.const_mul c₁)
  have k₂ := k₁.fun_add (i₂.const_mul c₂)
  have k₃ := k₂.fun_add (i₃.const_mul c₃)
  have k₄ := k₃.fun_add (i₄.const_mul c₄)
  have hint : Integrable f μ := integrable_of_le_of_le hm (Filter.Eventually.of_forall hlo)
    (Filter.Eventually.of_forall hle) (integrable_const l) k₄
  refine ⟨hint, (integral_mono hint k₄ hle).trans (le_of_eq ?_)⟩
  rw [integral_add k₃ (i₄.const_mul _), integral_add k₂ (i₃.const_mul _),
    integral_add k₁ (i₂.const_mul _), integral_add (integrable_const _) (i₁.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, j₃, j₄,
    integral_const, probReal_univ, one_smul, mul_zero, mul_zero, add_zero, add_zero]

/-- Taking expectations in `pointwise`. -/
theorem integrate (h : Normalized V α β) (opt : Param d) {a : Param d}
    (ha : a.2.PosDef) (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hB : 0 < B) (e : Estimator)
    {s : ℝ} (hs : 0 ≤ s) {S : (Fin B → Vec d) → Param d} {W : (Fin B → Vec d) → Mat d}
    (hS : ∀ ξ, S ξ = retr a (τ • act a.2 (scoreHat e V a ξ)) (W ξ))
    (hW : ∀ ξ, GoodW τ (β / α) s (CFC.sqrt a.2 * hessHat V a ξ * CFC.sqrt a.2) (W ξ))
    (hcont : Continuous fun ξ => (S ξ).2) :
    Integrable (fun ξ => gap V opt (S ξ)) (batch d B) ∧
      ∫ ξ, gap V opt (S ξ) ∂batch d B ≤ gap V opt a
        - τ * (1 - β / α * τ) * inner ℝ (score V a) (act a.2 (score V a))
        - (τ * (1 / 2 - β / α * τ / 2) - s / 2) *
          frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
        + β / α * τ ^ 2 * samplingVar e V B a + s / 4 * (hessVar V a / B) := by
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hp : ∀ ξ, (S ξ).2.PosDef := fun ξ => by rw [hS]; exact retr_posDef ha _ (hW ξ).symm
  have hgap : ∀ ξ, gap V opt (S ξ) = energy V (S ξ) + c - objective V opt := fun ξ => by
    rw [gap, hc _ (hp ξ)]
  have hgapa : gap V opt a = energy V a + c - objective V opt := by rw [gap, hc _ ha]
  have hS1 : Continuous fun ξ => (S ξ).1 := by
    have : (fun ξ => (S ξ).1) = fun ξ => a.1 + τ • act a.2 (scoreHat e V a ξ) := by
      ext1 ξ; rw [hS]; rfl
    rw [this]
    exact continuous_const.add
      ((continuous_act continuous_const (scoreHat_continuous h e a)).const_smul τ)
  have hm : AEStronglyMeasurable (fun ξ => gap V opt (S ξ)) (batch d B) := by
    simp only [hgap]
    exact (((energy_measurable h hS1 hcont hp).add stronglyMeasurable_const).sub
      stronglyMeasurable_const).aestronglyMeasurable
  have i1 := samplingVar_integrable (B := B) (uniform h) ha e
  obtain ⟨i2, j2⟩ := frob_int (B := B) h ha hB
  obtain ⟨i3, j3⟩ := score_lin (B := B) h ha hB e (score V a)
  obtain ⟨i4, j4⟩ := hess_lin (B := B) h ha hB
    (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) (CFC.sqrt a.2)
  have hup := fun ξ => pointwise h ha hC hs (scoreHat e V a ξ) (hessHat V a ξ) (hW ξ)
  have := expect (l := -objective V opt) (K := gap V opt a
        - τ * (1 - β / α * τ) * inner ℝ (score V a) (act a.2 (score V a))
        - (τ * (1 / 2 - β / α * τ / 2) - s / 2) *
          frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2))
    (c₁ := β / α * τ ^ 2) (c₂ := s / 4) (c₃ := 2 * (β / α) * τ ^ 2 - τ)
    (c₄ := τ / 2 - β / α * τ ^ 2 - s / 2) hm
    (fun ξ => by
      have : 0 ≤ objective V (S ξ) := ENNReal.toReal_nonneg
      simp only [gap]; linarith)
    i1 i2 i3 i4 j3 j4 fun ξ => by
      have h1 := hup ξ
      rw [← hS] at h1
      rw [hgap, hgapa]
      linarith
  rwa [j2] at this

theorem hessHat_bd (h : Normalized V α β) (hB : 0 < B) (a : Param d) (ξ : Fin B → Vec d) :
    α • (1 : Mat d) ≤ hessHat V a ξ ∧ hessHat V a ξ ≤ β • (1 : Mat d) := by
  have := hessHat_bounds (curvature h) hB a ξ
  rwa [inv_one] at this

end SampledDescentAux

open SampledDescentAux

/-- Lemma C.2 for the Riemannian update. -/
theorem sampled_riem_descent (h : Normalized V α β) (opt : Param d) {a : Param d}
    (ha : a.2.PosDef) (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹)
    (hB : 0 < B) (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d =>
        gap V opt (riemStep τ (scoreHat e V a ξ) (hessHat V a ξ) a)) (batch d B) ∧
      ∫ ξ : Fin B → Vec d,
        gap V opt (riemStep τ (scoreHat e V a ξ) (hessHat V a ξ) a) ∂batch d B ≤
        gap V opt a - τ * (1 - β / α * τ) * gradNormSq V a
          + β / α * τ ^ 2 * samplingVar e V B a := by
  have hc : Continuous fun ξ : Fin B → Vec d =>
      (riemStep τ (scoreHat e V a ξ) (hessHat V a ξ) a).2 :=
    (continuous_const.matrix_mul (continuous_exp.comp ((continuous_const.sub
      ((continuous_const.matrix_mul (hessHat_continuous h a)).matrix_mul
        continuous_const)).const_smul τ))).matrix_mul continuous_const
  obtain ⟨h1, h2⟩ := integrate h opt ha hC hB e le_rfl (fun _ => rfl)
    (fun ξ => riem_good h.pos h.le ha hC hτ hτ' (hessHat_bd h hB a ξ)) hc
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [gradNormSq]; ring

/-- Lemma C.2 for the Bregman update. -/
theorem sampled_breg_descent (h : Normalized V α β) (opt : Param d) {a : Param d}
    (ha : a.2.PosDef) (hC : a.2 ≤ α⁻¹ • (1 : Mat d)) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹)
    (hB : 0 < B) (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d =>
        gap V opt (bregStep τ (scoreHat e V a ξ) (hessHat V a ξ) a)) (batch d B) ∧
      ∫ ξ : Fin B → Vec d,
        gap V opt (bregStep τ (scoreHat e V a ξ) (hessHat V a ξ) a) ∂batch d B ≤
        gap V opt a - τ * (1 - β / α * τ) * inner ℝ (score V a) (act a.2 (score V a))
          - τ * (1 / 2 - β / α * τ) * frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
          + β / α * τ ^ 2 * (samplingVar e V B a + hessVar V a / (4 * B)) := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  choose W hW₁ hW₂ using fun ξ : Fin B → Vec d =>
    breg_good hα h.le ha hC hτ hτ' (hessHat_bd h hB a ξ) (scoreHat e V a ξ)
  have hc : Continuous fun ξ : Fin B → Vec d =>
      (bregStep τ (scoreHat e V a ξ) (hessHat V a ξ) a).2 := by
    have hP : Continuous fun ξ : Fin B → Vec d => a.2⁻¹ + τ • hessHat V a ξ :=
      continuous_const.add ((hessHat_continuous h a).const_smul τ)
    refine Continuous.const_smul (continuous_iff_continuousAt.2 fun ξ => ?_) (1 + τ)
    have hH0 : (hessHat V a ξ).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (le_trans
      (by rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.PosSemidef.one.smul hα.le)
      (hessHat_bd h hB a ξ).1)
    have hdet : (a.2⁻¹ + τ • hessHat V a ξ).det ≠ 0 :=
      (ha.inv.add_posSemidef (hH0.smul hτ.le)).det_pos.ne'
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) hP.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  obtain ⟨h1, h2⟩ := integrate h opt ha hC hB e (s := β / α * τ ^ 2) (by positivity) hW₁ hW₂ hc
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  ring

end FisherRaoGVI
