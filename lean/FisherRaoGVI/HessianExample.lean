module

public import FisherRaoGVI.HessianSharp
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.FixedStepSharp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! # Proposition 5.2, sharpness: the potentials `V_ε` of Appendix C.2 -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-- The profile `ψ`: smooth, nondecreasing, zero on `(-∞, -1]` and one on `[1, ∞)`. -/
structure IsSmoothStep (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  mono : Monotone ψ
  zero : ∀ u, u ≤ -1 → ψ u = 0
  one : ∀ u, 1 ≤ u → ψ u = 1

/-- `v_ε''(x) = α + (β - α) ψ((x² - t) / ε)` with `α = (κ + 1) / (2κ)`, `β = (κ + 1) / 2`. -/
noncomputable def hessianSharpCurv (ψ : ℝ → ℝ) (κ ε t x : ℝ) : ℝ :=
  (κ + 1) / (2 * κ) + ((κ + 1) / 2 - (κ + 1) / (2 * κ)) * ψ ((x ^ 2 - t) / ε)

/-- `v_ε`: the double primitive of `v_ε''` with `v_ε(0) = v_ε'(0) = 0`. -/
noncomputable def hessianSharpProfile (ψ : ℝ → ℝ) (κ ε t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, ∫ r in (0 : ℝ)..s, hessianSharpCurv ψ κ ε t r

/-- `V_ε(x) = ∑ᵢ v_ε(xᵢ)` on `ℝᵈ`. -/
noncomputable def hessianSharpV (d : ℕ) (ψ : ℝ → ℝ) (κ ε t : ℝ) (x : Vec d) : ℝ :=
  ∑ i, hessianSharpProfile ψ κ ε t (x i)

namespace HessianExampleAux

open HessianSharpAux FixedStepSharpAux

theorem exists_smoothStep : ∃ ψ, IsSmoothStep ψ :=
  ⟨fun u => Real.smoothTransition ((u + 1) / 2),
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2),
    fun a b h => Real.smoothTransition.monotone (by linarith),
    fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun u hu => Real.smoothTransition.one_of_one_le (by linarith)⟩

theorem ae_ne (q : ℝ) : ∀ᵐ z ∂gaussianReal 0 1, z ^ 2 ≠ q := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have h : ({√q, -√q} : Set ℝ).Countable := Set.to_countable _
  filter_upwards [h.ae_notMem (gaussianReal 0 1)] with z hz hq
  refine hz ?_
  rw [← hq, Real.sqrt_sq_eq_abs]
  rcases abs_choice z with h | h <;> simp [h]

/-- The indicator of `{z² > q}`. -/
noncomputable def ind (q z : ℝ) : ℝ := if q < z ^ 2 then 1 else 0

theorem ind_meas (q : ℝ) : AEStronglyMeasurable (ind q) (gaussianReal 0 1) :=
  (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
    (by fun_prop)).aestronglyMeasurable

theorem ind_norm (q z : ℝ) : ‖ind q z‖ ≤ 1 := by unfold ind; split_ifs <;> simp

theorem ind_int (q : ℝ) : ∫ z, ind q z ∂gaussianReal 0 1 = (gaussianReal 0 1).real {z | q < z ^ 2} := by
  rw [← integral_indicator_one (measurableSet_lt (by fun_prop) (by fun_prop))]
  rfl

/-- The quantile `q > 0` with `P(Z² > q) = p`. -/
theorem exists_quantile {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ q : ℝ, 0 < q ∧ (gaussianReal 0 1).real {z | q < z ^ 2} = p := by
  have hcont : Continuous fun q => ∫ z, ind q z ∂gaussianReal 0 1 :=
    continuous_iff_continuousAt.2 fun q => continuousAt_of_dominated (bound := fun _ => 1)
      (.of_forall ind_meas) (.of_forall fun q => .of_forall (ind_norm q)) (integrable_const _) (by
        filter_upwards [ae_ne q] with z hz
        rcases lt_or_gt_of_ne hz with h | h
        · exact continuousAt_const.congr
            ((eventually_gt_nhds h).mono fun r hr => (if_neg hr.not_gt).symm)
        · exact continuousAt_const.congr ((eventually_lt_nhds h).mono fun r hr => (if_pos hr).symm))
  have htop : Tendsto (fun q => ∫ z, ind q z ∂gaussianReal 0 1) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1) (l := atTop)
      (F := ind) (f := fun _ => (0 : ℝ)) (fun _ => 1) (.of_forall ind_meas)
      (.of_forall fun q => .of_forall (ind_norm q)) (integrable_const _)
      (.of_forall fun z => tendsto_const_nhds.congr'
        ((eventually_ge_atTop (z ^ 2)).mono fun q hq => (if_neg hq.not_gt).symm))
    simpa using this
  have h0 (q : ℝ) (hq : q ≤ 0) : ∫ z, ind q z ∂gaussianReal 0 1 = 1 := by
    rw [integral_congr_ae (g := fun _ => 1)]
    · simp
    · filter_upwards [ae_ne 0] with z hz
      exact if_pos (hq.trans_lt (lt_of_le_of_ne (sq_nonneg z) hz.symm))
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hcont
    (htop.eventually (eventually_le_nhds hp)).exists ⟨0, by rw [h0 0 le_rfl]; exact hp1.le⟩
  refine ⟨q, ?_, by rw [← ind_int]; exact hq⟩
  by_contra h
  have := h0 q (not_lt.1 h)
  simp only at hq
  linarith

variable {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ)
include hψ

theorem step_nonneg (u : ℝ) : 0 ≤ ψ u := by
  rw [← hψ.zero (min u (-1)) (min_le_right _ _)]; exact hψ.mono (min_le_left _ _)

theorem step_le (u : ℝ) : ψ u ≤ 1 := by
  rw [← hψ.one (max u 1) (le_max_right _ _)]; exact hψ.mono (le_max_left _ _)

theorem step_norm (u : ℝ) : ‖ψ u‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (step_nonneg hψ u)]; exact step_le hψ u

theorem step_int (ε t : ℝ) : Integrable (fun z => ψ ((z ^ 2 - t) / ε)) (gaussianReal 0 1) := by
  have := hψ.smooth.continuous
  exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun z => step_norm hψ _)

theorem curv_int (κ ε t : ℝ) : ∫ z, hessianSharpCurv ψ κ ε t z ∂gaussianReal 0 1 =
    (κ + 1) / (2 * κ) + ((κ + 1) / 2 - (κ + 1) / (2 * κ)) *
      ∫ z, ψ ((z ^ 2 - t) / ε) ∂gaussianReal 0 1 := by
  unfold hessianSharpCurv
  rw [integral_add (integrable_const _) ((step_int hψ ε t).const_mul _), integral_const_mul]
  simp

theorem curv_contDiff (κ ε t : ℝ) : ContDiff ℝ ∞ (hessianSharpCurv ψ κ ε t) :=
  contDiff_const.add (contDiff_const.mul
    (hψ.smooth.comp (((contDiff_id.pow 2).sub contDiff_const).div_const ε)))

omit hψ in
theorem curv_even (κ ε t x : ℝ) : hessianSharpCurv ψ κ ε t (-x) = hessianSharpCurv ψ κ ε t x := by
  simp [hessianSharpCurv]

omit hψ in
theorem alpha_pos {κ : ℝ} (hκ : 1 < κ) : 0 < (κ + 1) / (2 * κ) ∧ (κ + 1) / (2 * κ) < 1 ∧
    0 < (κ + 1) / 2 - (κ + 1) / (2 * κ) ∧ κ * ((κ + 1) / (2 * κ)) = (κ + 1) / 2 := by
  have h0 : 0 < κ := by linarith
  have e : κ * ((κ + 1) / (2 * κ)) = (κ + 1) / 2 := by field_simp
  have h1 : 0 < (κ + 1) / (2 * κ) := by positivity
  refine ⟨h1, by rw [div_lt_one (by positivity)]; linarith, ?_, e⟩
  rw [← e]; nlinarith

theorem curv_bounds {κ : ℝ} (hκ : 1 < κ) (ε t x : ℝ) :
    (κ + 1) / (2 * κ) ≤ hessianSharpCurv ψ κ ε t x ∧ hessianSharpCurv ψ κ ε t x ≤ (κ + 1) / 2 := by
  obtain ⟨-, -, h, -⟩ := alpha_pos hκ
  unfold hessianSharpCurv
  constructor <;> nlinarith [step_nonneg hψ ((x ^ 2 - t) / ε), step_le hψ ((x ^ 2 - t) / ε)]

/-- `v_ε`, `v_ε'` and `v_ε''`. -/
theorem profile (κ ε t : ℝ) : ContDiff ℝ ∞ (hessianSharpProfile ψ κ ε t) ∧
    (∀ x, HasDerivAt (hessianSharpProfile ψ κ ε t) (∫ r in (0 : ℝ)..x, hessianSharpCurv ψ κ ε t r) x) ∧
    ∀ x, HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, hessianSharpCurv ψ κ ε t r)
      (hessianSharpCurv ψ κ ε t x) x := by
  have hc := curv_contDiff hψ κ ε t
  have h2 := hasDerivAt_prim hc.continuous
  have hc' := contDiff_prim hc h2
  have h1 := hasDerivAt_prim hc'.continuous
  exact ⟨contDiff_prim hc' h1, h1, h2⟩

omit hψ in
theorem prim_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    ∫ r in (0 : ℝ)..(-x), f r = -∫ r in (0 : ℝ)..x, f r := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  simp only [hf, neg_zero] at this
  rw [this, intervalIntegral.integral_symm]

omit hψ in
theorem prim_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (x : ℝ) :
    ∫ r in (0 : ℝ)..(-x), f r = ∫ r in (0 : ℝ)..x, f r := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  simp only [hf, neg_zero, intervalIntegral.integral_neg] at this
  rw [intervalIntegral.integral_symm, ← this, neg_neg]

omit hψ in
theorem gauss_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) : ∫ x, f x ∂gaussianReal 0 1 = 0 := by
  have h := (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gaussianReal 0 1) f
  have hm : (gaussianReal 0 1).map (MeasurableEquiv.neg ℝ) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [hm] at h
  simp only [MeasurableEquiv.neg_apply, hf, integral_neg] at h
  linarith

end HessianExampleAux

open HessianExampleAux HessianSharpAux FixedStepSharpAux

/-- `v_ε` is the smooth even function with `v_ε(0) = v_ε'(0) = 0` and the prescribed `v_ε''`. -/
theorem hessianSharpProfile_spec {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) (κ ε t : ℝ) :
    ContDiff ℝ ∞ (hessianSharpProfile ψ κ ε t) ∧ hessianSharpProfile ψ κ ε t 0 = 0 ∧
      deriv (hessianSharpProfile ψ κ ε t) 0 = 0 ∧
      (∀ x, hessianSharpProfile ψ κ ε t (-x) = hessianSharpProfile ψ κ ε t x) ∧
      ∀ x, iteratedDeriv 2 (hessianSharpProfile ψ κ ε t) x =
        (κ + 1) / (2 * κ) + ((κ + 1) / 2 - (κ + 1) / (2 * κ)) * ψ ((x ^ 2 - t) / ε) := by
  obtain ⟨h0, h1, h2⟩ := profile hψ κ ε t
  have hd : deriv (hessianSharpProfile ψ κ ε t) = _ := funext fun x => (h1 x).deriv
  refine ⟨h0, by simp [hessianSharpProfile], by simp [hd], prim_even (prim_odd (curv_even κ ε t)),
    fun x => ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (h2 x).deriv, hessianSharpCurv]

/-- The threshold `t_ε ∈ [q - ε, q + ε]` with `E[v_ε''(Z)] = 1` exists when `P(Z² > q) = 1 / (κ + 1)`. -/
theorem hessianSharp_threshold {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ q ε : ℝ} (hκ : 1 < κ)
    (hq : (gaussianReal 0 1).real {z | q < z ^ 2} = 1 / (κ + 1)) (hε : 0 < ε) :
    ∃ t ∈ Set.Icc (q - ε) (q + ε), ∫ z, hessianSharpCurv ψ κ ε t z ∂gaussianReal 0 1 = 1 := by
  have hψc := hψ.smooth.continuous
  have hi : Integrable (ind q) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (ind_meas q) (.of_forall (ind_norm q))
  have hcont : Continuous fun t => ∫ z, ψ ((z ^ 2 - t) / ε) ∂gaussianReal 0 1 :=
    continuous_of_dominated (bound := fun _ => 1) (fun t => (step_int hψ ε t).aestronglyMeasurable)
      (fun t => .of_forall fun z => step_norm hψ _) (integrable_const _)
      (.of_forall fun z => by fun_prop)
  have h1 : ∫ z, ψ ((z ^ 2 - (q + ε)) / ε) ∂gaussianReal 0 1 ≤ 1 / (κ + 1) := by
    rw [← hq, ← ind_int]
    refine integral_mono (step_int hψ ε _) hi fun z => ?_
    by_cases h : q < z ^ 2
    · simp only [ind, if_pos h]; exact step_le hψ _
    · simp only [ind, if_neg h]
      exact (hψ.zero _ (by rw [div_le_iff₀ hε]; linarith)).le
  have h2 : 1 / (κ + 1) ≤ ∫ z, ψ ((z ^ 2 - (q - ε)) / ε) ∂gaussianReal 0 1 := by
    rw [← hq, ← ind_int]
    refine integral_mono hi (step_int hψ ε _) fun z => ?_
    by_cases h : q < z ^ 2
    · simp only [ind, if_pos h]
      exact (hψ.one _ (by rw [le_div_iff₀ hε]; linarith)).ge
    · simp only [ind, if_neg h]; exact step_nonneg hψ _
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by linarith : q - ε ≤ q + ε) hcont.continuousOn ⟨h1, h2⟩
  refine ⟨t, ht, ?_⟩
  simp only at he
  have : 0 < κ := by linarith
  rw [curv_int hψ, he]
  field_simp
  ring

/-- The potential `V_ε` for any admissible `t = t_ε`: smooth, even, `α I ≼ ∇²V_ε ≼ β I` with
`β / α = κ`, `a⋆ = (0, I)` and `κ_I = κ_⋆ = κ_aff = κ`. -/
theorem hessianSharpV_spec (d : ℕ) [NeZero d] {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ ε t : ℝ}
    (hκ : 1 < κ) (hε : 0 < ε) (ht : ε ≤ t)
    (h1 : ∫ z, hessianSharpCurv ψ κ ε t z ∂gaussianReal 0 1 = 1) :
    ContDiff ℝ ∞ (hessianSharpV d ψ κ ε t) ∧
      (∀ x, hessianSharpV d ψ κ ε t (-x) = hessianSharpV d ψ κ ε t x) ∧
      CurvatureBounds (hessianSharpV d ψ κ ε t) 1 ((κ + 1) / (2 * κ)) ((κ + 1) / 2) ∧
      UniformCurvature (hessianSharpV d ψ κ ε t) ∧ IsOptimal (hessianSharpV d ψ κ ε t) (0, 1) ∧
      kappaRel (hessianSharpV d ψ κ ε t) 1 = κ ∧ kappaAff (hessianSharpV d ψ κ ε t) = κ := by
  obtain ⟨hv, hv1, hv2⟩ := profile hψ κ ε t
  obtain ⟨a0, a1, a2, a3⟩ := alpha_pos hκ
  have hV : hessianSharpV d ψ κ ε t = sep d (hessianSharpProfile ψ κ ε t) := rfl
  have hw := (curv_contDiff hψ κ ε t).continuous
  have hN : Normalized (sep d (hessianSharpProfile ψ κ ε t)) ((κ + 1) / (2 * κ)) ((κ + 1) / 2) := by
    refine ⟨by exact_mod_cast contDiff_infty.1 (sep_contDiff hv) 2, a0, by linarith, fun θ => ?_⟩
    rw [sep_hess hv1 hv2, smul_one_le_diagonal, diagonal_le_smul_one]
    exact ⟨fun i => (curv_bounds hψ hκ ε t _).1, fun i => (curv_bounds hψ hκ ε t _).2⟩
  have hB : CurvatureBounds (sep d (hessianSharpProfile ψ κ ε t)) 1 ((κ + 1) / (2 * κ)) ((κ + 1) / 2) :=
    fun θ => by simpa using hN.bounds θ
  have hU : UniformCurvature (sep d (hessianSharpProfile ψ κ ε t)) :=
    ⟨hN.contDiff, _, _, hN.pos, hN.le, hB⟩
  have hconst (c : ℝ) : hess (sep d (hessianSharpProfile ψ κ ε t)) (WithLp.toLp 2 fun _ => c) =
      hessianSharpCurv ψ κ ε t c • 1 := by
    rw [sep_hess hv1 hv2, Matrix.smul_one_eq_diagonal]
  have hK : kappaAff (sep d (hessianSharpProfile ψ κ ε t)) = κ := by
    rw [kappaAff_eq hN hU (x := WithLp.toLp 2 fun _ => 0) (y := WithLp.toLp 2 fun _ => 1 + t + ε),
      div_eq_iff a0.ne', a3]
    · rw [hconst, hessianSharpCurv, hψ.zero _ (by rw [div_le_iff₀ hε]; linarith), mul_zero, add_zero]
    · rw [hconst, hessianSharpCurv, hψ.one _ (by rw [le_div_iff₀ hε]; nlinarith), mul_one,
        add_sub_cancel]
  rw [hV]
  refine ⟨sep_contDiff hv, fun x => ?_, hB, hU, isOptimal_zero_one hN a1.le
    (sep_score hv1 hv2 (gauss_odd (prim_odd (curv_even κ ε t)))) (sep_meanHess hv1 hv2 hw h1), ?_, hK⟩
  · exact Finset.sum_congr rfl fun i _ => (hessianSharpProfile_spec hψ κ ε t).2.2.2.1 (x i)
  · refine le_antisymm ?_ (hK.symm.le.trans (kappaAff_le hU Matrix.PosDef.one))
    obtain ⟨-, h3, h4⟩ := curvature_rel hU (Matrix.PosDef.one (n := Fin d))
    obtain ⟨g1, g2, -⟩ := KappaAux.extremes hU (Matrix.PosDef.one (n := Fin d))
    rw [kappaRel, div_le_iff₀ h3]
    refine (g2.2 fun θ => (hB θ).2).trans ?_
    rw [← a3]
    exact mul_le_mul_of_nonneg_left (g1.2 fun θ => (hB θ).1) (by linarith)

/-- `Ψ(a⋆) → d (κ - 1)² / (4κ)` as `ε ↓ 0`, for any admissible choice of `t_ε`. -/
theorem hessianSharpV_tendsto (d : ℕ) {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ q : ℝ} (hκ : 1 < κ)
    (hq0 : 0 < q) (hq : (gaussianReal 0 1).real {z | q < z ^ 2} = 1 / (κ + 1)) {t : ℝ → ℝ}
    (ht : ∀ ε, 0 < ε → ε < q / 3 → t ε ∈ Set.Icc (q - ε) (q + ε) ∧
      ∫ z, hessianSharpCurv ψ κ ε (t ε) z ∂gaussianReal 0 1 = 1) :
    Tendsto (fun ε => hessVar (hessianSharpV d ψ κ ε (t ε)) (0, 1)) (𝓝[>] 0)
      (𝓝 (d * (κ - 1) ^ 2 / (4 * κ))) := by
  obtain ⟨a0, a1, a2, a3⟩ := alpha_pos hκ
  have hκ0 : 0 < κ := by linarith
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < δ := Ioo_mem_nhdsGT hδ
  have hb (ε z : ℝ) : ‖(hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2‖ ≤ (κ + 1) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := curv_bounds hψ hκ ε (t ε) z
    exact sq_le_sq' (by linarith) (by linarith)
  have hm (ε : ℝ) : AEStronglyMeasurable (fun z => (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2)
      (gaussianReal 0 1) := by
    have := (curv_contDiff hψ κ ε (t ε)).continuous
    fun_prop
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1) (l := 𝓝[>] 0)
    (F := fun ε z => (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2)
    (f := fun z => ((κ + 1) / (2 * κ) - 1) ^ 2 +
      (((κ + 1) / 2 - 1) ^ 2 - ((κ + 1) / (2 * κ) - 1) ^ 2) * ind q z)
    (fun _ => (κ + 1) ^ 2) (.of_forall hm) (.of_forall fun ε => .of_forall (hb ε)) (integrable_const _)
    (by
      filter_upwards [ae_ne q] with z hz
      have hz' : 0 < |z ^ 2 - q| := abs_pos.2 (sub_ne_zero.2 hz)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall _ (by positivity : 0 < q / 3), hsmall _ (by positivity : 0 < |z ^ 2 - q| / 2)]
        with ε h1 h2
      obtain ⟨⟨t1, t2⟩, -⟩ := ht ε h1.1 h1.2
      rcases lt_or_gt_of_ne hz with h | h
      · rw [abs_of_neg (by linarith)] at h2
        rw [hessianSharpCurv, hψ.zero _ (by rw [div_le_iff₀ h1.1]; linarith), ind, if_neg h.not_gt]
        ring
      · rw [abs_of_pos (by linarith)] at h2
        rw [hessianSharpCurv, hψ.one _ (by rw [le_div_iff₀ h1.1]; linarith), ind, if_pos h]
        ring)
  have hi : Integrable (ind q) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (ind_meas q) (.of_forall (ind_norm q))
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, ind_int, hq] at hlim
  have e : (d : ℝ) * (κ - 1) ^ 2 / (4 * κ) = d * (∫ _z, ((κ + 1) / (2 * κ) - 1) ^ 2 ∂gaussianReal 0 1 +
      (((κ + 1) / 2 - 1) ^ 2 - ((κ + 1) / (2 * κ) - 1) ^ 2) * (1 / (κ + 1))) := by
    simp only [integral_const, probReal_univ, one_smul]
    field_simp
    ring
  rw [e]
  refine (hlim.const_mul (d : ℝ)).congr' ?_
  filter_upwards [hsmall _ (by positivity : 0 < q / 3)] with ε h1
  obtain ⟨hv, hv1, hv2⟩ := profile hψ κ ε (t ε)
  exact (sep_hessVar hv1 hv2 (curv_contDiff hψ κ ε (t ε)).continuous (ht ε h1.1 h1.2).2
    ((integrable_const _).mono' (hm ε) (.of_forall (hb ε)))).symm

/-- Proposition 5.2, sharpness, in the construction of the paper: for every `d ≥ 1`, `κ > 1` and
profile `ψ` there are `q > 0` with `P(Z² > q) = 1 / (κ + 1)` and thresholds `t_ε ∈ [q - ε, q + ε]` with
`E[v_ε''(Z)] = 1` such that the smooth strongly convex `V_ε`, `0 < ε < q / 3`, have `a⋆ = (0, I)` and
`κ_aff = κ`, and `Ψ(a⋆) → d (κ - 1)² / (4κ)` as `ε ↓ 0`. -/
theorem hessianSharpV_sharp (d : ℕ) [NeZero d] {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ : ℝ} (hκ : 1 < κ) :
    ∃ q : ℝ, 0 < q ∧ (gaussianReal 0 1).real {z | q < z ^ 2} = 1 / (κ + 1) ∧ ∃ t : ℝ → ℝ,
      (∀ ε, 0 < ε → ε < q / 3 → t ε ∈ Set.Icc (q - ε) (q + ε) ∧
        ∫ z, hessianSharpCurv ψ κ ε (t ε) z ∂gaussianReal 0 1 = 1 ∧
        ContDiff ℝ ∞ (hessianSharpV d ψ κ ε (t ε)) ∧ UniformCurvature (hessianSharpV d ψ κ ε (t ε)) ∧
        IsOptimal (hessianSharpV d ψ κ ε (t ε)) (0, 1) ∧ kappaAff (hessianSharpV d ψ κ ε (t ε)) = κ) ∧
      Tendsto (fun ε => hessVar (hessianSharpV d ψ κ ε (t ε)) (0, 1)) (𝓝[>] 0)
        (𝓝 (d * (κ - 1) ^ 2 / (4 * κ))) := by
  obtain ⟨q, hq0, hq⟩ := exists_quantile (p := 1 / (κ + 1)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  choose! t ht using fun ε (hε : 0 < ε) => hessianSharp_threshold hψ hκ hq hε
  refine ⟨q, hq0, hq, t, fun ε h1 h2 => ?_, hessianSharpV_tendsto d hψ hκ hq0 hq fun ε h1 _ => ht ε h1⟩
  obtain ⟨h3, -, -, h4, h5, -, h6⟩ :=
    hessianSharpV_spec d hψ hκ h1 (by linarith [(ht ε h1).1.1]) (ht ε h1).2
  exact ⟨(ht ε h1).1, (ht ε h1).2, h3, h4, h5, h6⟩

end FisherRaoGVI
