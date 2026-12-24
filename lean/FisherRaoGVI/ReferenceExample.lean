module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.BrascampLieb
public import FisherRaoGVI.ConditionNumbers
public import FisherRaoGVI.HessianExample
public import FisherRaoGVI.HessianSharp
public import FisherRaoGVI.FixedStepSharp
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.Main
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.SamplingExamples
public import FisherRaoGVI.TargetCovariance
public import Mathlib.Tactic

/-! # Section 2.4: the reference covariances may differ and give different condition numbers

On `ℝ²` take `V(θ) = v₁(θ₁) + v₂(θ₂)` with even `v₁`, `v₂`, `E[vᵢ''(Z)] = 1` and
`α ≤ vᵢ'' ≤ β = κ α`, where `v₁''` equals `α` near the origin and `β` far from it, and `v₂''`
does the opposite. Then `C⋆ = I` and `κ_⋆ = κ`, but the inverse Hessian at the mode is
`diag(1/α, 1/β)`, whose condition number is `κ²`. The target covariance is diagonal with entries
strictly between `1/β` and `1/α`, so it differs from the latter and `κ_π < κ²`.

On `ℝ` take `V(x) = x²/2 + √(1 + x²)`. Then `(V''(0))⁻¹ = 1/2`, `C⋆` and `Σ_π` are pairwise
different. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-- `V(θ) = v₁(θ₁) + v₂(θ₂)`, with the profiles of Appendix C.2 for `κ` and for `κ⁻¹`:
`v₁'' = α + (β - α) ψ((x² - t₁)/ε₁)` and `v₂'' = β - (β - α) ψ((x² - t₂)/ε₂)`, where
`α = (κ + 1)/(2κ)` and `β = (κ + 1)/2`. -/
noncomputable def referenceV (ψ : ℝ → ℝ) (κ : ℝ) (ε t : Fin 2 → ℝ) (θ : Vec 2) : ℝ :=
  ∑ i, hessianSharpProfile ψ (![κ, κ⁻¹] i) (ε i) (t i) (θ i)

namespace ReferenceExampleAux

open HessianSharpAux HessianExampleAux

section Separable

variable {d : ℕ} {v v' w : Fin d → ℝ → ℝ}

theorem sum_hasFDerivAt (hv : ∀ i x, HasDerivAt (v i) (v' i x) x) (θ : Vec d) :
    HasFDerivAt (fun θ : Vec d => ∑ i, v i (θ i))
      (∑ i, v' i (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)) θ :=
  HasFDerivAt.fun_sum fun i _ =>
    (hv i (θ i)).comp_hasFDerivAt θ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem sum_gradient (hv : ∀ i x, HasDerivAt (v i) (v' i x) x) (θ : Vec d) (i : Fin d) :
    gradient (fun θ : Vec d => ∑ i, v i (θ i)) θ i = v' i (θ i) := by
  rw [TaylorAux.gradient_entry, (sum_hasFDerivAt hv θ).fderiv]
  simp

theorem sum_hess (hv : ∀ i x, HasDerivAt (v i) (v' i x) x)
    (hv' : ∀ i x, HasDerivAt (v' i) (w i x) x) (θ : Vec d) :
    hess (fun θ : Vec d => ∑ i, v i (θ i)) θ = Matrix.diagonal fun i => w i (θ i) := by
  have h1 := funext fun θ => (sum_hasFDerivAt hv θ).fderiv
  have h2 : HasFDerivAt (fun θ : Vec d => ∑ i, v' i (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ))
      (∑ i, (w i (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)) θ :=
    HasFDerivAt.fun_sum fun i _ => ((hv' i (θ i)).comp_hasFDerivAt θ
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const _
  ext i j
  rw [hess, Matrix.of_apply, h1, h2.fderiv, Matrix.diagonal_apply]
  simp

theorem sum_score (hv : ∀ i x, HasDerivAt (v i) (v' i x) x)
    (hv' : ∀ i x, HasDerivAt (v' i) (w i x) x) (h0 : ∀ i, ∫ x, v' i x ∂gaussianReal 0 1 = 0) :
    score (fun θ : Vec d => ∑ i, v i (θ i)) (0, 1) = 0 := by
  rw [score, law_zero_one, neg_eq_zero]
  by_cases h : Integrable (gradient fun θ : Vec d => ∑ i, v i (θ i)) (stdG d)
  · ext i
    refine ((EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).integral_comp_comm h).symm.trans ?_
    simp only [PiLp.proj_apply, sum_gradient hv]
    rw [integral_coord (v' i) (continuous_iff_continuousAt.2 fun x =>
      (hv' i x).continuousAt).aestronglyMeasurable, h0]
    rfl
  · exact integral_undef h

theorem sum_meanHess (hv : ∀ i x, HasDerivAt (v i) (v' i x) x)
    (hv' : ∀ i x, HasDerivAt (v' i) (w i x) x) (hw : ∀ i, Continuous (w i))
    (h1 : ∀ i, ∫ x, w i x ∂gaussianReal 0 1 = 1) :
    meanHess (fun θ : Vec d => ∑ i, v i (θ i)) (0, 1) = 1 := by
  ext i j
  simp only [meanHess, Matrix.of_apply, law_zero_one, sum_hess hv hv', Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs
  · rw [integral_coord (w i) (hw i).aestronglyMeasurable, h1]
  · simp

end Separable

theorem diagonal_le_iff {d : ℕ} {u w : Fin d → ℝ} :
    Matrix.diagonal u ≤ Matrix.diagonal w ↔ ∀ i, u i ≤ w i := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  simp only [sub_nonneg]

theorem diagonal_inv {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, p i ≠ 0) :
    (Matrix.diagonal p)⁻¹ = Matrix.diagonal fun i => (p i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (hp i))

/-- The threshold with `E[v''(Z)] = 1`, for every `κ > 0`. -/
theorem exists_threshold {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε t : ℝ, 0 < ε ∧ ε ≤ t ∧ ∫ z, hessianSharpCurv ψ κ ε t z ∂gaussianReal 0 1 = 1 := by
  have hψc := hψ.smooth.continuous
  obtain ⟨q, hq0, hq⟩ := exists_quantile (p := 1 / (κ + 1)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  obtain ⟨ε, hε, hεq⟩ : ∃ ε, 0 < ε ∧ 2 * ε = q := ⟨q / 2, by linarith, by ring⟩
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
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by linarith : q - ε ≤ q + ε) hcont.continuousOn
    ⟨h1, h2⟩
  refine ⟨ε, t, hε, by linarith [ht.1], ?_⟩
  simp only at he
  rw [curv_int hψ, he]
  field_simp
  ring

/-- The relative constants of a separable potential on `ℝ²` whose second derivatives range over
`[α, β]` and attain both ends, for a diagonal reference `diag(p)⁻¹`. -/
theorem kappaRel_diagonal {V : Vec 2 → ℝ} {w : Fin 2 → ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hH : ∀ θ, hess V θ = Matrix.diagonal fun i => w i (θ i))
    (hw : ∀ i x, α ≤ w i x ∧ w i x ≤ β) (ha : ∀ i, ∃ x, w i x = α) (hb : ∀ i, ∃ x, w i x = β)
    {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    kappaRel V (Matrix.diagonal p)⁻¹ = β / α * (max (p 0) (p 1) / min (p 0) (p 1)) := by
  have hP : ((Matrix.diagonal p)⁻¹)⁻¹ = Matrix.diagonal p :=
    Matrix.nonsing_inv_nonsing_inv _ (by
      rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ => hp i).ne'.isUnit)
  have hθ : ∀ (x : ℝ) (i : Fin 2), (WithLp.toLp 2 fun _ => x : Vec 2) i = x := fun _ _ => rfl
  have hM : 0 < max (p 0) (p 1) := (hp 0).trans_le (le_max_left _ _)
  have hm : 0 < min (p 0) (p 1) := lt_min (hp 0) (hp 1)
  have hpM : ∀ i, p i ≤ max (p 0) (p 1) := Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
  have hpm : ∀ i, min (p 0) (p 1) ≤ p i := Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
  have hβ : 0 < β := hα.trans_le ((hw 0 0).1.trans (hw 0 0).2)
  have key : ∀ (c : ℝ) θ, (c • Matrix.diagonal p ≤ hess V θ ↔ ∀ i, c * p i ≤ w i (θ i)) ∧
      (hess V θ ≤ c • Matrix.diagonal p ↔ ∀ i, w i (θ i) ≤ c * p i) := fun c θ => by
    rw [hH, ← Matrix.diagonal_smul, diagonal_le_iff, diagonal_le_iff]; exact ⟨Iff.rfl, Iff.rfl⟩
  have h1 : alphaRel V (Matrix.diagonal p)⁻¹ = α / max (p 0) (p 1) := by
    rw [alphaRel, hP]
    refine IsGreatest.csSup_eq ⟨fun θ => (key _ θ).1.2 fun i => le_trans ?_ (hw i _).1,
      fun c hc => ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      exact mul_le_mul_of_nonneg_left (hpM i) hα.le
    · obtain ⟨i, hi⟩ : ∃ i, max (p 0) (p 1) = p i := by
        rcases max_choice (p 0) (p 1) with h | h <;> exact ⟨_, h⟩
      obtain ⟨x, hx⟩ := ha i
      have h := (key c (WithLp.toLp 2 fun _ => x)).1.1 (hc _) i
      rw [hθ, hx] at h
      rwa [hi, le_div_iff₀ (hp i)]
  have h2 : betaRel V (Matrix.diagonal p)⁻¹ = β / min (p 0) (p 1) := by
    rw [betaRel, hP]
    refine IsLeast.csInf_eq ⟨fun θ => (key _ θ).2.2 fun i => (hw i _).2.trans ?_, fun c hc => ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (hpm i) hβ.le
    · obtain ⟨i, hi⟩ : ∃ i, min (p 0) (p 1) = p i := by
        rcases min_choice (p 0) (p 1) with h | h <;> exact ⟨_, h⟩
      obtain ⟨x, hx⟩ := hb i
      have h := (key c (WithLp.toLp 2 fun _ => x)).2.1 (hc _) i
      rw [hθ, hx] at h
      rwa [hi, div_le_iff₀ (hp i)]
  rw [kappaRel, h1, h2, div_div_div_eq, div_mul_div_comm, mul_comm (min _ _)]

/-- `v''` equals `(κ + 1)/(2κ)` at the origin, `(κ + 1)/2` far from it, and lies in between. -/
theorem curv_values {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) (κ : ℝ) {ε t : ℝ} (hε : 0 < ε)
    (ht : ε ≤ t) : hessianSharpCurv ψ κ ε t 0 = (κ + 1) / (2 * κ) ∧
      hessianSharpCurv ψ κ ε t (1 + t + ε) = (κ + 1) / 2 ∧
      ∀ x, hessianSharpCurv ψ κ ε t x ∈ Set.uIcc ((κ + 1) / (2 * κ)) ((κ + 1) / 2) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [hessianSharpCurv, hψ.zero _ (by rw [div_le_iff₀ hε]; linarith), mul_zero, add_zero]
  · rw [hessianSharpCurv, hψ.one _ (by rw [le_div_iff₀ hε]; nlinarith), mul_one, add_sub_cancel]
  · have h0 := step_nonneg hψ ((x ^ 2 - t) / ε)
    have h1 := step_le hψ ((x ^ 2 - t) / ε)
    rw [hessianSharpCurv, Set.mem_uIcc]
    rcases le_total ((κ + 1) / (2 * κ)) ((κ + 1) / 2) with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith

/-- The potential `referenceV` with admissible thresholds. -/
theorem referenceV_spec {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ : ℝ} (hκ : 1 < κ) {ε t : Fin 2 → ℝ}
    (hε : ∀ i, 0 < ε i) (ht : ∀ i, ε i ≤ t i)
    (h1 : ∀ i, ∫ z, hessianSharpCurv ψ (![κ, κ⁻¹] i) (ε i) (t i) z ∂gaussianReal 0 1 = 1) :
    ContDiff ℝ ∞ (referenceV ψ κ ε t) ∧
      Normalized (referenceV ψ κ ε t) ((κ + 1) / (2 * κ)) ((κ + 1) / 2) ∧
      IsOptimal (referenceV ψ κ ε t) (0, 1) ∧ IsMode (referenceV ψ κ ε t) 0 ∧
      hess (referenceV ψ κ ε t) 0 = Matrix.diagonal ![(κ + 1) / (2 * κ), (κ + 1) / 2] ∧
      ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) → kappaRel (referenceV ψ κ ε t) (Matrix.diagonal p)⁻¹ =
        κ * (max (p 0) (p 1) / min (p 0) (p 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := alpha_pos hκ
  have hκ0 : 0 < κ := by linarith
  have e1 : (κ⁻¹ + 1) / (2 * κ⁻¹) = (κ + 1) / 2 := by field_simp; ring
  have e2 : (κ⁻¹ + 1) / 2 = (κ + 1) / (2 * κ) := by field_simp; ring
  have hv := fun i => profile hψ (![κ, κ⁻¹] i) (ε i) (t i)
  have hc := fun i => curv_values hψ (![κ, κ⁻¹] i) (hε i) (ht i)
  have hH := sum_hess (fun i => (hv i).2.1) (fun i => (hv i).2.2)
  have hw : ∀ i x, (κ + 1) / (2 * κ) ≤ hessianSharpCurv ψ (![κ, κ⁻¹] i) (ε i) (t i) x ∧
      hessianSharpCurv ψ (![κ, κ⁻¹] i) (ε i) (t i) x ≤ (κ + 1) / 2 := by
    refine Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩
    · have := (hc 0).2.2 x
      rwa [Matrix.cons_val_zero, Set.uIcc_of_le (by linarith)] at this
    · have := (hc 1).2.2 x
      rwa [Matrix.cons_val_one, Matrix.cons_val_zero, e1, e2, Set.uIcc_of_ge (by linarith)] at this
  have hC : ContDiff ℝ ∞ (referenceV ψ κ ε t) :=
    ContDiff.sum fun i _ => (hv i).1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hN : Normalized (referenceV ψ κ ε t) ((κ + 1) / (2 * κ)) ((κ + 1) / 2) := by
    refine ⟨by exact_mod_cast contDiff_infty.1 hC 2, a0, by linarith, fun θ => ?_⟩
    rw [show hess (referenceV ψ κ ε t) θ = _ from hH θ, smul_one_le_diagonal, diagonal_le_smul_one]
    exact ⟨fun i => (hw i _).1, fun i => (hw i _).2⟩
  have hg : gradient (referenceV ψ κ ε t) 0 = 0 := by
    ext i
    refine (sum_gradient (fun i => (hv i).2.1) 0 i).trans ?_
    simp
  refine ⟨hC, hN, isOptimal_zero_one hN a1.le
    (sum_score (fun i => (hv i).2.1) (fun i => (hv i).2.2)
      fun i => gauss_odd (prim_odd (curv_even _ _ _)))
    (sum_meanHess (fun i => (hv i).2.1) (fun i => (hv i).2.2)
      (fun i => (curv_contDiff hψ _ _ _).continuous) h1), ?_, ?_, fun p hp => ?_⟩
  · refine (ConditionNumbersAux.isMode_iff_le (ConditionNumbersAux.uniformCurvature_of hN)).2
      fun y => ?_
    have := hN.taylor_lower 0 y
    rw [hg, inner_zero_left] at this
    nlinarith [sq_nonneg ‖y - 0‖]
  · refine (hH 0).trans (congrArg _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · exact (hc 0).1
    · exact (hc 1).1.trans e1
  · rw [kappaRel_diagonal (V := referenceV ψ κ ε t) a0 hH hw
      (Fin.forall_fin_two.2 ⟨⟨_, (hc 0).1⟩, ⟨_, (hc 1).2.1.trans e2⟩⟩)
      (Fin.forall_fin_two.2 ⟨⟨_, (hc 0).2.1⟩, ⟨_, (hc 1).1.trans e1⟩⟩) hp, ← a3,
      mul_div_cancel_right₀ _ a0.ne']

/-! ### The target covariance -/

section Covariance

open BrascampLiebAux

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

theorem lip_coord (i : Fin d) :
    Lip (fun θ : Vec d => θ i) fun _ => (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ) :=
  ⟨fun _ => (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt, continuous_const, _,
    fun _ => le_rfl⟩

/-- Integration by parts: `E_π[θᵢ ∂ᵢV] = 1`. -/
theorem stein_target (h : Normalized V α β) (i : Fin d) :
    Integrable (fun θ => θ i * gradient V θ i) (target V) ∧
      ∫ θ, θ i * gradient V θ i ∂target V = 1 := by
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  simp only [TaylorAux.gradient_entry]
  exact ⟨integrable_target h ((lip_coord i).quad_mul ((pot_of h).lip _)),
    (TargetCovarianceAux.ibp h (lip_coord i) _).trans (by simp)⟩

/-- `α ‖θ‖² ≤ ⟨∇V(θ), θ⟩ ≤ β ‖θ‖²` when `∇V(0) = 0`. -/
theorem inner_gradient_bounds (h : Normalized V α β) (hg : gradient V 0 = 0) (θ : Vec d) :
    α * ‖θ‖ ^ 2 ≤ inner ℝ (gradient V θ) θ ∧ inner ℝ (gradient V θ) θ ≤ β * ‖θ‖ ^ 2 := by
  have h1 := h.taylor_lower 0 θ
  have h2 := h.taylor_lower θ 0
  have h3 := h.taylor_upper 0 θ
  have h4 := h.taylor_upper θ 0
  simp only [hg, inner_zero_left, sub_zero, zero_sub, inner_neg_right, norm_neg] at h1 h2 h3 h4
  constructor <;> linarith

/-- A continuous nonnegative function that is not identically zero has positive mean. -/
theorem integral_target_pos (h : Normalized V α β) {f : Vec d → ℝ} (hf : Continuous f)
    (hi : Integrable f (target V)) (h0 : ∀ θ, 0 ≤ f θ) (h1 : ∃ θ, f θ ≠ 0) :
    0 < ∫ θ, f θ ∂target V := by
  refine (integral_nonneg h0).lt_of_ne fun h2 => ?_
  have h3 := (integral_eq_zero_iff_of_nonneg h0 hi).1 h2.symm
  have h4 := (Continuous.ae_eq_iff_eq (volume : Measure (Vec d)) hf continuous_const).1
    (ConditionNumbersAux.volume_ac_target (ConditionNumbersAux.uniformCurvature_of h) h3)
  obtain ⟨θ, hθ⟩ := h1
  exact hθ (congrFun h4 θ)

/-- For an even potential the target variances are second moments. -/
theorem targetCov_even (h : Normalized V α β) (i : Fin d) (he : ∀ θ, V (-θ) = V θ) :
    targetCov V i i = ∫ θ, θ i ^ 2 ∂target V := by
  have h0 : ∫ θ, θ i ∂target V = 0 := by
    rw [integral_target h, div_eq_zero_iff]
    left
    have := integral_neg_eq_self (fun θ : Vec d => θ i * Real.exp (-V θ)) volume
    simp only [he, PiLp.neg_apply, neg_mul, integral_neg] at this
    linarith
  rw [targetCov, Matrix.of_apply, covariance]
  simp only [h0, sub_zero, sq]

/-- If `f` has the sign of the log density ratio `Λ = log(π_V / π_G)`, then
`E_{π_G} f < E_{π_V} f`. -/
theorem integral_lt_of_logRatio {G : Vec d → ℝ} {α' β' : ℝ} (h : Normalized V α β)
    (h' : Normalized G α' β') {f Λ : Vec d → ℝ} (hf : Quad f)
    (hΛ : ∀ θ, Λ θ = (-V θ - Real.log (∫ x, Real.exp (-V x))) -
      (-G θ - Real.log (∫ x, Real.exp (-G x))))
    (h0 : ∀ θ, 0 ≤ f θ * Λ θ) (h1 : ∃ θ, f θ * Λ θ ≠ 0) :
    ∫ θ, f θ ∂target G < ∫ θ, f θ ∂target V := by
  have hZ : 0 < ∫ θ, Real.exp (-V θ) := integral_exp_pos (KLAux.integrable_exp_neg h)
  have hZ' : 0 < ∫ θ, Real.exp (-G θ) := integral_exp_pos (KLAux.integrable_exp_neg h')
  have hc := h.contDiff.continuous
  have hc' := h'.contDiff.continuous
  have i1 := ((pot_of h).integrable volume hf).div_const (∫ θ, Real.exp (-V θ))
  have i2 := ((pot_of h').integrable volume hf).div_const (∫ θ, Real.exp (-G θ))
  rw [← sub_pos, integral_target h, integral_target h', ← integral_div, ← integral_div,
    ← integral_sub i1 i2]
  have e : ∀ θ, f θ * Real.exp (-V θ) / (∫ x, Real.exp (-V x)) -
      f θ * Real.exp (-G θ) / (∫ x, Real.exp (-G x)) =
      f θ * (Real.exp (-V θ - Real.log (∫ x, Real.exp (-V x))) -
        Real.exp (-G θ - Real.log (∫ x, Real.exp (-G x)))) := fun θ => by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hZ, Real.exp_log hZ']; ring
  have key : ∀ θ, 0 ≤ f θ * (Real.exp (-V θ - Real.log (∫ x, Real.exp (-V x))) -
        Real.exp (-G θ - Real.log (∫ x, Real.exp (-G x)))) ∧ (f θ * Λ θ ≠ 0 →
      f θ * (Real.exp (-V θ - Real.log (∫ x, Real.exp (-V x))) -
        Real.exp (-G θ - Real.log (∫ x, Real.exp (-G x)))) ≠ 0) := fun θ => by
    have h2 := h0 θ
    rw [hΛ] at h2 ⊢
    rcases lt_trichotomy (-V θ - Real.log (∫ x, Real.exp (-V x)))
      (-G θ - Real.log (∫ x, Real.exp (-G x))) with h3 | h3 | h3
    · have h4 := sub_neg.2 (Real.exp_lt_exp.2 h3)
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left h2 (sub_neg.2 h3)) h4.le,
        fun h5 => mul_ne_zero (left_ne_zero_of_mul h5) h4.ne⟩
    · simp [h3]
    · have h4 := sub_pos.2 (Real.exp_lt_exp.2 h3)
      exact ⟨mul_nonneg (nonneg_of_mul_nonneg_left h2 (sub_pos.2 h3)) h4.le,
        fun h5 => mul_ne_zero (left_ne_zero_of_mul h5) h4.ne'⟩
  obtain ⟨θ, hθ⟩ := h1
  have hfc := hf.cont
  exact integral_pos_of_integrable_nonneg_nonzero (x := θ)
    (by fun_prop) (i1.sub i2) (fun θ => (key θ).1.trans_eq (e θ).symm)
    (fun h2 => (key θ).2 hθ ((e θ).symm.trans h2))

/-- Strict bounds on a target variance when `∇V` is strictly between `α θ` and `β θ` somewhere. -/
theorem variance_bounds (h : Normalized V α β) (i : Fin d)
    (he : ∀ θ, V (-θ) = V θ)
    (hb : ∀ θ, α * θ i ^ 2 ≤ θ i * gradient V θ i ∧ θ i * gradient V θ i ≤ β * θ i ^ 2)
    (hn : ∀ c : ℝ, ∃ θ, θ i * gradient V θ i ≠ c * θ i ^ 2) :
    β⁻¹ < targetCov V i i ∧ targetCov V i i < α⁻¹ := by
  have hU := ConditionNumbersAux.uniformCurvature_of h
  have hgc : Continuous fun θ => gradient V θ i := (h.gradient_entry_contDiff i).continuous
  have hpc : Continuous fun θ : Vec d => θ i := by fun_prop
  have hs := targetCov_even h i he
  have hsi : Integrable (fun θ : Vec d => θ i ^ 2) (target V) :=
    (ConditionNumbersAux.memLp_target hU i).integrable_sq
  obtain ⟨hi, h1⟩ := stein_target h i
  have hα := h.pos
  have hβ := hα.trans_le h.le
  have h2 : 0 < ∫ θ, (θ i * gradient V θ i - α * θ i ^ 2) ∂target V :=
    integral_target_pos h ((hpc.mul hgc).sub (continuous_const.mul (hpc.pow 2)))
      (hi.sub (hsi.const_mul α)) (fun θ => sub_nonneg.2 (hb θ).1)
      ((hn α).imp fun θ => sub_ne_zero.2)
  have h3 : 0 < ∫ θ, (β * θ i ^ 2 - θ i * gradient V θ i) ∂target V :=
    integral_target_pos h ((continuous_const.mul (hpc.pow 2)).sub (hpc.mul hgc))
      ((hsi.const_mul β).sub hi) (fun θ => sub_nonneg.2 (hb θ).2)
      ((hn β).imp fun θ hθ => sub_ne_zero.2 hθ.symm)
  rw [integral_sub hi (hsi.const_mul α), integral_const_mul, h1, ← hs] at h2
  rw [integral_sub (hsi.const_mul β) hi, integral_const_mul, h1, ← hs] at h3
  rw [← one_div, ← one_div, div_lt_iff₀ hβ, lt_div_iff₀ hα]
  constructor <;> linarith

end Covariance

/-- The target covariance of `referenceV` is diagonal, with entries strictly between `1/β` and
`1/α`. -/
theorem referenceV_targetCov {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ : ℝ} (hκ : 1 < κ)
    {ε t : Fin 2 → ℝ} (hε : ∀ i, 0 < ε i) (ht : ∀ i, ε i ≤ t i)
    (hN : Normalized (referenceV ψ κ ε t) ((κ + 1) / (2 * κ)) ((κ + 1) / 2)) :
    targetCov (referenceV ψ κ ε t) =
        Matrix.diagonal (fun i => targetCov (referenceV ψ κ ε t) i i) ∧
      ∀ i, ((κ + 1) / 2)⁻¹ < targetCov (referenceV ψ κ ε t) i i ∧
        targetCov (referenceV ψ κ ε t) i i < ((κ + 1) / (2 * κ))⁻¹ := by
  have hv := fun i => profile hψ (![κ, κ⁻¹] i) (ε i) (t i)
  have hev := fun i => (hessianSharpProfile_spec hψ (![κ, κ⁻¹] i) (ε i) (t i)).2.2.2.1
  have hG : ∀ θ i, gradient (referenceV ψ κ ε t) θ i =
      ∫ r in (0 : ℝ)..θ i, hessianSharpCurv ψ (![κ, κ⁻¹] i) (ε i) (t i) r :=
    sum_gradient fun i => (hv i).2.1
  have hg : gradient (referenceV ψ κ ε t) 0 = 0 := by ext i; rw [hG]; simp
  constructor
  · -- `V` is invariant under `S = diag(-1, 1)`, so `Σ_π = S⁻¹ Σ_π S⁻ᵀ`.
    have hSS : (Matrix.diagonal ![-1, 1] : Mat 2) * Matrix.diagonal ![-1, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hS : IsUnit (Matrix.diagonal ![-1, 1] : Mat 2).det := by simp
    have hp : pullV (referenceV ψ κ ε t) (Matrix.diagonal ![-1, 1]) 0 = referenceV ψ κ ε t := by
      funext θ
      simp [pullV, referenceV, AffineAux.act_apply, Fin.sum_univ_two]
      exact (hessianSharpProfile_spec hψ κ (ε 0) (t 0)).2.2.2.1 _
    have h1 := targetCov_pull (ConditionNumbersAux.uniformCurvature_of hN) hS 0
    rw [hp, Matrix.inv_eq_right_inv hSS] at h1
    have h01 := congrFun (congrFun h1 0) 1
    have h10 := congrFun (congrFun h1 1) 0
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h01 h10
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro i
    obtain ⟨a0, a1, a2, a3⟩ := alpha_pos hκ
    have hx : ∀ x : ℝ, (EuclideanSpace.single i x : Vec 2) i = x := fun x => by simp
    refine variance_bounds hN i (fun θ => Finset.sum_congr rfl fun j _ => hev j _)
      (fun θ => ?_) fun c => ?_
    · have h1 := inner_gradient_bounds hN hg (EuclideanSpace.single i (θ i))
      have h2 : inner ℝ (gradient (referenceV ψ κ ε t) (EuclideanSpace.single i (θ i)))
          (EuclideanSpace.single i (θ i)) = θ i * gradient (referenceV ψ κ ε t) θ i := by
        rw [EuclideanSpace.inner_single_right, conj_trivial, hG, hx, hG]
      rwa [h2, PiLp.norm_single, Real.norm_eq_abs, sq_abs] at h1
    · by_contra hc
      push Not at hc
      have h1 : ∀ x, ∫ r in (0 : ℝ)..x, hessianSharpCurv ψ (![κ, κ⁻¹] i) (ε i) (t i) r = c * x :=
        fun x => by
          rcases eq_or_ne x 0 with rfl | h0
          · simp
          · have h2 := hc (EuclideanSpace.single i x)
            rw [hG, hx] at h2
            exact mul_left_cancel₀ h0 (h2.trans (by ring))
      have h2 : ∀ x, hessianSharpCurv ψ (![κ, κ⁻¹] i) (ε i) (t i) x = c := fun x => by
        have h3 := (hv i).2.2 x
        simp only [h1] at h3
        exact h3.unique (by simpa using (hasDerivAt_id x).const_mul c)
      obtain ⟨h4, h5, -⟩ := curv_values hψ (![κ, κ⁻¹] i) (hε i) (ht i)
      rw [h2] at h4 h5
      have hκ0 : 0 < κ := by linarith
      have h6 := h4.symm.trans h5
      have hk : ![κ, κ⁻¹] i = κ ∨ ![κ, κ⁻¹] i = κ⁻¹ := by fin_cases i <;> simp
      rcases hk with hk | hk <;> rw [hk] at h6 <;> field_simp at h6 <;> nlinarith

end ReferenceExampleAux

open ReferenceExampleAux HessianSharpAux HessianExampleAux

/-- The reference covariances of Section 2.4 may differ and yield different condition numbers: for
every `κ > 1` there is a non-Gaussian target on `ℝ²` with `C⋆ = I` and `κ_⋆ = κ`, whose inverse
Hessian at the mode differs from both `C⋆` and `Σ_π` and has condition number `κ²`, strictly larger
than `κ_⋆` and `κ_π`. -/
theorem reference_choices_differ {κ : ℝ} (hκ : 1 < κ) :
    ∃ V : Vec 2 → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧ ¬ IsGaussianTarget V ∧
      IsOptimal V (0, 1) ∧ IsMode V 0 ∧ (hess V 0)⁻¹ ≠ 1 ∧ kappaRel V 1 = κ ∧
      kappaRel V (hess V 0)⁻¹ = κ ^ 2 ∧ targetCov V ≠ (hess V 0)⁻¹ ∧
      kappaRel V (targetCov V) < κ ^ 2 := by
  obtain ⟨ψ, hψ⟩ := exists_smoothStep
  have hκ0 : 0 < κ := by linarith
  have hk : ∀ i, 0 < ![κ, κ⁻¹] i := Fin.forall_fin_two.2 ⟨hκ0, inv_pos.2 hκ0⟩
  choose ε t hε ht h1 using fun i => exists_threshold hψ (hk i)
  obtain ⟨a0, a1, a2, a3⟩ := alpha_pos hκ
  obtain ⟨hC, hN, ho, hm, hH, hK⟩ := referenceV_spec hψ hκ hε ht h1
  have hU := ConditionNumbersAux.uniformCurvature_of hN
  have hκ1 : kappaRel (referenceV ψ κ ε t) 1 = κ := by
    have := hK (fun _ => 1) fun _ => one_pos
    simpa using this
  have hβ : (κ + 1) / (2 * κ) ≤ (κ + 1) / 2 := by linarith
  have hq : ∀ i, 0 < ![(κ + 1) / (2 * κ), (κ + 1) / 2] i :=
    Fin.forall_fin_two.2 ⟨a0, a0.trans_le hβ⟩
  have hH' := diagonal_inv fun i => (hq i).ne'
  obtain ⟨hD, hs⟩ := referenceV_targetCov hψ hκ hε ht hN
  have hs0 : ∀ i, 0 < targetCov (referenceV ψ κ ε t) i i := fun i =>
    (inv_pos.2 (a0.trans_le hβ)).trans (hs i).1
  refine ⟨_, hC, hU, fun hG => ?_, ho, hm, fun h => ?_, hκ1, ?_, fun h => ?_, ?_⟩
  · have := (gaussian_kappa hU hG ho).2.2.1
    rw [hκ1] at this
    exact hκ.ne' this
  · rw [hH, hH'] at h
    have h3 := congrFun (congrFun h 0) 0
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h3
    exact a1.ne (inv_eq_one.1 h3)
  · rw [hH, hK _ hq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_right hβ, min_eq_left hβ]
    rw [← a3, mul_div_cancel_right₀ _ a0.ne', sq]
  · rw [hH, hH'] at h
    have h3 := congrFun (congrFun h 0) 0
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h3
    exact (hs 0).2.ne h3
  · have h1 := hK (fun i => (targetCov (referenceV ψ κ ε t) i i)⁻¹) fun i => inv_pos.2 (hs0 i)
    rw [diagonal_inv fun i => (inv_pos.2 (hs0 i)).ne'] at h1
    simp only [inv_inv] at h1
    rw [← hD] at h1
    have h2 : ∀ i, (κ + 1) / (2 * κ) < (targetCov (referenceV ψ κ ε t) i i)⁻¹ ∧
        (targetCov (referenceV ψ κ ε t) i i)⁻¹ < (κ + 1) / 2 := fun i =>
      ⟨(lt_inv_comm₀ (hs0 i) a0).1 (hs i).2, (inv_lt_comm₀ (a0.trans_le hβ) (hs0 i)).1 (hs i).1⟩
    rw [h1, sq]
    refine mul_lt_mul_of_pos_left ?_ hκ0
    rw [div_lt_iff₀ (lt_min (inv_pos.2 (hs0 0)) (inv_pos.2 (hs0 1)))]
    calc _ < (κ + 1) / 2 := max_lt (h2 0).2 (h2 1).2
      _ = κ * ((κ + 1) / (2 * κ)) := a3.symm
      _ < _ := mul_lt_mul_of_pos_left (lt_min (h2 0).1 (h2 1).1) hκ0

/-! ## All three references differ -/

/-- The potential `V(x) = x²/2 + √(1 + x²)` on `ℝ¹`. -/
noncomputable def referenceV1 (θ : Vec 1) : ℝ := θ 0 ^ 2 / 2 + √(1 + θ 0 ^ 2)

namespace ReferenceExampleAux

open BrascampLiebAux

theorem sqrt_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
  have h : 0 < 1 + x ^ 2 := by positivity
  refine (((hasDerivAt_pow 2 x).const_add 1).sqrt h.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 h).ne'
  field_simp
  norm_num

theorem referenceV1_spec : ContDiff ℝ ∞ referenceV1 ∧ Normalized referenceV1 1 2 ∧
    (∀ θ, gradient referenceV1 θ 0 = θ 0 + θ 0 / √(1 + θ 0 ^ 2)) ∧
    ∀ θ, hess referenceV1 θ = Matrix.diagonal fun _ => 1 + (√(1 + θ 0 ^ 2))⁻¹ ^ 3 := by
  have hs : ∀ x : ℝ, 1 ≤ √(1 + x ^ 2) := fun x => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
  have hv : ∀ (_ : Fin 1) (x : ℝ), HasDerivAt (fun x : ℝ => x ^ 2 / 2 + √(1 + x ^ 2))
      (x + x / √(1 + x ^ 2)) x := fun _ x =>
    (((hasDerivAt_pow 2 x).div_const 2).add (sqrt_deriv x)).congr_deriv (by simp)
  have hv' : ∀ (_ : Fin 1) (x : ℝ), HasDerivAt (fun x : ℝ => x + x / √(1 + x ^ 2))
      (1 + (√(1 + x ^ 2))⁻¹ ^ 3) x := fun _ x => by
    have h0 := (zero_lt_one.trans_le (hs x)).ne'
    refine ((hasDerivAt_id x).add ((hasDerivAt_id x).div (sqrt_deriv x) h0)).congr_deriv ?_
    have h1 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id]
    field_simp
    linarith
  have hV : referenceV1 = fun θ : Vec 1 => ∑ i, (θ i ^ 2 / 2 + √(1 + θ i ^ 2)) := by
    funext θ; simp [referenceV1]
  have hC : ContDiff ℝ ∞ referenceV1 := by
    have h1 : ContDiff ℝ ∞ fun θ : Vec 1 => θ 0 := by fun_prop
    exact ((h1.pow 2).div_const 2).add
      ((contDiff_const.add (h1.pow 2)).sqrt fun θ => by positivity)
  have hH : ∀ θ, hess referenceV1 θ =
      Matrix.diagonal fun _ => 1 + (√(1 + θ 0 ^ 2))⁻¹ ^ 3 := fun θ => by
    rw [hV, sum_hess hv hv']
    exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0])
  refine ⟨hC, ⟨by exact_mod_cast contDiff_infty.1 hC 2, one_pos, one_le_two, fun θ => ?_⟩,
    fun θ => by rw [hV, sum_gradient hv], hH⟩
  rw [hH, HessianSharpAux.smul_one_le_diagonal, HessianSharpAux.diagonal_le_smul_one]
  have h1 : (√(1 + θ 0 ^ 2))⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (hs _))
  have h2 : 0 ≤ (√(1 + θ 0 ^ 2))⁻¹ ^ 3 := by positivity
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

theorem referenceV1_even (θ : Vec 1) : referenceV1 (-θ) = referenceV1 θ := by
  simp [referenceV1]

/-- The optimizer for `V(x) = x²/2 + √(1 + x²)` is centred, by evenness and uniqueness. -/
theorem referenceV1_mean {opt : Param 1} (ho : IsOptimal referenceV1 opt) : opt.1 = 0 := by
  obtain ⟨-, h, -⟩ := referenceV1_spec
  have hS : IsUnit (-1 : Mat 1).det := by simp
  have hp : pullV referenceV1 (-1) 0 = referenceV1 := by
    funext θ
    rw [pullV, zero_add, ← referenceV1_even]
    congr 1
    simp [act]
  have h1 := isOptimal_pull (b := 0) hS h.contDiff ho
  rw [hp] at h1
  have h2 := congrArg Prod.fst (optimal_unique h h1 ho)
  have h3 : (-1 : Mat 1)⁻¹ = -1 := Matrix.inv_eq_right_inv (by simp)
  simp only [pullA, h3, sub_zero] at h2
  have h4 : -opt.1 = opt.1 := by
    refine Eq.trans ?_ h2
    simp [act]
  ext i
  have h5 := congrArg (fun v : Vec 1 => v i) h4
  simp only [PiLp.neg_apply] at h5
  rw [PiLp.zero_apply]
  linarith

/-- The sign argument behind `C⋆ ≠ Σ_π`. Here `Λ = p + q x² - u` with `u = √(1 + x²)` is the log
density ratio, and `key` says that a combination of `1, x², u, 1/u` with the sign of `Λ` has
positive mean difference, when the differences for `1, x², u, 1/u` are `0, 0, δ, δ`. -/
theorem no_ratio {p q δ : ℝ} (key : ∀ a b e g : ℝ,
      (∀ u : ℝ, 1 ≤ u → 0 ≤ (a + b * (u ^ 2 - 1) + e * u + g * u⁻¹) * (p + q * (u ^ 2 - 1) - u)) →
      (∃ u : ℝ, 1 ≤ u ∧ (a + b * (u ^ 2 - 1) + e * u + g * u⁻¹) *
        (p + q * (u ^ 2 - 1) - u) ≠ 0) → 0 < (e + g) * δ) : False := by
  obtain ⟨v, hv, hΛ⟩ : ∃ v : ℝ, 1 ≤ v ∧ p + q * (v ^ 2 - 1) - v ≠ 0 := by
    by_contra! h
    have h1 := h 1 le_rfl
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    linarith
  have hδ : δ < 0 := by
    have e : ∀ u : ℝ, p + q * (u ^ 2 - 1) + -1 * u + 0 * u⁻¹ = p + q * (u ^ 2 - 1) - u :=
      fun u => by ring
    have := key p q (-1) 0 (fun u _ => by rw [e]; exact mul_self_nonneg _)
      ⟨v, hv, by rw [e]; exact mul_self_ne_zero.2 hΛ⟩
    linarith
  have hp : p < 0 := by
    have e : ∀ u : ℝ, 1 ≤ u → -1 + 0 * (u ^ 2 - 1) + q * u + (p - q) * u⁻¹ =
        (p + q * (u ^ 2 - 1) - u) * u⁻¹ := fun u hu => by
      have : u ≠ 0 := by linarith
      field_simp
      ring
    have := key (-1) 0 q (p - q) (fun u hu => by
        have : 0 ≤ u⁻¹ := inv_nonneg.2 (by linarith)
        rw [e u hu, mul_right_comm]
        exact mul_nonneg (mul_self_nonneg _) this)
      ⟨v, hv, by
        have : v⁻¹ ≠ 0 := inv_ne_zero (by linarith)
        rw [e v hv]
        exact mul_ne_zero (mul_ne_zero hΛ this) hΛ⟩
    by_contra! h
    nlinarith
  rcases le_or_gt q 0 with hq | hq
  · have e : ∀ u : ℝ, 1 ≤ u → 0 < (-1 + 0 * (u ^ 2 - 1) + 0 * u + 0 * u⁻¹) *
        (p + q * (u ^ 2 - 1) - u) := fun u hu => by
      nlinarith [mul_nonneg (neg_nonneg.2 hq) (by nlinarith : 0 ≤ u ^ 2 - 1)]
    have := key (-1) 0 0 0 (fun u hu => (e u hu).le) ⟨1, le_rfl, (e 1 le_rfl).ne'⟩
    linarith
  · -- the larger root `s > 1` of `Λ`
    have hd : (2 * q - 1) ^ 2 < 1 - 4 * q * (p - q) := by nlinarith
    have hr := Real.lt_sqrt_of_sq_lt hd
    have hr2 := Real.sq_sqrt ((sq_nonneg _).trans hd.le)
    set r := √(1 - 4 * q * (p - q))
    obtain ⟨s, hs⟩ : ∃ s, 2 * q * s = 1 + r := ⟨(1 + r) / (2 * q), by field_simp⟩
    have hs1 : 1 < s := by nlinarith
    have hroot : p - q = s - q * s ^ 2 := by
      have h1 : r = 2 * q * s - 1 := by linarith
      rw [h1] at hr2
      have h2 : 4 * q * (p - q) = 4 * q * (s - q * s ^ 2) := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    have h1 : 1 < q * (1 + s) := by nlinarith
    have e : ∀ u : ℝ, (1 - s ^ 2 + 1 * (u ^ 2 - 1) + 0 * u + 0 * u⁻¹) *
        (p + q * (u ^ 2 - 1) - u) = (u - s) ^ 2 * ((u + s) * (q * (u + s) - 1)) := fun u => by
      rw [show p = q + (s - q * s ^ 2) by linarith]; ring
    have hpos : ∀ u : ℝ, 1 ≤ u → 0 < (u + s) * (q * (u + s) - 1) := fun u hu =>
      mul_pos (by linarith) (by nlinarith)
    have := key (1 - s ^ 2) 1 0 0
      (fun u hu => by rw [e]; exact mul_nonneg (sq_nonneg _) (hpos u hu).le)
      ⟨1, le_rfl, by
        rw [e]
        exact mul_ne_zero (pow_ne_zero 2 (by linarith)) (hpos 1 le_rfl).ne'⟩
    linarith

/-- `C⋆ ≠ Σ_π` and both are larger than `(V''(0))⁻¹ = 1/2`. -/
theorem referenceV1_references {opt : Param 1} (ho : IsOptimal referenceV1 opt) :
    1 / 2 < opt.2 0 0 ∧ 1 / 2 < targetCov referenceV1 0 0 ∧
      opt.2 ≠ targetCov referenceV1 := by
  obtain ⟨-, h, hg, hH⟩ := referenceV1_spec
  have hdet := ho.posDef.det_pos
  have hc : 0 < opt.2 0 0 := by rwa [Matrix.det_fin_one] at hdet
  -- `u = √(1 + x²)` and the growth of the functions of `x` that occur
  let u : Vec 1 → ℝ := fun θ => √(1 + θ 0 ^ 2)
  have hu : ∀ θ, 1 ≤ u θ := fun θ => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (θ 0)])
  have hu0 : ∀ θ, 0 < u θ := fun θ => zero_lt_one.trans_le (hu θ)
  have hu2 : ∀ θ, θ 0 ^ 2 = u θ ^ 2 - 1 := fun θ => by
    have : u θ ^ 2 = 1 + θ 0 ^ 2 := Real.sq_sqrt (by positivity)
    linarith
  have huc : Continuous u := by fun_prop
  have hsurj : ∀ s : ℝ, 1 ≤ s → ∃ θ, u θ = s := fun s hs =>
    ⟨WithLp.toLp 2 fun _ => √(s ^ 2 - 1), by
      simp only [u]
      rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]⟩
  have q1 : Quad fun θ : Vec 1 => θ 0 ^ 2 := by
    simpa only [sq] using (lip_coord (d := 1) 0).quad_mul (lip_coord 0)
  have q2 : Quad u := ⟨huc, 1, fun θ => by
    rw [abs_of_pos (hu0 θ), one_mul]
    have h1 := PiLp.norm_apply_le θ 0
    have h2 : θ 0 ^ 2 ≤ ‖θ‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [hu θ, hu2 θ, norm_nonneg θ]⟩
  have hui : ∀ θ, 0 < (u θ)⁻¹ ∧ (u θ)⁻¹ ≤ 1 := fun θ =>
    ⟨inv_pos.2 (hu0 θ), inv_le_one_of_one_le₀ (hu θ)⟩
  have hic : Continuous fun θ => (u θ)⁻¹ := huc.inv₀ fun θ => (hu0 θ).ne'
  have q3 : Quad fun θ => (u θ)⁻¹ := Quad.of_bdd hic (M := 1) fun θ => by
    rw [abs_of_pos (hui θ).1]; exact (hui θ).2
  have hxV : ∀ θ, θ 0 * gradient referenceV1 θ 0 = θ 0 ^ 2 + θ 0 ^ 2 / u θ := fun θ => by
    rw [hg]; change θ 0 * (θ 0 + θ 0 / u θ) = _; ring
  have hxV' : ∀ θ, θ 0 * gradient referenceV1 θ 0 = 0 + 1 * θ 0 ^ 2 + 1 * u θ + -1 * (u θ)⁻¹ :=
    fun θ => by
      have := (hu0 θ).ne'
      rw [hxV, hu2]
      field_simp
      ring
  -- the Gaussian optimum as a target
  have hm := referenceV1_mean ho
  obtain ⟨hGU, hG⟩ := quadPotential_target (0 : Vec 1) ho.posDef.inv
  obtain ⟨α', β', hG'⟩ := AffineAux.normalized hGU
  have hopt : ((0 : Vec 1), opt.2) = opt := Prod.ext hm.symm rfl
  rw [Matrix.nonsing_inv_nonsing_inv _ hdet.ne'.isUnit, hopt] at hG
  have hkc : opt.2⁻¹ 0 0 * opt.2 0 0 = 1 := by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet.ne'.isUnit) 0) 0
    simpa [Matrix.mul_apply] using this
  have hGg : ∀ θ, gradient (quadPotential 0 opt.2⁻¹) θ 0 = opt.2⁻¹ 0 0 * θ 0 := fun θ => by
    rw [(SamplingExamplesAux.quad_deriv 0 ho.posDef.inv θ).1, AffineAux.act_apply]; simp
  have hGv : ∀ θ, quadPotential 0 opt.2⁻¹ θ = opt.2⁻¹ 0 0 * θ 0 ^ 2 / 2 := fun θ => by
    simp [quadPotential, PiLp.inner_apply, AffineAux.act_apply]; ring
  generalize quadPotential (0 : Vec 1) opt.2⁻¹ = G at *
  have hstat := congrFun (congrFun (optimal_stationary h ho).2 0) 0
  generalize opt.2⁻¹ 0 0 = k at *
  have hk : 0 < k := pos_of_mul_pos_left (hkc ▸ one_pos) hc.le
  have pV : IsProbabilityMeasure (target referenceV1) := (KLAux.target_density h).1
  have pG : IsProbabilityMeasure (target G) := (KLAux.target_density hG').1
  -- moments
  simp only [meanHess, Matrix.of_apply, ← hG] at hstat
  have g1 : k * ∫ θ, θ 0 ^ 2 ∂target G = 1 := by
    rw [← (stein_target hG' 0).2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun θ => by simp only [hGg]; ring)
  have g2 : ∫ θ, θ 0 * gradient referenceV1 θ 0 ∂target G = 1 := by
    have h1 := TargetCovarianceAux.ibp hG' ((pot_of h).lip (EuclideanSpace.single 0 1))
      (EuclideanSpace.single 0 1)
    simp only [← TaylorAux.gradient_entry, hGg] at h1
    refine mul_left_cancel₀ hk.ne' ?_
    rw [mul_one, ← integral_const_mul]
    refine Eq.trans ?_ (h1.trans hstat.symm)
    exact integral_congr_ae (.of_forall fun θ => by ring)
  have g3 := (stein_target h 0).2
  have hk2 : k < 2 := by
    have hcc : Continuous fun θ => 1 + (u θ)⁻¹ ^ 3 := by fun_prop
    have h3 : ∀ θ, 0 < (u θ)⁻¹ ^ 3 ∧ (u θ)⁻¹ ^ 3 ≤ 1 := fun θ =>
      ⟨pow_pos (hui θ).1 3, pow_le_one₀ (hui θ).1.le (hui θ).2⟩
    have hi : Integrable (fun θ => 1 + (u θ)⁻¹ ^ 3) (target G) :=
      integrable_target hG' (Quad.of_bdd hcc (M := 2) fun θ => by
        rw [abs_of_pos (by linarith [(h3 θ).1])]; linarith [(h3 θ).2])
    obtain ⟨θ₀, hθ₀⟩ := hsurj 2 one_le_two
    have h4 : 0 < ∫ θ, (2 - (1 + (u θ)⁻¹ ^ 3)) ∂target G :=
      integral_target_pos hG' (continuous_const.sub hcc) ((integrable_const 2).sub hi)
        (fun θ => by linarith [(h3 θ).2]) ⟨θ₀, by rw [hθ₀]; norm_num⟩
    rw [integral_sub (integrable_const 2) hi, integral_const, probReal_univ, one_smul] at h4
    have h5 : k = ∫ θ, (1 + (u θ)⁻¹ ^ 3) ∂target G :=
      hstat.trans (integral_congr_ae (.of_forall fun θ => by simp only [hH]; simp [u]))
    linarith
  refine ⟨by nlinarith, ?_, fun e => ?_⟩
  · have := (variance_bounds h 0 referenceV1_even (fun θ => ?_) fun c => ?_).1
    · simpa using this
    · rw [hxV]
      have h1 : 0 ≤ θ 0 ^ 2 / u θ := div_nonneg (sq_nonneg _) (hu0 θ).le
      have h2 : θ 0 ^ 2 / u θ ≤ θ 0 ^ 2 := div_le_self (sq_nonneg _) (hu θ)
      constructor <;> linarith
    · by_contra! hc
      obtain ⟨θ₂, h2⟩ := hsurj 2 one_le_two
      obtain ⟨θ₃, h3⟩ := hsurj 3 (by norm_num)
      have e2 := hc θ₂
      have e3 := hc θ₃
      rw [hxV, hu2, h2] at e2
      rw [hxV, hu2, h3] at e3
      norm_num at e2 e3
      linarith
  · -- if `C⋆ = Σ_π`, all of `1, x², u - 1/u` have equal means under `π` and the Gaussian
    have hS : ∫ θ, θ 0 ^ 2 ∂target referenceV1 = ∫ θ, θ 0 ^ 2 ∂target G := by
      rw [← targetCov_even h 0 referenceV1_even, ← e]
      exact mul_left_cancel₀ hk.ne' (hkc.trans g1.symm)
    have qf : ∀ a b e g : ℝ, Quad fun θ => a + b * θ 0 ^ 2 + e * u θ + g * (u θ)⁻¹ :=
      fun a b e g => (((Quad.of_bdd continuous_const (M := |a|) fun _ => le_rfl).add
        (q1.const_mul b)).add (q2.const_mul e)).add (q3.const_mul g)
    have lin : ∀ {W : Vec 1 → ℝ} {α β : ℝ}, Normalized W α β → ∀ a b e g : ℝ,
        ∫ θ, (a + b * θ 0 ^ 2 + e * u θ + g * (u θ)⁻¹) ∂target W =
          a + b * ∫ θ, θ 0 ^ 2 ∂target W + e * ∫ θ, u θ ∂target W +
            g * ∫ θ, (u θ)⁻¹ ∂target W := fun {W α β} hW a b e g => by
      have : IsProbabilityMeasure (target W) := (KLAux.target_density hW).1
      have i0 : Integrable (fun _ : Vec 1 => a) (target W) := integrable_const a
      have i1 := (integrable_target hW q1).const_mul b
      have i2 := (integrable_target hW q2).const_mul e
      have i3 := (integrable_target hW q3).const_mul g
      have i01 : Integrable (fun θ : Vec 1 => a + b * θ 0 ^ 2) (target W) := i0.add i1
      have i012 : Integrable (fun θ : Vec 1 => a + b * θ 0 ^ 2 + e * u θ) (target W) := i01.add i2
      rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    simp only [hxV'] at g2 g3
    rw [lin hG'] at g2
    rw [lin h, hS] at g3
    refine no_ratio
      (p := Real.log (∫ x, Real.exp (-G x)) - Real.log (∫ x, Real.exp (-referenceV1 x)))
      (q := (k - 1) / 2) (δ := ∫ θ, u θ ∂target referenceV1 - ∫ θ, u θ ∂target G)
      fun a b e g h0 h1 => ?_
    have := integral_lt_of_logRatio h hG' (qf a b e g)
      (Λ := fun θ => Real.log (∫ x, Real.exp (-G x)) - Real.log (∫ x, Real.exp (-referenceV1 x)) +
        (k - 1) / 2 * θ 0 ^ 2 - u θ)
      (fun θ => by rw [hGv, show referenceV1 θ = θ 0 ^ 2 / 2 + u θ from rfl]; ring)
      (fun θ => by simp only [hu2]; exact h0 _ (hu θ)) (by
        obtain ⟨s, hs, hs'⟩ := h1
        obtain ⟨θ, rfl⟩ := hsurj s hs
        exact ⟨θ, by simp only [hu2]; exact hs'⟩)
    rw [lin h, lin hG', hS] at this
    have hW : ∫ θ, (u θ)⁻¹ ∂target referenceV1 = ∫ θ, (u θ)⁻¹ ∂target G +
        (∫ θ, u θ ∂target referenceV1 - ∫ θ, u θ ∂target G) := by linarith
    rw [hW] at this
    linarith

end ReferenceExampleAux

/-- The three natural references of Section 2.4 can be pairwise different: for
`V(x) = x²/2 + √(1 + x²)` on `ℝ`, the inverse Hessian at the mode, `C⋆` and `Σ_π` are distinct. -/
theorem references_pairwise_ne : ∃ V : Vec 1 → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧
    IsMode V 0 ∧ ∃ opt, IsOptimal V opt ∧ (hess V 0)⁻¹ ≠ opt.2 ∧ (hess V 0)⁻¹ ≠ targetCov V ∧
      opt.2 ≠ targetCov V := by
  obtain ⟨hC, h, -, hH⟩ := referenceV1_spec
  have hU := ConditionNumbersAux.uniformCurvature_of h
  obtain ⟨opt, ho⟩ := exists_optimal h
  obtain ⟨h1, h2, h3⟩ := referenceV1_references ho
  have h4 : (hess referenceV1 0)⁻¹ 0 0 = 1 / 2 := by
    rw [hH, diagonal_inv fun _ => by simp]
    simp only [Matrix.diagonal_apply_eq, PiLp.zero_apply]; norm_num
  refine ⟨_, hC, hU, (ConditionNumbersAux.isMode_iff_le hU).2 fun y => ?_, opt, ho,
    fun e => ?_, fun e => ?_, h3⟩
  · have : 1 ≤ √(1 + y 0 ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (y 0)])
    simp only [referenceV1, PiLp.zero_apply]
    norm_num
    nlinarith [sq_nonneg (y 0)]
  · rw [← e, h4] at h1; exact lt_irrefl _ h1
  · rw [← e, h4] at h2; exact lt_irrefl _ h2

end FisherRaoGVI
