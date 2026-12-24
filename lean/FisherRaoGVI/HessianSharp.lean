module

public import FisherRaoGVI.HessianVariance
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! # Proposition 5.2: calculus for separable potentials, used in `HessianExample` -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

namespace HessianSharpAux

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- A double primitive whose first derivative has Gaussian mean zero. -/
theorem exists_double_primitive {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ v v' : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, HasDerivAt v (v' x) x) ∧ (∀ x, HasDerivAt v' (w x) x) ∧
      ∫ x, v' x ∂gaussianReal 0 1 = 0 := by
  have prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, f s) (f x) x :=
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have smooth {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ x, HasDerivAt F (f x) x) : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt,
      by rwa [show deriv F = f from funext fun x => (hF x).deriv]⟩
  set u : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, w s
  have hu (x) : HasDerivAt (fun y => u y - ∫ z, u z ∂gaussianReal 0 1) (w x) x :=
    (prim hw.continuous x).sub_const _
  have hu' := smooth hw hu
  refine ⟨_, _, smooth hu' (prim hu'.continuous), prim hu'.continuous, hu, ?_⟩
  by_cases h : Integrable u (gaussianReal 0 1)
  · rw [integral_sub h (integrable_const _)]; simp
  · simp only [integral_undef h, sub_zero]

/-- The separable potential `∑ v(θᵢ)`. -/
noncomputable def sep (d : ℕ) (v : ℝ → ℝ) (θ : Vec d) : ℝ := ∑ i, v (θ i)

variable {d : ℕ} {v v' w : ℝ → ℝ}

theorem sep_contDiff (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (sep d v) :=
  ContDiff.sum fun i _ => hv.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem sep_hasFDerivAt (hv : ∀ x, HasDerivAt v (v' x) x) (θ : Vec d) :
    HasFDerivAt (sep d v) (∑ i, v' (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)) θ :=
  HasFDerivAt.fun_sum fun i _ =>
    (hv (θ i)).comp_hasFDerivAt θ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem sep_gradient (hv : ∀ x, HasDerivAt v (v' x) x) (θ : Vec d) (i : Fin d) :
    gradient (sep d v) θ i = v' (θ i) := by
  have h : gradient (sep d v) θ i = fderiv ℝ (sep d v) θ (EuclideanSpace.single i 1) := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), EuclideanSpace.inner_single_right]
    simp [gradient]
  rw [h, (sep_hasFDerivAt hv θ).fderiv]
  simp

theorem sep_hess (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x) (θ : Vec d) :
    hess (sep d v) θ = Matrix.diagonal fun i => w (θ i) := by
  have h1 : fderiv ℝ (sep d v) =
      fun θ => ∑ i, v' (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ) :=
    funext fun θ => (sep_hasFDerivAt hv θ).fderiv
  have h2 : HasFDerivAt (fun θ : Vec d => ∑ i, v' (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ))
      (∑ i, (w (θ i) • (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)) θ :=
    HasFDerivAt.fun_sum fun i _ => ((hv' (θ i)).comp_hasFDerivAt θ
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const _
  ext i j
  rw [hess, Matrix.of_apply, h1, h2.fderiv, Matrix.diagonal_apply]
  simp

theorem smul_one_le_diagonal {u : Fin d → ℝ} {c : ℝ} :
    c • (1 : Mat d) ≤ Matrix.diagonal u ↔ ∀ i, c ≤ u i := by
  simpa using smul_one_le_diag_iff (U := (1 : Mat d)) (w := u) (c := c) (by simp) (by simp)

theorem diagonal_le_smul_one {u : Fin d → ℝ} {c : ℝ} :
    Matrix.diagonal u ≤ c • (1 : Mat d) ↔ ∀ i, u i ≤ c := by
  simpa using diag_le_smul_one_iff (U := (1 : Mat d)) (w := u) (c := c) (by simp) (by simp)

theorem integral_coord (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (i : Fin d) :
    ∫ θ : Vec d, f (θ i) ∂stdG d = ∫ x, f x ∂gaussianReal 0 1 := by
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG d) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  have he := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have := integral_map he.measurable.aemeasurable (by rwa [he.map_eq])
  rw [he.map_eq] at this
  rw [← hlp.integral_comp' fun θ : Vec d => f (θ i), this]
  rfl

theorem law_zero_one : law ((0, 1) : Param d) = stdG d := multivariateGaussian_zero_one

theorem sep_score (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x)
    (h0 : ∫ x, v' x ∂gaussianReal 0 1 = 0) : score (sep d v) (0, 1) = 0 := by
  rw [score, law_zero_one, neg_eq_zero]
  by_cases h : Integrable (gradient (sep d v)) (stdG d)
  · ext i
    have := (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).integral_comp_comm h
    refine this.symm.trans ?_
    simp only [PiLp.proj_apply, sep_gradient hv]
    rw [integral_coord v' (continuous_iff_continuousAt.2 fun x =>
      (hv' x).continuousAt).aestronglyMeasurable, h0]
    rfl
  · exact integral_undef h

theorem sep_meanHess (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x)
    (hw : Continuous w) (h1 : ∫ x, w x ∂gaussianReal 0 1 = 1) : meanHess (sep d v) (0, 1) = 1 := by
  ext i j
  simp only [meanHess, Matrix.of_apply, law_zero_one, sep_hess hv hv', Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs
  · rw [integral_coord w hw.aestronglyMeasurable, h1]
  · simp

theorem sep_hessVar (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (w x) x)
    (hw : Continuous w) (h1 : ∫ x, w x ∂gaussianReal 0 1 = 1)
    (hi : Integrable (fun x => (w x - 1) ^ 2) (gaussianReal 0 1)) :
    hessVar (sep d v) (0, 1) = d * ∫ x, (w x - 1) ^ 2 ∂gaussianReal 0 1 := by
  have hf : Continuous fun x => (w x - 1) ^ 2 := by fun_prop
  have key (θ : Vec d) : frobSq (CFC.sqrt (1 : Mat d) * (hess (sep d v) θ - 1) *
      CFC.sqrt (1 : Mat d)) = ∑ i, (w (θ i) - 1) ^ 2 := by
    rw [CFC.sqrt_one, one_mul, mul_one, sep_hess hv hv', ← Matrix.diagonal_one,
      Matrix.diagonal_sub, frobSq]
    simp [Matrix.diagonal_apply, ite_pow]
  simp only [hessVar, sep_meanHess hv hv' hw h1, key, law_zero_one]
  rw [integral_finsetSum]
  · simp [integral_coord _ hf.aestronglyMeasurable]
  · intro i _
    have he := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
    have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
        (Measure.pi fun _ => gaussianReal 0 1) (stdG d) :=
      ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
    exact (hlp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1
      (he.integrable_comp_of_integrable hi)

/-- Vanishing score and unit mean Hessian identify `(0, I)` as the minimizer. -/
theorem isOptimal_zero_one {V : Vec d → ℝ} {α β : ℝ} (h : Normalized V α β) (hα : α ≤ 1)
    (hs : score V (0, 1) = 0) (hH : meanHess V (0, 1) = 1) : IsOptimal V (0, 1) := by
  obtain ⟨opt, ho⟩ := exists_optimal h
  have hα' : 1 ≤ α⁻¹ := (one_le_inv₀ h.pos).2 hα
  have hg : gradNormSq V (0, 1) = 0 := by
    simp [gradNormSq, hs, hH, CFC.sqrt_one, frobSq]
  have := gradient_domination h ho (a := (0, 1)) one_pos le_rfl (one_smul ℝ _).le (by
    have := Matrix.PosSemidef.one (n := Fin d) (R := ℝ) |>.smul (sub_nonneg.2 hα')
    rwa [sub_smul, one_smul] at this)
  rw [hg, one_mul, inv_inv] at this
  have hgap : gap V opt (0, 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right this (by linarith [h.pos])
  refine ⟨Matrix.PosDef.one, fun b hb => le_trans ?_ (ho.le b hb)⟩
  simpa [gap] using hgap

/-- A potential whose Hessian attains both `α I` and `β I`. -/
theorem kappaAff_eq [NeZero d] {V : Vec d → ℝ} {α β : ℝ} (h : Normalized V α β)
    (hV : UniformCurvature V) {x y : Vec d} (hx : hess V x = α • 1) (hy : hess V y = β • 1) :
    kappaAff V = β / α := by
  have hle {s t : ℝ} (hst : s • (1 : Mat d) ≤ t • (1 : Mat d)) : s ≤ t := by
    have := (Matrix.le_iff.1 hst).diag_nonneg (i := (0 : Fin d))
    simpa using this
  apply le_antisymm
  · refine (kappaAff_le hV Matrix.PosDef.one).trans_eq ?_
    have ha : alphaRel V 1 = α := IsGreatest.csSup_eq
      ⟨fun θ => by simpa using (h.bounds θ).1, fun s hs => hle (by simpa [hx] using hs x)⟩
    have hb : betaRel V 1 = β := IsLeast.csInf_eq
      ⟨fun θ => by simpa using (h.bounds θ).2, fun s hs => hle (by simpa [hy] using hs y)⟩
    rw [kappaRel, ha, hb]
  · obtain ⟨P, hP, hPk⟩ := exists_kappaAff hV
    obtain ⟨hc, ha, hab⟩ := curvature_rel hV hP
    rw [← hPk, kappaRel, div_le_div_iff₀ h.pos ha]
    have h1 := (Matrix.le_iff.1 (hc x).1).diag_nonneg (i := (0 : Fin d))
    have h2 := (Matrix.le_iff.1 (hc y).2).diag_nonneg (i := (0 : Fin d))
    have hβ := h.pos.trans_le h.le
    simp [hx, hy] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (ha.le.trans hab), mul_le_mul_of_nonneg_right h2 ha.le]

end HessianSharpAux

end FisherRaoGVI
