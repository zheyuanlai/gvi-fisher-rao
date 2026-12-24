module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.KL
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.Main
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Remarks
public import FisherRaoGVI.Sampling
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-! # Sections 2.4 and 2.5: condition numbers, reference covariances, normalized coordinates -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- The target covariance `Σ_π = Cov_π(θ)`. -/
def targetCov (V : Vec d → ℝ) : Mat d :=
  Matrix.of fun i j => cov[fun θ : Vec d => θ i, fun θ : Vec d => θ j; target V]

/-- `x` is a mode of the target: it maximizes the density `e^{-V} / Z`. -/
def IsMode (V : Vec d → ℝ) (x : Vec d) : Prop :=
  ∀ y, Real.exp (-V y) / (∫ θ, Real.exp (-V θ)) ≤ Real.exp (-V x) / (∫ θ, Real.exp (-V θ))

/-! ## Condition numbers in transformed coordinates -/

namespace ConditionNumbersAux

theorem isUnit_factor {P S : Mat d} (hP : P.PosDef) (hS : S * Sᵀ = P) : IsUnit S.det := by
  have h := hP.det_pos.ne'
  rw [← hS, Matrix.det_mul] at h
  exact (left_ne_zero_of_mul h).isUnit

theorem uniformCurvature_of {α β : ℝ} (h : Normalized V α β) : UniformCurvature V :=
  ⟨h.contDiff, α, β, h.pos, h.le, fun θ => by simpa only [inv_one] using h.bounds θ⟩

theorem inv_conj {S : Mat d} (hS : IsUnit S.det) (P : Mat d) (c : ℝ) :
    c • (S⁻¹ * P * S⁻¹ᵀ)⁻¹ = Sᵀ * (c • P⁻¹) * S := by
  have h := KappaAux.inv_conj S⁻¹ P c
  rwa [Matrix.nonsing_inv_nonsing_inv _ hS] at h

theorem conj_iff {S : Mat d} (hS : IsUnit S.det) {A B : Mat d} :
    Sᵀ * A * S ≤ Sᵀ * B * S ↔ A ≤ B := by
  refine ⟨fun h => ?_, conj_le S⟩
  have h1 := (KappaAux.le_conj_iff hS).1 h
  rwa [show S⁻¹ᵀ * (Sᵀ * A * S) * S⁻¹ = (S⁻¹ᵀ * Sᵀ) * A * (S * S⁻¹) by simp only [mul_assoc],
    AffineAux.invT_mul hS, AffineAux.mul_inv hS, one_mul, mul_one] at h1

end ConditionNumbersAux

open ConditionNumbersAux

/-- `α_P`, `β_P` and `κ_P` are unchanged when the potential is written in the coordinates
`θ = b + S z` and the reference covariance transforms as a covariance, `P̂ = S⁻¹ P S⁻ᵀ`. -/
theorem kappaRel_equivariant (hV : ContDiff ℝ 2 V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    (P : Mat d) :
    alphaRel (pullV V S b) (S⁻¹ * P * S⁻¹ᵀ) = alphaRel V P ∧
      betaRel (pullV V S b) (S⁻¹ * P * S⁻¹ᵀ) = betaRel V P ∧
      kappaRel (pullV V S b) (S⁻¹ * P * S⁻¹ᵀ) = kappaRel V P := by
  have ha : alphaRel (pullV V S b) (S⁻¹ * P * S⁻¹ᵀ) = alphaRel V P := by
    refine congrArg sSup (Set.ext fun a => ?_)
    simp only [Set.mem_ofPred_eq, hess_pullV hV, inv_conj hS, conj_iff hS]
    exact KappaAux.forall_shift hS b (p := fun θ => a • P⁻¹ ≤ hess V θ)
  have hb : betaRel (pullV V S b) (S⁻¹ * P * S⁻¹ᵀ) = betaRel V P := by
    refine congrArg sInf (Set.ext fun a => ?_)
    simp only [Set.mem_ofPred_eq, hess_pullV hV, inv_conj hS, conj_iff hS]
    exact KappaAux.forall_shift hS b (p := fun θ => hess V θ ≤ a • P⁻¹)
  exact ⟨ha, hb, by rw [kappaRel, ha, hb, kappaRel]⟩

/-- For every factor `S Sᵀ = P`, the constants `α_P`, `β_P`, `κ_P` are those of
`V̂(z) = V(b + S z)` relative to the identity. -/
theorem kappaRel_factor (hV : ContDiff ℝ 2 V) {P S : Mat d} (hP : P.PosDef) (hS : S * Sᵀ = P)
    (b : Vec d) :
    alphaRel (pullV V S b) 1 = alphaRel V P ∧ betaRel (pullV V S b) 1 = betaRel V P ∧
      kappaRel (pullV V S b) 1 = kappaRel V P := by
  have hu := isUnit_factor hP hS
  have h := kappaRel_equivariant hV hu b P
  rwa [← hS, show S⁻¹ * (S * Sᵀ) * S⁻¹ᵀ = (S⁻¹ * S) * (Sᵀ * S⁻¹ᵀ) by simp only [mul_assoc],
    AffineAux.inv_mul hu, AffineAux.mul_invT hu, one_mul, hS] at h

/-- Assumption 2.1 is preserved by invertible affine changes of variables. -/
theorem uniformCurvature_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) : UniformCurvature (pullV V S b) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hc : ContDiff ℝ 2 (pullV V S b) :=
    hV.contDiff.comp (contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff)
  have hp : (Sᵀ * S).PosDef := by
    have h := KappaAux.posDef_conj (S := Sᵀ) (by rwa [Matrix.det_transpose]) Matrix.PosDef.one
    rwa [mul_one, Matrix.transpose_transpose] at h
  obtain ⟨c, hc0, h1⟩ := MainAux.scalar_le hp
  obtain ⟨K, hK0, h2⟩ := MainAux.le_scalar hp
  have key : ∀ θ, (α * c) • (1 : Mat d) ≤ hess (pullV V S b) θ ∧
      hess (pullV V S b) θ ≤ (β * K) • 1 := fun θ => by
    have e : ∀ x : ℝ, Sᵀ * (x • (1 : Mat d)) * S = x • (Sᵀ * S) := fun x => by
      rw [mul_smul_comm, smul_mul_assoc, mul_one]
    have h3 := conj_le S (h.bounds (b + act S θ)).1
    have h4 := conj_le S (h.bounds (b + act S θ)).2
    rw [e] at h3 h4
    rw [hess_pullV hV.contDiff, mul_smul, mul_smul]
    exact ⟨(MainAux.smul_mono_right h1 h.pos.le).trans h3,
      h4.trans (MainAux.smul_mono_right h2 (h.pos.le.trans h.le))⟩
  refine ⟨hc, α * c, max (α * c) (β * K), by have := h.pos; positivity, le_max_left _ _,
    fun θ => ?_⟩
  rw [inv_one]
  exact ⟨(key θ).1, (key θ).2.trans (MainAux.smul_mono_left
    (Matrix.nonneg_iff_posSemidef.2 Matrix.PosDef.one.posSemidef) (le_max_right _ _))⟩

section Factor

variable [NeZero d]

/-- `α_P` and `β_P` are the best constants with `α_P I ≼ ∇²V̂ ≼ β_P I`, for every factor
`S Sᵀ = P`. -/
theorem curvature_factor (hV : UniformCurvature V) {P S : Mat d} (hP : P.PosDef)
    (hS : S * Sᵀ = P) (b : Vec d) :
    IsGreatest {α : ℝ | ∀ z, α • (1 : Mat d) ≤ hess (pullV V S b) z} (alphaRel V P) ∧
      IsLeast {β : ℝ | ∀ z, hess (pullV V S b) z ≤ β • (1 : Mat d)} (betaRel V P) := by
  obtain ⟨h1, h2, -⟩ := kappaRel_factor hV.contDiff hP hS b
  obtain ⟨h3, h4, -⟩ := KappaAux.extremes
    (uniformCurvature_pull hV (isUnit_factor hP hS) b) (P := 1) Matrix.PosDef.one
  rw [h1] at h3
  rw [h2] at h4
  simp only [inv_one] at h3 h4
  exact ⟨h3, h4⟩

/-- `κ_aff` is the smallest uniform Hessian condition number obtainable by an invertible linear
change of coordinates. -/
theorem kappaAff_isLeast (hV : UniformCurvature V) :
    IsLeast {κ : ℝ | ∃ (S : Mat d) (b : Vec d), IsUnit S.det ∧ κ = kappaRel (pullV V S b) 1}
      (kappaAff V) := by
  constructor
  · obtain ⟨P, hP, h⟩ := exists_kappaAff hV
    refine ⟨CFC.sqrt P, 0, (sqrt_posDef hP).det_pos.ne'.isUnit, ?_⟩
    rw [(kappaRel_factor hV.contDiff hP (OptimumAux.sqrt_mul_transpose hP) 0).2.2, h]
  · rintro _ ⟨S, b, hS, rfl⟩
    have hP : (S * Sᵀ).PosDef := OptimumAux.factor_posDef hS.ne_zero
    rw [(kappaRel_factor hV.contDiff hP rfl b).2.2]
    exact kappaAff_le hV hP

end Factor

/-! ## Reference covariances that transform as a covariance -/

namespace ConditionNumbersAux

theorem isMode_iff_le (hV : UniformCurvature V) {x : Vec d} : IsMode V x ↔ ∀ y, V x ≤ V y := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hZ : 0 < ∫ θ, Real.exp (-V θ) := integral_exp_pos (KLAux.integrable_exp_neg h)
  exact forall_congr' fun y => by
    rw [div_le_div_iff_of_pos_right hZ, Real.exp_le_exp, neg_le_neg_iff]

theorem gradient_eq_zero {x : Vec d} (hx : ∀ y, V x ≤ V y) :
    gradient V x = 0 := by
  have h : IsLocalMin V x := Filter.Eventually.of_forall hx
  rw [gradient, h.fderiv_eq_zero, map_zero]

/-- Polynomial moments against `e^{-V}`. -/
theorem integrable_sq_exp {α β : ℝ} (h : Normalized V α β) :
    Integrable fun x : Vec d => ‖x‖ ^ 2 * Real.exp (-V x) := by
  have hα := h.pos
  refine ((KLAux.integrable_exp_quad (d := d) (by positivity : 0 < α / 4)
    (-gradient V 0)).const_mul (4 / α * Real.exp (-V 0))).mono'
    ((by fun_prop : Continuous fun x : Vec d => ‖x‖ ^ 2).mul
      h.contDiff.continuous.neg.rexp).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := h.taylor_lower 0 x
  rw [sub_zero] at h1
  have h2 : ‖x‖ ^ 2 ≤ 4 / α * Real.exp (α / 4 * ‖x‖ ^ 2) := by
    have := Real.add_one_le_exp (α / 4 * ‖x‖ ^ 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  calc ‖x‖ ^ 2 * Real.exp (-V x)
      ≤ 4 / α * Real.exp (α / 4 * ‖x‖ ^ 2) *
        Real.exp (-V 0 - inner ℝ (gradient V 0) x - α / 2 * ‖x‖ ^ 2) := by
        gcongr; linarith
    _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, inner_neg_left]
        congr 2; ring

theorem isProb_target (hV : UniformCurvature V) : IsProbabilityMeasure (target V) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  exact (KLAux.target_density h).1

theorem memLp_target (hV : UniformCurvature V) (i : Fin d) :
    MemLp (fun θ : Vec d => θ i) 2 (target V) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hc := h.contDiff.continuous
  have hZ : 0 < ∫ θ, Real.exp (-V θ) := integral_exp_pos (KLAux.integrable_exp_neg h)
  rw [memLp_two_iff_integrable_sq (by fun_prop), target,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (.of_forall fun _ => by simp)]
  have e : ∀ x : Vec d, (ENNReal.ofReal (Real.exp (-V x) / ∫ θ, Real.exp (-V θ))).toReal • x i ^ 2 =
      Real.exp (-V x) / (∫ θ, Real.exp (-V θ)) * x i ^ 2 := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp_rw [e]
  refine ((integrable_sq_exp h).div_const (∫ θ, Real.exp (-V θ))).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
  calc _ = x i ^ 2 * Real.exp (-V x) / ∫ θ, Real.exp (-V θ) := by ring
    _ ≤ _ := by gcongr

theorem volume_ac_target (hV : UniformCurvature V) : (volume : Measure (Vec d)) ≪ target V := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hc := h.contDiff.continuous
  have hZ : 0 < ∫ θ, Real.exp (-V θ) := integral_exp_pos (KLAux.integrable_exp_neg h)
  exact withDensity_absolutelyContinuous' (by fun_prop)
    (.of_forall fun z => (ENNReal.ofReal_pos.2 (by positivity)).ne')

/-- `vᵀ Σ_π w = Cov_π(vᵀθ, wᵀθ)`. -/
theorem dot_targetCov (hV : UniformCurvature V) (v w : Fin d → ℝ) :
    v ⬝ᵥ (targetCov V *ᵥ w) =
      cov[fun θ : Vec d => ∑ i, v i * θ i, fun θ => ∑ j, w j * θ j; target V] := by
  have := isProb_target hV
  rw [covariance_fun_sum_fun_sum (fun i => (memLp_target hV i).const_mul _)
    fun j => (memLp_target hV j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, targetCov, Matrix.of_apply, Finset.mul_sum,
    covariance_const_mul_left, covariance_const_mul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ConditionNumbersAux

/-- The mode of the target exists and is unique. -/
theorem existsUnique_mode (hV : UniformCurvature V) : ∃! x, IsMode V x := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hα := h.pos
  simp only [isMode_iff_le hV]
  obtain ⟨x, hx⟩ : ∃ x, ∀ y, V x ≤ V y := by
    refine hV.contDiff.continuous.exists_forall_le' 0 ?_
    have hr : ∀ᶠ y : Vec d in Filter.cocompact _, 2 * ‖gradient V 0‖ / α < ‖y‖ :=
      tendsto_norm_cocompact_atTop.eventually_gt_atTop _
    filter_upwards [hr] with y hy
    have h1 := h.taylor_lower 0 y
    rw [sub_zero] at h1
    have h2 := (abs_le.1 (abs_real_inner_le_norm (gradient V 0) y)).1
    rw [div_lt_iff₀ hα] at hy
    nlinarith [norm_nonneg y]
  refine ⟨x, hx, fun y hy => ?_⟩
  have h1 := h.taylor_lower x y
  rw [gradient_eq_zero hx, inner_zero_left] at h1
  have h2 : ‖y - x‖ ^ 2 ≤ 0 := by
    have := hy x
    by_contra hc
    have := mul_pos (half_pos hα) (not_le.1 hc)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h2 (sq_nonneg _))))

/-- First example of a covariant rule: the inverse Hessian at the target mode. -/
theorem mode_equivariant (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    {x x' : Vec d} (hx : IsMode V x) (hx' : IsMode (pullV V S b) x') :
    (hess V x)⁻¹.PosDef ∧ x' = act S⁻¹ (x - b) ∧
      (hess (pullV V S b) x')⁻¹ = S⁻¹ * (hess V x)⁻¹ * S⁻¹ᵀ ∧
      kappaRel (pullV V S b) (hess (pullV V S b) x')⁻¹ = kappaRel V (hess V x)⁻¹ := by
  have hW := uniformCurvature_pull hV hS b
  have h1 : IsMode (pullV V S b) (act S⁻¹ (x - b)) := (isMode_iff_le hW).2 fun y => by
    simp only [pullV, AffineAux.act_act_inv hS, add_sub_cancel]
    exact (isMode_iff_le hV).1 hx _
  have h2 : x' = act S⁻¹ (x - b) := (existsUnique_mode hW).unique hx' h1
  have h3 : (hess (pullV V S b) x')⁻¹ = S⁻¹ * (hess V x)⁻¹ * S⁻¹ᵀ := by
    rw [h2, hess_inv_pull hS hV.contDiff]
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  refine ⟨(MainAux.posDef_of_le (MainAux.one_posDef_smul h.pos) (h.bounds x).1).inv, h2, h3, ?_⟩
  rw [h3, (kappaRel_equivariant hV.contDiff hS b _).2.2]

/-- The target covariance is positive definite. -/
theorem targetCov_posDef (hV : UniformCurvature V) : (targetCov V).PosDef := by
  have := isProb_target hV
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, targetCov, Matrix.of_apply, star_trivial]
    exact covariance_comm _ _
  rw [star_trivial, dot_targetCov hV]
  have hL : MemLp (fun θ : Vec d => ∑ i, v i * θ i) 2 (target V) :=
    memLp_finsetSum _ fun i _ => (memLp_target hV i).const_mul _
  rw [covariance_self hL.aemeasurable]
  refine (variance_nonneg _ _).lt_of_ne fun h0 => ?_
  have h1 := volume_ac_target hV (ae_eq_integral_of_variance_eq_zero hL h0.symm)
  have h2 := (Continuous.ae_eq_iff_eq (volume : Measure (Vec d)) (by fun_prop)
    continuous_const).1 h1
  refine hv (funext fun i => ?_)
  have h3 := congrFun h2 (EuclideanSpace.single i 1)
  have h4 := congrFun h2 0
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at h4
  rw [← h4] at h3
  simpa [Pi.single_apply] using h3

/-- The target covariance transforms as a covariance. -/
theorem targetCov_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d) :
    targetCov (pullV V S b) = S⁻¹ * targetCov V * S⁻¹ᵀ := by
  have hW := uniformCurvature_pull hV hS b
  have := isProb_target hW
  have h1 : targetCov V = S * targetCov (pullV V S b) * Sᵀ := by
    ext i j
    have h2 := dot_targetCov hW (S i) (S j)
    have h3 : (S * targetCov (pullV V S b) * Sᵀ) i j =
        S i ⬝ᵥ (targetCov (pullV V S b) *ᵥ S j) := by
      rw [mul_assoc]; rfl
    rw [h3, h2, targetCov, Matrix.of_apply,
      ← AffineAux.target_pull hS hV.contDiff.continuous.measurable b, covariance_map_equiv]
    have hL : ∀ k, Integrable (fun θ : Vec d => ∑ l, S k l * θ l) (target (pullV V S b)) :=
      fun k => (memLp_finsetSum _ fun l _ =>
        (memLp_target hW l).const_mul _ : MemLp _ 2 _).integrable (by norm_num)
    have h4 : ∀ k, ((fun θ : Vec d => θ k) ∘ AffineAux.phi hS b) =
        fun z => b k + ∑ l, S k l * z l := fun k => funext fun z => by
      simp [AffineAux.phi_apply, AffineAux.act_apply]
    rw [h4, h4, covariance_const_add_left (hL i), covariance_const_add_right (hL j)]
  rw [h1, show S⁻¹ * (S * targetCov (pullV V S b) * Sᵀ) * S⁻¹ᵀ =
    (S⁻¹ * S) * targetCov (pullV V S b) * (Sᵀ * S⁻¹ᵀ) by simp only [mul_assoc],
    AffineAux.inv_mul hS, AffineAux.mul_invT hS, one_mul, mul_one]

/-- Second example of a covariant rule: the target covariance, so `κ_π` is affine invariant. -/
theorem kappa_targetCov_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) :
    kappaRel (pullV V S b) (targetCov (pullV V S b)) = kappaRel V (targetCov V) := by
  rw [targetCov_pull hV hS, (kappaRel_equivariant hV.contDiff hS b _).2.2]

/-- Third example of a covariant rule: `C⋆`, so `α_⋆`, `β_⋆` and `κ_⋆` are affine invariant. -/
theorem star_equivariant (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    {opt opt' : Param d} (ho : IsOptimal V opt) (ho' : IsOptimal (pullV V S b) opt') :
    opt'.2 = S⁻¹ * opt.2 * S⁻¹ᵀ ∧ alphaRel (pullV V S b) opt'.2 = alphaRel V opt.2 ∧
      betaRel (pullV V S b) opt'.2 = betaRel V opt.2 ∧
      kappaRel (pullV V S b) opt'.2 = kappaRel V opt.2 := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized (uniformCurvature_pull hV hS b)
  have h1 : opt'.2 = S⁻¹ * opt.2 * S⁻¹ᵀ :=
    congrArg Prod.snd (optimal_unique h ho' (isOptimal_pull hS hV.contDiff ho))
  rw [h1]
  exact ⟨rfl, kappaRel_equivariant hV.contDiff hS b _⟩

/-! ## `C⋆`-normalized coordinates -/

namespace ConditionNumbersAux

theorem isUnit_sqrt {C : Mat d} (hC : C.PosDef) : IsUnit (CFC.sqrt C).det :=
  (sqrt_posDef hC).det_pos.ne'.isUnit

theorem sqrt_factor {C : Mat d} (hC : C.PosDef) : CFC.sqrt C * (CFC.sqrt C)ᵀ = C :=
  OptimumAux.sqrt_mul_transpose hC

theorem optimal_normalized (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    IsOptimal (pullV V (CFC.sqrt opt.2) opt.1) (0, 1) := by
  have := isOptimal_pull (b := opt.1) (isUnit_sqrt ho.posDef) hV.contDiff ho
  rwa [SamplingAux.pullA_self ho.posDef] at this

/-- `C^{-1/2} M C^{-1/2}` is symmetric. -/
theorem conj_isSymm {C M : Mat d} (hC : C.PosDef) (hM : M.IsSymm) :
    ((CFC.sqrt C)⁻¹ * M * (CFC.sqrt C)⁻¹).IsSymm := by
  have h : ((CFC.sqrt C)⁻¹)ᵀ = (CFC.sqrt C)⁻¹ := posDef_isSymm (sqrt_posDef hC).inv
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h, hM.eq, mul_assoc]

/-- `c C ≼ M` and `M ≼ c C` in `C`-normalized coordinates. -/
theorem sqrt_conj_iff {C M : Mat d} (hC : C.PosDef) (c : ℝ) :
    (c • C ≤ M ↔ c • (1 : Mat d) ≤ (CFC.sqrt C)⁻¹ * M * (CFC.sqrt C)⁻¹) ∧
      (M ≤ c • C ↔ (CFC.sqrt C)⁻¹ * M * (CFC.sqrt C)⁻¹ ≤ c • (1 : Mat d)) := by
  have hT : (CFC.sqrt C)ᵀ = CFC.sqrt C := OptimumAux.sqrt_transpose hC
  have hu := isUnit_sqrt hC
  have e : (CFC.sqrt C)⁻¹ * (c • C) * (CFC.sqrt C)⁻¹ᵀ = c • 1 := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    nth_rw 2 [← sqrt_factor hC]
    rw [show (CFC.sqrt C)⁻¹ * (CFC.sqrt C * (CFC.sqrt C)ᵀ) * (CFC.sqrt C)⁻¹ᵀ =
      ((CFC.sqrt C)⁻¹ * CFC.sqrt C) * ((CFC.sqrt C)ᵀ * (CFC.sqrt C)⁻¹ᵀ) by simp only [mul_assoc],
      AffineAux.inv_mul hu, AffineAux.mul_invT hu, one_mul]
  have hT' : (CFC.sqrt C)⁻¹ᵀ = (CFC.sqrt C)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
  have h1 := AffineAux.conj_le_iff hu (A := c • C) (B := M)
  have h2 := AffineAux.conj_le_iff hu (A := M) (B := c • C)
  rw [e, hT'] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem spectrum_diag {U : Mat d} {w : Fin d → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) :
    spectrum ℝ (U * Matrix.diagonal w * Uᵀ) = Set.range w := by
  let u : (Mat d)ˣ := ⟨U, Uᵀ, h1, h2⟩
  rw [show U * Matrix.diagonal w * Uᵀ = u * Matrix.diagonal w * ↑u⁻¹ from rfl,
    spectrum.units_conjugate, spectrum_diagonal]

/-- `c I ≼ M` through the eigenvalues of `M`. -/
theorem le_spectrum_iff {M : Mat d} (hM : M.IsSymm) {c : ℝ} :
    (∀ x ∈ spectrum ℝ M, c ≤ x) ↔ c • (1 : Mat d) ≤ M := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hM
  rw [spectrum_diag h1 h2, smul_one_le_diag_iff h1 h2, Set.forall_mem_range]

/-- `M ≼ c I` through the eigenvalues of `M`. -/
theorem spectrum_le_iff {M : Mat d} (hM : M.IsSymm) {c : ℝ} :
    (∀ x ∈ spectrum ℝ M, x ≤ c) ↔ M ≤ c • (1 : Mat d) := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hM
  rw [spectrum_diag h1 h2, diag_le_smul_one_iff h1 h2, Set.forall_mem_range]

/-- The best Loewner constants of a symmetric matrix are its extreme eigenvalues. -/
theorem spectrum_extremes [NeZero d] {M : Mat d} (hM : M.IsSymm) :
    IsLeast (spectrum ℝ M) (sSup {c : ℝ | c • (1 : Mat d) ≤ M}) ∧
      IsGreatest (spectrum ℝ M) (sInf {c : ℝ | M ≤ c • (1 : Mat d)}) := by
  have hf : (spectrum ℝ M).Finite ∧ (spectrum ℝ M).Nonempty := by
    obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hM
    rw [spectrum_diag h1 h2]
    exact ⟨Set.finite_range w, Set.range_nonempty w⟩
  obtain ⟨x, hx, hx'⟩ := Set.exists_min_image _ id hf.1 hf.2
  obtain ⟨y, hy, hy'⟩ := Set.exists_max_image _ id hf.1 hf.2
  simp only [← le_spectrum_iff hM, ← spectrum_le_iff hM]
  have e1 : sSup {c : ℝ | ∀ x ∈ spectrum ℝ M, c ≤ x} = x :=
    IsGreatest.csSup_eq ⟨hx', fun c hc => hc x hx⟩
  have e2 : sInf {c : ℝ | ∀ x ∈ spectrum ℝ M, x ≤ c} = y :=
    IsLeast.csInf_eq ⟨hy', fun c hc => hc y hy⟩
  rw [e1, e2]
  exact ⟨⟨hx, hx'⟩, hy, hy'⟩

end ConditionNumbersAux

/-- `C⋆`-normalized coordinates `b = m⋆`, `S = C⋆^{1/2}`: here `â⋆ = (0, I)`, and the optimality
conditions become `E[∇V̂(Z)] = 0` and `E[∇²V̂(Z)] = I` for `Z ∼ N(0, I)`. -/
theorem normalized_optimum (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    pullA (CFC.sqrt opt.2) opt.1 opt = (0, 1) ∧
      IsOptimal (pullV V (CFC.sqrt opt.2) opt.1) (0, 1) ∧
      ∫ z, gradient (pullV V (CFC.sqrt opt.2) opt.1) z ∂stdG d = 0 ∧
      ∀ i j, ∫ z, hess (pullV V (CFC.sqrt opt.2) opt.1) z i j ∂stdG d = (1 : Mat d) i j := by
  have hoW := optimal_normalized hV ho
  obtain ⟨α, β, h⟩ := AffineAux.normalized
    (uniformCurvature_pull hV (isUnit_sqrt ho.posDef) opt.1)
  refine ⟨SamplingAux.pullA_self ho.posDef, hoW, ?_, LocalSpectralAux.integral_hess_entry h hoW⟩
  have h1 := (optimal_stationary h hoW).1
  rwa [score, LocalSpectralAux.law_std, neg_eq_zero] at h1

section Star

variable [NeZero d]

/-- `α_⋆ ≤ 1 ≤ β_⋆`. -/
theorem star_constants (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    alphaRel V opt.2 ≤ 1 ∧ 1 ≤ betaRel V opt.2 := by
  obtain ⟨h1, h2, -⟩ := kappaRel_factor hV.contDiff ho.posDef (sqrt_factor ho.posDef) opt.1
  rw [← h1, ← h2]
  exact LocalSpectralAux.rel_one (uniformCurvature_pull hV (isUnit_sqrt ho.posDef) opt.1)
    (optimal_normalized hV ho)

/-- (2.13): `lambdaMinRel C⋆ C₀` and `lambdaMaxRel C⋆ C₀` are the smallest and the largest
eigenvalue of `C⋆^{-1/2} C₀ C⋆^{-1/2}`. -/
theorem lambdaRel_eigenvalues {Cstar C : Mat d} (hC : Cstar.PosDef) (hC' : C.IsSymm) :
    IsLeast (spectrum ℝ ((CFC.sqrt Cstar)⁻¹ * C * (CFC.sqrt Cstar)⁻¹)) (lambdaMinRel Cstar C) ∧
      IsGreatest (spectrum ℝ ((CFC.sqrt Cstar)⁻¹ * C * (CFC.sqrt Cstar)⁻¹))
        (lambdaMaxRel Cstar C) := by
  have h := spectrum_extremes (conj_isSymm hC hC')
  simpa only [lambdaMinRel, lambdaMaxRel, (sqrt_conj_iff hC _).1, (sqrt_conj_iff hC _).2] using h

/-- For every `P ≻ 0`, `β_P⁻¹ P ≼ C⋆ ≼ α_P⁻¹ P`. -/
theorem star_sandwich (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {P : Mat d} (hP : P.PosDef) :
    (betaRel V P)⁻¹ • P ≤ opt.2 ∧ opt.2 ≤ (alphaRel V P)⁻¹ • P := by
  have hu := isUnit_sqrt hP
  obtain ⟨h1, h2⟩ := MainAux.optimal_bounds (normalized_pull hV hP 0)
    (isOptimal_pull (b := 0) hu hV.contDiff ho)
  have e : (pullA (CFC.sqrt P) 0 opt).2 = (CFC.sqrt P)⁻¹ * opt.2 * (CFC.sqrt P)⁻¹ := by
    rw [pullA, Matrix.transpose_nonsing_inv, OptimumAux.sqrt_transpose hP]
  rw [e] at h1 h2
  exact ⟨(sqrt_conj_iff hP _).1.2 h1, (sqrt_conj_iff hP _).2.2 h2⟩

/-- For every `P ≻ 0`, `C⋆^{1/2} ∇²V C⋆^{1/2}` lies between `κ_P⁻¹ I` and `κ_P I`. -/
theorem star_hess_bounds (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {P : Mat d} (hP : P.PosDef) (θ : Vec d) :
    (kappaRel V P)⁻¹ • (1 : Mat d) ≤ CFC.sqrt opt.2 * hess V θ * CFC.sqrt opt.2 ∧
      CFC.sqrt opt.2 * hess V θ * CFC.sqrt opt.2 ≤ kappaRel V P • (1 : Mat d) := by
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  have hβ := hα.trans_le hαβ
  obtain ⟨h1, h2⟩ := star_sandwich hV ho hP
  have hT : (CFC.sqrt opt.2)ᵀ = CFC.sqrt opt.2 := OptimumAux.sqrt_transpose ho.posDef
  have hu := isUnit_sqrt ho.posDef
  have h3 := inv_anti (hP.smul (inv_pos.2 hβ)) h1
  have h4 := inv_anti ho.posDef h2
  rw [KappaAux.smul_inv hP (inv_pos.2 hβ), inv_inv] at h3
  rw [KappaAux.smul_inv hP (inv_pos.2 hα), inv_inv] at h4
  have hκ : kappaRel V P = betaRel V P / alphaRel V P := rfl
  -- `κ_P⁻¹ C⋆⁻¹ ≼ ∇²V ≼ κ_P C⋆⁻¹`
  have h5 : (kappaRel V P)⁻¹ • opt.2⁻¹ ≤ hess V θ := by
    refine (MainAux.smul_mono_right h3 (inv_nonneg.2 (div_pos hβ hα).le)).trans ?_
    rw [smul_smul, inv_div, div_mul_cancel₀ _ hβ.ne']
    exact (hb θ).1
  have h6 : hess V θ ≤ kappaRel V P • opt.2⁻¹ := by
    refine le_trans ?_ (MainAux.smul_mono_right h4 (div_pos hβ hα).le)
    rw [smul_smul, hκ, div_mul_cancel₀ _ hα.ne']
    exact (hb θ).2
  have e : ∀ x : ℝ, (CFC.sqrt opt.2)ᵀ * (x • opt.2⁻¹) * CFC.sqrt opt.2 = x • 1 := fun x => by
    have h := inv_conj hu opt.2 x
    have e1 : (CFC.sqrt opt.2)⁻¹ * opt.2 * (CFC.sqrt opt.2)⁻¹ᵀ = 1 :=
      congrArg Prod.snd (SamplingAux.pullA_self ho.posDef)
    rw [← h, e1, inv_one]
  have h7 := conj_le (CFC.sqrt opt.2) h5
  have h8 := conj_le (CFC.sqrt opt.2) h6
  rw [e, hT] at h7 h8
  exact ⟨h7, h8⟩

/-- For every `P ≻ 0`: `κ_P⁻¹ ≤ α_⋆`, `β_⋆ ≤ κ_P`, hence `κ_⋆ ≤ κ_P²`. Taking `P = P_aff` gives
(2.14). -/
theorem kappa_star_le_sq (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {P : Mat d} (hP : P.PosDef) :
    (kappaRel V P)⁻¹ ≤ alphaRel V opt.2 ∧ betaRel V opt.2 ≤ kappaRel V P ∧
      kappaRel V opt.2 ≤ kappaRel V P ^ 2 := by
  have hT : (CFC.sqrt opt.2)ᵀ = CFC.sqrt opt.2 := OptimumAux.sqrt_transpose ho.posDef
  have hκ : 0 < kappaRel V P := one_pos.trans_le (KappaAux.one_le_kappaRel hV hP)
  obtain ⟨h1, h2⟩ := curvature_factor hV ho.posDef (sqrt_factor ho.posDef) 0
  have h3 : (kappaRel V P)⁻¹ ≤ alphaRel V opt.2 := h1.2 fun z => by
    rw [hess_pullV hV.contDiff, hT]; exact (star_hess_bounds hV ho hP _).1
  have h4 : betaRel V opt.2 ≤ kappaRel V P := h2.2 fun z => by
    rw [hess_pullV hV.contDiff, hT]; exact (star_hess_bounds hV ho hP _).2
  have hα := (curvature_rel hV ho.posDef).2.1
  refine ⟨h3, h4, ?_⟩
  rw [kappaRel, div_le_iff₀ hα]
  have h5 : 1 ≤ kappaRel V P * alphaRel V opt.2 := by
    rwa [inv_le_iff_one_le_mul₀' hκ] at h3
  nlinarith

end Star

/-! ## The estimates in the proof of Proposition 2.5 -/

namespace ConditionNumbersAux

theorem isUnit_det {C : Mat d} (hC : C.PosDef) : IsUnit C.det := hC.det_pos.ne'.isUnit

theorem inv_inv_posDef {C : Mat d} (hC : C.PosDef) : C⁻¹⁻¹ = C :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_det hC)

/-- `P^{1/2} H P^{1/2}` and `H^{1/2} P H^{1/2}` have the same spectrum. -/
theorem spectrum_swap {P H : Mat d} (hP : P.PosDef) (hH : H.PosDef) :
    spectrum ℝ (CFC.sqrt H * P * CFC.sqrt H) = spectrum ℝ (CFC.sqrt P * H * CFC.sqrt P) := by
  have h1 := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_sqrt hP)
  have h2 := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_sqrt hH)
  obtain ⟨u, hu⟩ := h2.mul h1
  have e : CFC.sqrt H * P * CFC.sqrt H = u * (CFC.sqrt P * H * CFC.sqrt P) * ↑u⁻¹ := by
    rw [Units.eq_mul_inv_iff_mul_eq, hu]
    nth_rw 1 [← sqrt_mul_sqrt hP]
    nth_rw 5 [← sqrt_mul_sqrt hH]
    simp only [mul_assoc]
  rw [e, spectrum.units_conjugate]

/-- `c P⁻¹ ≼ H` and `H ≼ c P⁻¹` through the eigenvalues of `H^{1/2} P H^{1/2}`. -/
theorem rel_iff_spectrum {P H : Mat d} (hP : P.PosDef) (hH : H.PosDef) (c : ℝ) :
    (c • P⁻¹ ≤ H ↔ ∀ x ∈ spectrum ℝ (CFC.sqrt H * P * CFC.sqrt H), c ≤ x) ∧
      (H ≤ c • P⁻¹ ↔ ∀ x ∈ spectrum ℝ (CFC.sqrt H * P * CFC.sqrt H), x ≤ c) := by
  have hT := OptimumAux.sqrt_transpose hP
  have hu := isUnit_sqrt hP
  have e : (CFC.sqrt P)ᵀ * (c • P⁻¹) * CFC.sqrt P = c • 1 := by
    rw [← inv_conj hu P c, show (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹ᵀ = 1 from
      congrArg Prod.snd (SamplingAux.pullA_self (a := (0, P)) hP), inv_one]
  have hs : (CFC.sqrt P * H * CFC.sqrt P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hT, (posDef_isSymm hH).eq,
      mul_assoc]
  rw [spectrum_swap hP hH, ← conj_iff hu, ← conj_iff hu (A := H), e, hT]
  exact ⟨(le_spectrum_iff hs).symm, (spectrum_le_iff hs).symm⟩

/-- `M ≼ ‖M‖_op I`. -/
theorem le_opNorm {M : Mat d} (hM : M.IsSymm) :
    M ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ • (1 : Mat d) := by
  refine (le_smul_one_iff hM).2 fun v => (real_inner_le_norm _ _).trans ?_
  have := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm v
  calc ‖v‖ * ‖act M v‖ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ * ‖v‖) := by
        gcongr; exact this
    _ = _ := by ring

/-- `H^{1/2} P H^{1/2} ≼ H^{1/2} Q H^{1/2} + β ‖P - Q‖_op I` when `H ≼ β I`. -/
theorem conj_perturb {P Q H : Mat d} (hP : P.PosDef) (hQ : Q.PosDef) (hH : H.PosDef) {β : ℝ}
    (hβ : H ≤ β • (1 : Mat d)) :
    CFC.sqrt H * P * CFC.sqrt H ≤ CFC.sqrt H * Q * CFC.sqrt H +
      (β * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)‖) • (1 : Mat d) := by
  have h1 := conj_le (CFC.sqrt H) (le_opNorm ((posDef_isSymm hP).sub (posDef_isSymm hQ)))
  rw [OptimumAux.sqrt_transpose hH, mul_smul_comm, smul_mul_assoc, mul_one, sqrt_mul_sqrt hH,
    mul_sub, sub_mul] at h1
  have h2 := MainAux.smul_mono_right hβ
    (norm_nonneg (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)))
  rw [smul_smul, mul_comm _ β] at h2
  exact sub_le_iff_le_add'.1 (h1.trans h2)

end ConditionNumbersAux

section Estimates

variable [NeZero d]

/-- `α_P` and `β_P` are the infimum and the supremum over `θ` of the eigenvalues of
`(∇²V(θ))^{1/2} P (∇²V(θ))^{1/2}`. -/
theorem rel_isGLB_eigenvalues (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    IsGLB (⋃ θ, spectrum ℝ (CFC.sqrt (hess V θ) * P * CFC.sqrt (hess V θ))) (alphaRel V P) ∧
      IsLUB (⋃ θ, spectrum ℝ (CFC.sqrt (hess V θ) * P * CFC.sqrt (hess V θ))) (betaRel V P) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hH : ∀ θ, (hess V θ).PosDef := fun θ =>
    MainAux.posDef_of_le (MainAux.one_posDef_smul h.pos) (h.bounds θ).1
  obtain ⟨h1, h2, -⟩ := KappaAux.extremes hV hP
  have e1 : ∀ c, (∀ θ, c • P⁻¹ ≤ hess V θ) ↔
      c ∈ lowerBounds (⋃ θ, spectrum ℝ (CFC.sqrt (hess V θ) * P * CFC.sqrt (hess V θ))) :=
    fun c => by
      simp only [(rel_iff_spectrum hP (hH _) c).1, mem_lowerBounds, Set.mem_iUnion]
      exact ⟨fun h x ⟨θ, hx⟩ => h θ x hx, fun h θ x hx => h x ⟨θ, hx⟩⟩
  have e2 : ∀ c, (∀ θ, hess V θ ≤ c • P⁻¹) ↔
      c ∈ upperBounds (⋃ θ, spectrum ℝ (CFC.sqrt (hess V θ) * P * CFC.sqrt (hess V θ))) :=
    fun c => by
      simp only [(rel_iff_spectrum hP (hH _) c).2, mem_upperBounds, Set.mem_iUnion]
      exact ⟨fun h x ⟨θ, hx⟩ => h θ x hx, fun h θ x hx => h x ⟨θ, hx⟩⟩
  exact ⟨⟨(e1 _).1 h1.1, fun c hc => h1.2 ((e1 c).2 hc)⟩,
    (e2 _).1 h2.1, fun c hc => h2.2 ((e2 c).2 hc)⟩

/-- `α_P ≤ β λ_min(P)`, `β_P ≥ α λ_max(P)` and `κ_P ≥ λ_max(P) / (κ_I λ_min(P))`, where `α`, `β`
are the best curvature constants and `l`, `L` the extreme eigenvalues of `P`. -/
theorem kappaRel_lower (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) {l L : ℝ}
    (hl : IsLeast (spectrum ℝ P) l) (hL : IsGreatest (spectrum ℝ P) L) :
    alphaRel V P ≤ betaRel V 1 * l ∧ alphaRel V 1 * L ≤ betaRel V P ∧
      L / (kappaRel V 1 * l) ≤ kappaRel V P := by
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  obtain ⟨hb1, hα1, hαβ1⟩ := curvature_rel hV (P := 1) Matrix.PosDef.one
  rw [CurvatureBounds, inv_one] at hb1
  have hβ1 := hα1.trans_le hαβ1
  have hs := posDef_isSymm hP
  have h1 : alphaRel V P / betaRel V 1 ≤ l := by
    refine (le_spectrum_iff hs).2 ?_ l hl.1
    have h := inv_anti (hP.inv.smul hα) ((hb 0).1.trans (hb1 0).2)
    rw [KappaAux.smul_inv hP.inv hα, inv_inv_posDef hP, MainAux.inv_smul_one hβ1] at h
    have h' := MainAux.smul_mono_right h hα.le
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, ← div_eq_mul_inv] at h'
  have h2 : L ≤ betaRel V P / alphaRel V 1 := by
    refine (spectrum_le_iff hs).2 ?_ L hL.1
    have hβ := hα.trans_le hαβ
    have h := inv_anti (MainAux.one_posDef_smul hα1) ((hb1 0).1.trans (hb 0).2)
    rw [KappaAux.smul_inv hP.inv hβ, inv_inv_posDef hP, MainAux.inv_smul_one hα1] at h
    have h' := MainAux.smul_mono_right h hβ.le
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, ← div_eq_mul_inv] at h'
  have hl0 : 0 < l := (div_pos hα hβ1).trans_le h1
  rw [div_le_iff₀ hβ1, mul_comm] at h1
  rw [le_div_iff₀ hα1, mul_comm] at h2
  refine ⟨h1, h2, ?_⟩
  have e : L / (kappaRel V 1 * l) = alphaRel V 1 * L / (betaRel V 1 * l) := by
    rw [kappaRel]; field_simp
  rw [e]
  exact div_le_div₀ (hα.le.trans hαβ) h2 hα h1

/-- `max (|α_P - α_Q|, |β_P - β_Q|) ≤ β ‖P - Q‖_op`. -/
theorem rel_lipschitz (hV : UniformCurvature V) {P Q : Mat d} (hP : P.PosDef) (hQ : Q.PosDef) :
    max |alphaRel V P - alphaRel V Q| |betaRel V P - betaRel V Q| ≤
      betaRel V 1 * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)‖ := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hH : ∀ θ, (hess V θ).PosDef := fun θ =>
    MainAux.posDef_of_le (MainAux.one_posDef_smul h.pos) (h.bounds θ).1
  have hb1 := (curvature_rel hV (P := 1) Matrix.PosDef.one).1
  rw [CurvatureBounds, inv_one] at hb1
  have hs : ∀ {P : Mat d}, P.PosDef → ∀ θ,
      (CFC.sqrt (hess V θ) * P * CFC.sqrt (hess V θ)).IsSymm := fun hP θ => by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      OptimumAux.sqrt_transpose (hH θ), (posDef_isSymm hP).eq, mul_assoc]
  have key : ∀ {P Q : Mat d}, P.PosDef → Q.PosDef →
      alphaRel V P - betaRel V 1 * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)‖ ≤
        alphaRel V Q ∧
      betaRel V P ≤
        betaRel V Q + betaRel V 1 * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)‖ := by
    intro P Q hP hQ
    have hp := fun θ => conj_perturb hP hQ (hH θ) (hb1 θ).2
    constructor
    · refine (KappaAux.extremes hV hQ).1.2 fun θ => (rel_iff_spectrum hQ (hH θ) _).1.2 <|
        (le_spectrum_iff (hs hQ θ)).2 ?_
      have h1 := (le_spectrum_iff (hs hP θ)).1
        ((rel_iff_spectrum hP (hH θ) _).1.1 ((curvature_rel hV hP).1 θ).1)
      rw [sub_smul]
      exact sub_le_iff_le_add.2 (h1.trans (hp θ))
    · refine (KappaAux.extremes hV hP).2.1.2 fun θ => (rel_iff_spectrum hP (hH θ) _).2.2 <|
        (spectrum_le_iff (hs hP θ)).2 ?_
      have h1 := (spectrum_le_iff (hs hQ θ)).1
        ((rel_iff_spectrum hQ (hH θ) _).2.1 ((curvature_rel hV hQ).1 θ).2)
      rw [add_smul]
      exact (hp θ).trans (add_le_add_left h1 _)
  obtain ⟨h1, h2⟩ := key hP hQ
  obtain ⟨h3, h4⟩ := key hQ hP
  rw [← neg_sub P Q, map_neg, norm_neg] at h3 h4
  refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- `κ_P` is continuous on the positive definite matrices. -/
theorem kappaRel_continuousOn (hV : UniformCurvature V) :
    ContinuousOn (kappaRel V) {P : Mat d | P.PosDef} := by
  have hc : Continuous fun M : Mat d => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M :=
    (LocalSpectralAux.actL d).continuous
  have key : ∀ f : Mat d → ℝ, (∀ P Q : Mat d, P.PosDef → Q.PosDef → |f P - f Q| ≤
      betaRel V 1 * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)‖) →
      ContinuousOn f {P : Mat d | P.PosDef} := fun f hf Q hQ => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun P hP => hf P Q hP hQ) ?_)
    have h1 : Continuous fun P : Mat d =>
        betaRel V 1 * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P - Q)‖ :=
      continuous_const.mul (hc.comp (continuous_id.sub continuous_const)).norm
    have h2 := h1.tendsto Q
    rw [sub_self, map_zero, norm_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact (key _ fun P Q hP hQ => (le_max_right _ _).trans (rel_lipschitz hV hP hQ)).div
    (key _ fun P Q hP hQ => (le_max_left _ _).trans (rel_lipschitz hV hP hQ))
    fun P hP => (curvature_rel hV hP).2.1.ne'

end Estimates

/-! ## Gaussian targets -/

namespace ConditionNumbersAux

theorem isGaussianTarget_pull (hV : Measurable V) (hG : IsGaussianTarget V) {S : Mat d}
    (hS : IsUnit S.det) (b : Vec d) : IsGaussianTarget (pullV V S b) := by
  obtain ⟨a, ha, e⟩ := hG
  refine ⟨pullA S b a, (pullA_posDef hS).2 ha,
    (AffineAux.phi hS b).map_measurableEquiv_injective ?_⟩
  rw [AffineAux.target_pull hS hV, e, AffineAux.coe_phi, law_pullA hS ha]

theorem rel_of_hess_one [NeZero d] {W : Vec d → ℝ} (h : ∀ z, hess W z = 1) :
    alphaRel W 1 = 1 ∧ betaRel W 1 = 1 := by
  have e1 : ∀ x : ℝ, x • (1 : Mat d) ≤ 1 ↔ x ≤ 1 := fun x => by simp
  have e2 : ∀ x : ℝ, (1 : Mat d) ≤ x • 1 ↔ 1 ≤ x := fun x => by simp
  constructor
  · simp only [alphaRel, h, inv_one, e1, forall_const]; exact csSup_Iic
  · simp only [betaRel, h, inv_one, e2, forall_const]; exact csInf_Ici

end ConditionNumbersAux

/-- A Gaussian target `N(μ, Q⁻¹)`: the potential `V(θ) = ½ (θ - μ)ᵀ Q (θ - μ) + c` satisfies
Assumption 2.1, its target is `N(μ, Q⁻¹)`, and `a⋆ = (μ, Q⁻¹)`. -/
theorem gaussian_potential {Q : Mat d} (hQ : Q.PosDef) {μ : Vec d} {c : ℝ}
    (hV : ∀ θ, V θ = inner ℝ (θ - μ) (act Q (θ - μ)) / 2 + c) :
    UniformCurvature V ∧ target V = law (μ, Q⁻¹) ∧ IsOptimal V (μ, Q⁻¹) := by
  have hR := isUnit_sqrt hQ
  have hRT : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := OptimumAux.sqrt_transpose hQ
  set b : Vec d := -act (CFC.sqrt Q) μ with hb
  have hW : ∀ θ, V θ = pullV (stdV d) (CFC.sqrt Q) b θ + c := fun θ => by
    have e : b + act (CFC.sqrt Q) θ = act (CFC.sqrt Q) (θ - μ) := by
      rw [AffineAux.act_sub, hb]; abel
    rw [hV, pullV, e, stdV, KLAux.norm_sq_act, hRT, sqrt_mul_sqrt hQ]
  have hU := uniformCurvature_pull (uniformCurvature_of stdV_normalized) hR b
  have hU' : UniformCurvature V := by
    obtain ⟨α, β, h1, h2, h3⟩ := hU.bounds
    have e : V = fun θ => pullV (stdV d) (CFC.sqrt Q) b θ + c := funext hW
    refine ⟨e ▸ hU.contDiff.add contDiff_const, α, β, h1, h2, fun θ => ?_⟩
    have e1 : hess V θ = hess (pullV (stdV d) (CFC.sqrt Q) b) θ := by
      have e2 : fderiv ℝ V = fderiv ℝ (pullV (stdV d) (CFC.sqrt Q) b) := by
        rw [e]; exact funext fun x => fderiv_add_const c
      rw [hess, e2]; rfl
    rw [e1]; exact h3 θ
  have hT : target V = target (pullV (stdV d) (CFC.sqrt Q) b) := by
    simp only [target, hW, neg_add, Real.exp_add, integral_mul_const]
    congr 1
    funext θ
    rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
  have hL : target V = law (μ, Q⁻¹) := by
    have h1 : pullA (CFC.sqrt Q) b (0, 1) = (μ, Q⁻¹) := by
      refine Prod.ext ?_ ?_
      · simp only [pullA, hb, sub_neg_eq_add, zero_add, AffineAux.act_inv_act hR]
      · rw [pullA, mul_one, Matrix.transpose_nonsing_inv, hRT, ← Matrix.mul_inv_rev,
          sqrt_mul_sqrt hQ]
    rw [hT]
    refine (AffineAux.phi hR b).map_measurableEquiv_injective ?_
    rw [AffineAux.target_pull hR stdV_normalized.contDiff.continuous.measurable,
      ← h1, AffineAux.coe_phi, law_pullA hR (a := (0, 1)) Matrix.PosDef.one,
      RemarksAux.target_stdV]
  refine ⟨hU', hL, hQ.inv, fun a _ => ?_⟩
  have := RemarksAux.isProb_law (μ, Q⁻¹)
  have : objective V (μ, Q⁻¹) = 0 := by
    rw [objective, hL, InformationTheory.klDiv_self, ENNReal.toReal_zero]
  rw [this]; exact ENNReal.toReal_nonneg

section Gaussian

variable [NeZero d]

/-- Every Gaussian target has `α_⋆ = β_⋆ = κ_⋆ = 1`, thus `κ_aff = κ_⋆ = 1`. -/
theorem gaussian_kappa (hV : UniformCurvature V) (hG : IsGaussianTarget V) {opt : Param d}
    (ho : IsOptimal V opt) :
    alphaRel V opt.2 = 1 ∧ betaRel V opt.2 = 1 ∧ kappaRel V opt.2 = 1 ∧ kappaAff V = 1 := by
  have hS := isUnit_sqrt ho.posDef
  obtain ⟨α, β, h⟩ := AffineAux.normalized (uniformCurvature_pull hV hS opt.1)
  obtain ⟨h1, h2, h3⟩ := kappaRel_factor hV.contDiff ho.posDef (sqrt_factor ho.posDef) opt.1
  obtain ⟨h4, h5⟩ := rel_of_hess_one (LocalSpectralAux.hess_eq_one h (optimal_normalized hV ho)
    (isGaussianTarget_pull hV.contDiff.continuous.measurable hG hS opt.1))
  rw [h1] at h4
  rw [h2] at h5
  have h6 : kappaRel V opt.2 = 1 := by rw [kappaRel, h4, h5, div_one]
  exact ⟨h4, h5, h6, le_antisymm (h6 ▸ kappaAff_le hV ho.posDef) (one_le_kappaAff hV)⟩

/-- For a Gaussian target `γ_⋆ = Λ_⋆ = 1`, in coordinates that are already `C⋆`-normalized. -/
theorem gaussian_gammaStar (hV : UniformCurvature V) (hG : IsGaussianTarget V)
    (ho : IsOptimal V (0, 1)) : gammaStar V = 1 ∧ lambdaStar V = 1 := by
  obtain ⟨-, -, -, h4⟩ := gaussian_kappa hV hG ho
  obtain ⟨h5, h6, h7, h8⟩ := spectral_comparison hV ho
  obtain ⟨-, h9, h10⟩ := gammaStar_le_one hV ho
  rw [h4] at h6 h8
  rw [inv_one] at h6
  exact ⟨le_antisymm h9 (h6.trans h5), le_antisymm (h7.trans h8) h10⟩

/-- For a Gaussian target `κ_aff = γ_⋆ = Λ_⋆ = 1`, with `γ_⋆`, `Λ_⋆` computed in
`C⋆`-normalized coordinates, and both exponents `2 / κ_aff` and `2 γ_⋆` equal `2`. -/
theorem gaussian_rates (hV : UniformCurvature V) (hG : IsGaussianTarget V) {opt : Param d}
    (ho : IsOptimal V opt) :
    kappaAff V = 1 ∧ gammaStar (pullV V (CFC.sqrt opt.2) opt.1) = 1 ∧
      lambdaStar (pullV V (CFC.sqrt opt.2) opt.1) = 1 ∧
      2 / kappaAff V = 2 ∧ 2 * gammaStar (pullV V (CFC.sqrt opt.2) opt.1) = 2 := by
  have hS := isUnit_sqrt ho.posDef
  obtain ⟨h1, h2⟩ := gaussian_gammaStar (uniformCurvature_pull hV hS opt.1)
    (isGaussianTarget_pull hV.contDiff.continuous.measurable hG hS opt.1) (optimal_normalized hV ho)
  rw [h1, h2, (gaussian_kappa hV hG ho).2.2.2]
  norm_num

/-- The Gaussian target `N(μ, Q⁻¹)` with its quadratic potential: `C⋆ = Q⁻¹`,
`κ_⋆ = κ_aff = 1` and `γ_⋆ = Λ_⋆ = 1`. -/
theorem gaussian_potential_rates {Q : Mat d} (hQ : Q.PosDef) {μ : Vec d} {c : ℝ}
    (hV : ∀ θ, V θ = inner ℝ (θ - μ) (act Q (θ - μ)) / 2 + c) :
    kappaRel V Q⁻¹ = 1 ∧ kappaAff V = 1 ∧ gammaStar (pullV V (CFC.sqrt Q⁻¹) μ) = 1 ∧
      lambdaStar (pullV V (CFC.sqrt Q⁻¹) μ) = 1 := by
  obtain ⟨hU, hL, ho⟩ := gaussian_potential hQ hV
  have hG : IsGaussianTarget V := ⟨(μ, Q⁻¹), hQ.inv, hL⟩
  obtain ⟨h1, h2, h3, -⟩ := gaussian_rates hU hG ho
  exact ⟨(gaussian_kappa hU hG ho).2.2.1, h1, h2, h3⟩

/-- Every non-Gaussian target has `2 γ_⋆ > 2 α_⋆ ≥ 2 / κ_aff`. -/
theorem nonGaussian_rate (hV : UniformCurvature V) (hG : ¬ IsGaussianTarget V) {opt : Param d}
    (ho : IsOptimal V opt) :
    2 / kappaAff V ≤ 2 * alphaRel V opt.2 ∧
      2 * alphaRel V opt.2 < 2 * gammaStar (pullV V (CFC.sqrt opt.2) opt.1) := by
  have hS := isUnit_sqrt ho.posDef
  have hW := uniformCurvature_pull hV hS opt.1
  have hoW := optimal_normalized hV ho
  have h1 := (kappaRel_factor hV.contDiff ho.posDef (sqrt_factor ho.posDef) opt.1).1
  have hG' : ¬ IsGaussianTarget (pullV V (CFC.sqrt opt.2) opt.1) := fun h => hG <| by
    have h2 := isGaussianTarget_pull hW.contDiff.continuous.measurable h
      (Matrix.isUnit_nonsing_inv_det _ hS) (act (CFC.sqrt opt.2)⁻¹ (-opt.1))
    have e : pullV (pullV V (CFC.sqrt opt.2) opt.1) (CFC.sqrt opt.2)⁻¹
        (act (CFC.sqrt opt.2)⁻¹ (-opt.1)) = V := funext fun θ => by
      rw [pullV, pullV, AffineAux.act_add, AffineAux.act_act_inv hS, AffineAux.act_act_inv hS]
      congr 1; abel
    rwa [e] at h2
  have h2 := (spectral_comparison hW hoW).2.1
  have h3 := gammaStar_gt hW hoW hG'
  rw [kappaAff_pull hV hS, h1] at h2
  rw [h1] at h3
  rw [div_eq_mul_inv]
  constructor <;> linarith

end Gaussian

end FisherRaoGVI
