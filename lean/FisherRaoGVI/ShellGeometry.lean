module

public import FisherRaoGVI.ShellDefs
public import FisherRaoGVI.ShellRadial
public import FisherRaoGVI.ShellPotential
public import FisherRaoGVI.LocalSpectral
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Appendix D.4: the bump, the profile and the geometry of the shell

The properties of `φ`, `ψ`, `U_σ` claimed in the setup, the displacement induced by the directions
(D.16), the mixture formula for `A_σ`, `ω²/h ≍ √(ℓ/k)` and the log-concavity of `f_k`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

open ShellExampleAux ShellPotentialAux

/-! ### The bump and the profile -/

/-- `φ` is smooth, nonnegative, supported on `[-1, 1]`, has unit integral, and is bounded below by a
positive constant on `[-1/2, 1/2]`. -/
theorem shellBump_spec : ContDiff ℝ (⊤ : ℕ∞) shellBump ∧ (∀ u, 0 ≤ shellBump u) ∧
    tsupport shellBump ⊆ Set.Icc (-1) 1 ∧ ∫ u, shellBump u = 1 ∧
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), m ≤ shellBump u := by
  have hZ := Zb_pos
  refine ⟨ph_contDiff.div_const _, fun u => div_nonneg (ph_nonneg u) hZ.le, ?_, ?_, Zb⁻¹,
    inv_pos.2 hZ, fun u hu => ?_⟩
  · refine closure_minimal (fun u hu => ?_) isClosed_Icc
    by_contra h
    refine hu ?_
    rw [shellBump, ph_zero, zero_div]
    by_contra h1
    exact h (abs_le.1 (not_le.1 h1).le)
  · simp only [shellBump]
    rw [integral_div]; exact div_self hZ.ne'
  · rw [shellBump, ph_one (abs_le.2 hu), one_div]; exact le_rfl

/-- `ψ'` is the derivative of `ψ`. -/
theorem shellProfile_hasDerivAt {ω : ℝ} (hω : 0 < ω) (v : ℝ) :
    HasDerivAt (shellProfile ω) (shellSlope ω v) v := by
  have h := (((ph2_hasDerivAt (ω * v)).comp v ((hasDerivAt_id v).const_mul ω)).div_const
    ω).div_const Zb
  rw [show shellProfile ω = fun v => ph2 (ω * v) / ω / Zb from funext (shellProfile_eq hω.ne')]
  refine h.congr_deriv ?_
  rw [shellSlope_eq]; field_simp

/-- `ψ''` is the derivative of `ψ'`. -/
theorem shellSlope_hasDerivAt (ω v : ℝ) : HasDerivAt (shellSlope ω) (shellCurv ω v) v := by
  have h := ((ph1_hasDerivAt (ω * v)).comp v ((hasDerivAt_id v).const_mul ω)).div_const Zb
  rw [show shellSlope ω = fun v => ph1 (ω * v) / Zb from funext (shellSlope_eq ω)]
  refine h.congr_deriv ?_
  rw [shellCurv_eq]; ring

/-- `ψ` is nondecreasing. -/
theorem shellProfile_monotone {ω : ℝ} (hω : 0 < ω) : Monotone (shellProfile ω) :=
  monotone_of_deriv_nonneg (fun v => (shellProfile_hasDerivAt hω v).differentiableAt) fun v => by
    rw [(shellProfile_hasDerivAt hω v).deriv]; exact shellSlope_nonneg ω v

/-- `ψ` is convex. -/
theorem shellProfile_convexOn {ω : ℝ} (hω : 0 < ω) : ConvexOn ℝ Set.univ (shellProfile ω) := by
  have h : deriv (shellProfile ω) = shellSlope ω :=
    funext fun v => (shellProfile_hasDerivAt hω v).deriv
  refine Monotone.convexOn_univ_of_deriv
    (fun v => (shellProfile_hasDerivAt hω v).differentiableAt) ?_
  rw [h]
  exact monotone_of_deriv_nonneg (fun v => (shellSlope_hasDerivAt ω v).differentiableAt) fun v => by
    rw [(shellSlope_hasDerivAt ω v).deriv]; exact shellCurv_nonneg hω.le v

/-- `ψ''` vanishes off the shell `|v| < 1/ω`. -/
theorem shellCurv_eq_zero {ω v : ℝ} (hω : 0 < ω) (hv : 1 / ω ≤ |v|) : shellCurv ω v = 0 := by
  rw [shellCurv_eq, ph_zero, mul_zero, zero_div]
  rwa [abs_mul, abs_of_pos hω, ← div_le_iff₀' hω]

/-! ### Convexity of `U_σ` -/

/-- `(x, y) ↦ r(y)` is convex. -/
theorem rad_convexOn (k : ℕ) : ConvexOn ℝ Set.univ (rad : Vec (k + 1) → ℝ) := by
  have h (θ : Vec (k + 1)) : rad θ =
      ‖θ + (√(k : ℝ) - θ 0) • (EuclideanSpace.single 0 1 : Vec (k + 1))‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ShellExampleAux.norm_sq_eq, rad]
    congr 2
    · simp
    · simp [q, Fin.succ_ne_zero]
  refine ⟨convex_univ, fun θ _ η _ a b ha hb hab => ?_⟩
  rw [h, h θ, h η, smul_eq_mul, smul_eq_mul, ← Real.norm_of_nonneg ha, ← Real.norm_of_nonneg hb,
    ← norm_smul, ← norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show √(k : ℝ) - (a * θ 0 + b * η 0) = a * (√k - θ 0) + b * (√k - η 0) by
    linear_combination (-√(k : ℝ)) * hab]
  module

section shell
variable {k : ℕ} [NeZero k] {h σ : ℝ}

/-- `U_σ` is convex. -/
theorem shellU_convexOn (hh : 0 ≤ h) (σ : ℝ) : ConvexOn ℝ Set.univ (shellU (k := k) h σ) := by
  have hω := hazard_pos (k := k) hh
  refine ⟨convex_univ, fun θ _ η _ a b ha hb hab => ?_⟩
  refine (shellProfile_monotone hω ?_).trans
    ((shellProfile_convexOn hω).2 trivial trivial ha hb hab)
  have h1 := (rad_convexOn k).2 (x := θ) (y := η) trivial trivial ha hb hab
  simp only [shellCoord, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at h1 ⊢
  linear_combination h1 + shellRadius k h * hab

/-- The rank-one part of `∇²U_σ` is supported on the shell `|r(y) - r₀ + σ x| ≤ 1/ω`. -/
theorem shellU_hess_off_shell (hh : 0 ≤ h) {θ : Vec (k + 1)}
    (hθ : 1 / hazard k h ≤ |shellCoord h σ θ|) :
    hess (shellU h σ) θ = shellSlope (hazard k h) (shellCoord h σ θ) • radHess θ := by
  rw [shellU_hess hh, shellCurv_eq_zero (hazard_pos hh) hθ, zero_smul, zero_add]

/-! ### The directions (D.16) -/

namespace ShellGeometryAux

omit [NeZero k] in
theorem act_shellX (θ : Vec (k + 1)) : act (shellX k) θ 0 = 0 ∧
    ∀ i : Fin k, act (shellX k) θ i.succ = θ i.succ / √k := by
  refine ⟨?_, fun i => ?_⟩
  · rw [show shellX k = matX k from rfl, act_matX, Fin.cons_zero, zero_mul]
  · rw [show shellX k = matX k from rfl, act_matX, Fin.cons_succ]; ring

omit [NeZero k] in
theorem act_smul_left {d : ℕ} (c : ℝ) (A : Mat d) (v : Vec d) : act (c • A) v = c • act A v := by
  simp [act]

theorem rad_differentiable : Differentiable ℝ (rad : Vec (k + 1) → ℝ) :=
  ((contDiff_const.add q_contDiff).sqrt fun θ => by
    rw [← rad_sq]; exact (pow_pos (rad_pos θ) 2).ne').differentiable (n := (⊤ : ℕ∞)) (by simp)

end ShellGeometryAux

open ShellGeometryAux

open scoped Matrix.Norms.L2Operator in
/-- Along `(m, C) = (t u, I + t X)` the sample `m + C^{1/2} z` moves with velocity `u + X z / 2`. -/
theorem sample_displacement {d : ℕ} (u : Vec d) {X : Mat d} (hX : Xᵀ = X) (z : Vec d) :
    HasDerivAt (fun t : ℝ => t • u + act (CFC.sqrt (1 + t • X)) z)
      (u + act ((2⁻¹ : ℝ) • X) z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • Tan.mk u X) (Tan.mk u X) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Tan.mk u X)
  have hR : HasFDerivAt (fun ξ : Tan d => CFC.sqrt (1 + ξ.mat))
      ((2⁻¹ : ℝ) • LocalSpectralAux.matL d) ((0 : ℝ) • Tan.mk u X) := by
    rw [zero_smul]; exact LocalSpectralAux.root_deriv.snd
  have h2 := ((LocalSpectralAux.actL d).flip z).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hR.comp_hasDerivAt (0 : ℝ) h1)
  have h3 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  refine ((h3.add h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · change u + act ((2⁻¹ : ℝ) • (Tan.mk u X).mat) z = _
    rw [Tan.mat_mk hX]
  · change _ = t • u + act (CFC.sqrt (1 + t • (Tan.mk u X).mat)) z
    rw [Tan.mat_mk hX]

omit [NeZero k] in
/-- `(0, X_k)` induces the sample displacement `(0, y / (2√k))`. -/
theorem shellX_displacement (θ : Vec (k + 1)) : act ((2⁻¹ : ℝ) • shellX k) θ 0 = 0 ∧
    ∀ i : Fin k, act ((2⁻¹ : ℝ) • shellX k) θ i.succ = θ i.succ / (2 * √k) := by
  obtain ⟨h1, h2⟩ := act_shellX θ
  refine ⟨?_, fun i => ?_⟩ <;> rw [act_smul_left, PiLp.smul_apply, smul_eq_mul]
  · rw [h1, mul_zero]
  · rw [h2]; ring

/-- The radial displacement induced by `X_k` is `‖y‖² / (2√k r(y))`. -/
theorem shellX_radial_displacement (θ : Vec (k + 1)) :
    fderiv ℝ rad θ (act ((2⁻¹ : ℝ) • shellX k) θ) = q θ θ / (2 * √k * rad θ) := by
  rw [fderiv_of_line rad_differentiable (line_rad θ _), ← div_div]
  congr 1
  simp only [q, (shellX_displacement θ).2, Finset.sum_div, mul_div_assoc]

/-- The normal `(σ, y / r(y))` is the gradient of the shell coordinate `r(y) - r₀ + σ x`. -/
theorem shellCoord_fderiv (θ v : Vec (k + 1)) :
    fderiv ℝ (shellCoord h σ) θ v = shellNormal σ θ ⬝ᵥ v.ofLp := by
  have hd : Differentiable ℝ (shellCoord (k := k) h σ) := by
    have := rad_differentiable (k := k)
    unfold shellCoord
    fun_prop
  rw [fderiv_of_line hd (((line_rad θ v).sub_const _).add ((line_zero θ v).const_mul σ)),
    dotProduct, Fin.sum_univ_succ, add_comm]
  simp only [shellNormal, Fin.cons_zero, Fin.cons_succ, q, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The shell-normal component of `2u + X_k (x, y)` is
`(r² - k) / (√k r) - (r₀² - k) / (√k r₀)`. -/
theorem shellNormal_shellDir (hσ : σ ≠ 0) (θ : Vec (k + 1)) :
    shellNormal σ θ ⬝ᵥ ((2 : ℝ) • shellDir k h σ + act (shellX k) θ).ofLp =
      (rad θ ^ 2 - k) / (√k * rad θ) - (shellRadius k h ^ 2 - k) / (√k * shellRadius k h) := by
  obtain ⟨h1, h2⟩ := act_shellX θ
  have hr := rad_pos θ
  rw [dotProduct, Fin.sum_univ_succ, rad_sq, add_sub_cancel_left, q, Finset.sum_div]
  simp only [shellNormal, Fin.cons_zero, Fin.cons_succ, PiLp.add_apply, PiLp.smul_apply, h1, h2,
    shellDir, smul_eq_mul, PiLp.single_apply, if_true, Fin.succ_ne_zero, if_false]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_zero, zero_add, div_mul_div_comm, mul_comm (rad θ)]
  · field_simp; ring

/-- At `x = 0`, `r(y) = r₀` the sample displacement of `(u, X_k)` is tangent to the shell centerline
`r(y) - r₀ + σ x = 0`, and that of `(0, X_k)` is transverse. -/
theorem shellDir_tangent (hh : 0 ≤ h) (hσ : σ ≠ 0) {θ : Vec (k + 1)} (h0 : θ 0 = 0)
    (hθ : rad θ = shellRadius k h) : shellCoord h σ θ = 0 ∧
      fderiv ℝ (shellCoord h σ) θ (shellDir k h σ + act ((2⁻¹ : ℝ) • shellX k) θ) = 0 ∧
      0 < fderiv ℝ (shellCoord h σ) θ (act ((2⁻¹ : ℝ) • shellX k) θ) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hr := radius_pos (k := k) hh
  refine ⟨by rw [shellCoord, hθ, h0]; ring, ?_, ?_⟩
  · have h1 := shellNormal_shellDir (h := h) hσ θ
    rw [hθ, sub_self] at h1
    rw [show shellDir k h σ + act ((2⁻¹ : ℝ) • shellX k) θ =
      (2⁻¹ : ℝ) • ((2 : ℝ) • shellDir k h σ + act (shellX k) θ) by
        rw [act_smul_left, smul_add, smul_smul]; norm_num,
      map_smul, shellCoord_fderiv, h1, smul_zero]
  · obtain ⟨h1, h2⟩ := shellX_displacement θ
    have h3 : fderiv ℝ (shellCoord h σ) θ (act ((2⁻¹ : ℝ) • shellX k) θ) =
        q θ θ / (2 * √k * rad θ) := by
      rw [← shellX_radial_displacement, shellCoord_fderiv,
        fderiv_of_line rad_differentiable (line_rad θ _), dotProduct, Fin.sum_univ_succ, h1,
        mul_zero, zero_add, q, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [shellNormal, Fin.cons_succ]; ring
    have h4 : 0 < q θ θ := by
      have h5 := rad_sq θ
      rw [hθ, radius_sq hh] at h5
      linarith
    rw [h3, hθ]
    positivity

/-! ### The mixture formula for `A_σ` -/

/-- `A_σ = ∫_{-1/ω}^{1/ω} ψ''(v) E[f_r(r₀ + v - σ T)] dv`. -/
theorem shellA_mixture (hk : 2 ≤ k) (hh : 0 ≤ h) (σ : ℝ) : shellA k h σ =
    ∫ v in (-(1 / hazard k h))..(1 / hazard k h), shellCurv (hazard k h) v *
      ∫ t, radDens k (shellRadius k h + v - σ * t) ∂gaussianReal 0 1 := by
  have hω := hazard_pos (k := k) hh
  set ω := hazard k h
  set r₀ := shellRadius k h
  have hc : Continuous (shellCurv ω) := by
    rw [show shellCurv ω = fun v => ω * ph (ω * v) / Zb from funext (shellCurv_eq ω)]
    have := ph_contDiff.continuous
    fun_prop
  have hf := radDens_measurable k
  set F : ℝ × ℝ → ℝ := fun p => shellCurv ω p.1 * radDens k (r₀ + p.1 - σ * p.2) with hF
  have hFm : Measurable F := (hc.measurable.comp measurable_fst).mul (hf.comp (by fun_prop))
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (shellCurv_nonneg hω.le _) (radDens_nonneg k _)
  have hC0 : ∀ θ : Vec (k + 1), 0 ≤ shellCurv ω (shellCoord h σ θ) := fun θ =>
    shellCurv_nonneg hω.le _
  have hi : Integrable (fun θ : Vec (k + 1) => shellCurv ω (shellCoord h σ θ)) (stdG (k + 1)) := by
    refine (((ph_int (k := k) (l := ω) (r₀ := r₀) (σ := σ)).const_mul ω).div_const Zb).congr
      (.of_forall fun θ => (shellCurv_eq _ _).symm)
  have hG : Measurable (Function.uncurry fun t v : ℝ =>
      ENNReal.ofReal (shellCurv ω (v - r₀ + σ * t))) :=
    (hc.measurable.comp (by fun_prop)).ennreal_ofReal
  have key : ∫⁻ θ : Vec (k + 1), ENNReal.ofReal (shellCurv ω (shellCoord h σ θ)) ∂stdG (k + 1) =
      ∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod (gaussianReal 0 1)) := by
    refine (lintegral_split hf (ShellRadialAux.rad_law hk) hG).trans ?_
    rw [lintegral_prod_symm _ hFm.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_add_right_eq_self _ (r₀ - σ * t)]
    refine lintegral_congr fun v => ?_
    rw [mul_comm, ← ENNReal.ofReal_mul (shellCurv_nonneg hω.le _), hF]
    simp only
    congr 3 <;> ring
  have hFi : Integrable F (volume.prod (gaussianReal 0 1)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF0), ← key]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall hC0)).1 hi.2
  have h1 : shellA k h σ = ∫ p, F p ∂(volume.prod (gaussianReal 0 1)) := by
    rw [shellA, integral_eq_lintegral_of_nonneg_ae (.of_forall hC0) hi.1, key,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hFm.aestronglyMeasurable]
  rw [h1, integral_prod _ hFi, intervalIntegral.integral_eq_integral_of_support_subset]
  · simp only [hF, integral_const_mul]
  · intro v hv
    have h2 : |v| < 1 / ω := by
      by_contra h3
      exact hv (by simp only [shellCurv_eq_zero hω (not_lt.1 h3), zero_mul])
    exact ⟨(abs_lt.1 h2).1, (abs_lt.1 h2).2.le⟩

end shell

/-- `ω² / h ≍ √(ℓ / k)`. -/
theorem hazard_sq_scale {c l h : ℝ} {k : ℕ} (hc : 1 ≤ c) (R : RadialBounds c k l h) :
    Comparable (c ^ 3) (hazard k h ^ 2 / h) √(l / k) := by
  have hc0 : 0 < c := by linarith
  have hh := R.h_pos
  obtain ⟨h1, h2⟩ := R.h_scale
  obtain ⟨h3, h4⟩ := R.hazard_scale
  have ht : 0 < √(k * l) := by
    by_contra h
    nlinarith
  have hk0 : (0 : ℝ) < k := by
    refine (Nat.cast_nonneg k).lt_of_ne fun h => ?_
    rw [← h, zero_mul, Real.sqrt_zero] at ht
    exact ht.false
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hq0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have he : √(l / k) = √(k * l) / k := by
    rw [show l / k = k * l / k ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hk0.le]
  have hw : 0 ≤ hazard k h := le_trans (by positivity) h3
  rw [he]
  constructor
  · calc √(k * l) / k / c ^ 3 = √(k * l) / c / (k * c ^ 2) := by field_simp
      _ ≤ h / (k * c ^ 2) := by gcongr
      _ = (h / √k / c) ^ 2 / h := by nth_rewrite 1 [← hq]; field_simp
      _ ≤ _ := by gcongr
  · calc hazard k h ^ 2 / h ≤ (c * (h / √k)) ^ 2 / h := by gcongr
      _ = c ^ 2 * h / k := by rw [mul_pow, div_pow, hq]; field_simp
      _ ≤ c ^ 2 * (c * √(k * l)) / k := by gcongr
      _ = _ := by ring

/-- `f_k` is log-concave for `k ≥ 2`: `(log f_k)''(v) = -(k - 2) / (2 v²) ≤ 0` on `(0, ∞)`. -/
theorem chiSqDens_logConcave {k : ℕ} (hk : 2 ≤ k) :
    (∀ v : ℝ, 0 < v → deriv (deriv fun v => Real.log (chiSqDens k v)) v =
      -((k - 2) / (2 * v ^ 2))) ∧
    ConcaveOn ℝ (Set.Ioi 0) fun v => Real.log (chiSqDens k v) := by
  have hk2 : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hG := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k / 2)
  constructor
  · intro v hv
    have h1 : (deriv fun v => Real.log (chiSqDens k v)) =ᶠ[nhds v]
        fun x => (k / 2 - 1) * x⁻¹ - 1 / 2 := by
      filter_upwards [lt_mem_nhds hv] with x hx
      rw [← neg_eq_iff_eq_neg.2 (neg_deriv_log_chiSqDens (by omega) hx).symm]
      field_simp; ring
    rw [h1.deriv_eq, (((hasDerivAt_inv hv.ne').const_mul _).sub_const _).deriv]
    field_simp
  · have h1 : ConcaveOn ℝ (Set.Ioi 0) fun v : ℝ => (k / 2 - 1) * Real.log v + (-1 / 2) * v +
        -Real.log (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2)) :=
      ((strictConcaveOn_log_Ioi.concaveOn.smul (by linarith : (0 : ℝ) ≤ k / 2 - 1)).add
        ((LinearMap.mulLeft ℝ (-1 / 2 : ℝ)).concaveOn (convex_Ioi 0))).add_const _
    refine h1.congr fun v hv => ?_
    have hv : 0 < v := hv
    rw [chiSqDens, if_pos hv, Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hv _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow hv]
    ring

end FisherRaoGVI
