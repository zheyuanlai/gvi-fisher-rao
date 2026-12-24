module

public import FisherRaoGVI.ShellDefs
public import FisherRaoGVI.Stochastic
public import Mathlib.Tactic

/-! # Appendix D.4: calculus, moments and tuning of the shell potential -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

open ShellExampleAux

namespace ShellPotentialAux

variable {k : ℕ} {h σ : ℝ}

/-! ### The normalizing constant of the bump and the profile -/

/-- The normalizing constant `Z` of the bump. -/
noncomputable def Zb : ℝ := ∫ w, ph w

theorem ph_integrable : Integrable ph :=
  ph_contDiff.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport

theorem integral_Iic_ph (u : ℝ) : ∫ w in Set.Iic u, ph w = ph1 u := by
  have h := intervalIntegral.integral_Iic_sub_Iic (a := -1) (b := u) ph_integrable.integrableOn
    ph_integrable.integrableOn
  rw [setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic (-1)) fun x hx => ph_zero (by
    have hx : x ≤ -1 := hx
    rw [abs_of_nonpos (by linarith)]; linarith), sub_zero] at h
  exact h

theorem Zb_eq : Zb = ph1 1 := by
  rw [← integral_Iic_ph, setIntegral_eq_integral_of_forall_compl_eq_zero]; · rfl
  exact fun x hx => ph_zero ((not_le.1 hx).le.trans (le_abs_self x))

theorem ph1_eq_Zb {u : ℝ} (hu : 1 ≤ u) : ph1 u = Zb := by
  rw [← integral_Iic_ph, setIntegral_eq_integral_of_forall_compl_eq_zero]; · rfl
  exact fun x hx => ph_zero (hu.trans ((not_le.1 hx).le.trans (le_abs_self x)))

theorem Zb_le : Zb ≤ 2 := Zb_eq.trans_le (ph1_le 1)

theorem one_le_Zb : 1 ≤ Zb := by
  have h1 : ∫ w in (-(1 / 2) : ℝ)..(1 / 2), ph w = 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 1)]
    · norm_num
    · intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact ph_one (abs_le.2 hs)
  rw [Zb_eq, ph1]
  refine h1.symm.trans_le ?_
  exact intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    (.of_forall fun x => ph_nonneg x) (ph_contDiff.continuous.intervalIntegrable _ _)

theorem Zb_pos : 0 < Zb := zero_lt_one.trans_le one_le_Zb

/-- `ph1 (-1/2) > 0`: `ψ'` is bounded below on the event `good`. -/
noncomputable def cb : ℝ := ph1 (-(1 / 2))

theorem cb_pos : 0 < cb := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (ph_contDiff.continuous.intervalIntegrable _ _) (fun x hx => ?_) (by norm_num)
  exact bump.pos_of_mem_ball (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨hx.1, hx.2.trans (by norm_num [bump])⟩)

theorem shellSlope_eq (ω v : ℝ) : shellSlope ω v = ph1 (ω * v) / Zb := by
  rw [shellSlope]; simp only [shellBump]
  rw [integral_div, integral_Iic_ph]; rfl

theorem shellCurv_eq (ω v : ℝ) : shellCurv ω v = ω * ph (ω * v) / Zb := by
  rw [shellCurv, shellBump, mul_div_assoc]; rfl

theorem shellProfile_eq {ω : ℝ} (hω : ω ≠ 0) (v : ℝ) : shellProfile ω v = ph2 (ω * v) / ω / Zb := by
  rw [shellProfile]; simp only [shellSlope_eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left ph1 hω, mul_zero, ph2,
    smul_eq_mul, inv_mul_eq_div]

/-! ### Positivity of the hazard rate -/

theorem radius_sq (hh : 0 ≤ h) : shellRadius k h ^ 2 = 2 * k + h := Real.sq_sqrt (by positivity)

theorem radius_gt [NeZero k] (hh : 0 ≤ h) : √(k : ℝ) < shellRadius k h := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  exact Real.sqrt_lt_sqrt this.le (by linarith)

theorem radius_pos [NeZero k] (hh : 0 ≤ h) : 0 < shellRadius k h :=
  (Real.sqrt_nonneg _).trans_lt (radius_gt hh)

theorem chiSqDens_nonneg (k : ℕ) (v : ℝ) : 0 ≤ chiSqDens k v := by
  rw [chiSqDens]; split_ifs with hv
  · have : 0 ≤ Real.Gamma ((k : ℝ) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
    positivity
  · exact le_rfl

theorem radDens_nonneg (k : ℕ) (v : ℝ) : 0 ≤ radDens k v := by
  rw [radDens]; split_ifs with hv
  · exact mul_nonneg (by linarith [(Real.sqrt_nonneg (k : ℝ)).trans hv.le]) (chiSqDens_nonneg _ _)
  · exact le_rfl

theorem radDens_measurable (k : ℕ) : Measurable (radDens k) := by
  have h1 : Measurable (chiSqDens k) := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    fun_prop
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have := h1.comp (by fun_prop : Measurable fun v : ℝ => v ^ 2 - (k : ℝ))
  exact (measurable_const.mul measurable_id).mul this

theorem radDens_pos [NeZero k] (hh : 0 ≤ h) : 0 < radDens k (shellRadius k h) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have h1 : (0 : ℝ) < shellRadius k h ^ 2 - k := by rw [radius_sq hh]; linarith
  rw [radDens, if_pos (radius_gt hh), chiSqDens, if_pos h1]
  have h2 := radius_pos (k := k) hh
  have h3 : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

instance (d : ℕ) : (stdG d).IsOpenPosMeasure := by
  have h0 : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have e : (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)) = stdG d := map_pi_eq_stdGaussian
  rw [← e]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).surjective

theorem tailProb_pos [NeZero k] (h : ℝ) : 0 < tailProb k h := by
  have ho : IsOpen {y : Vec k | shellRadius k h < √(k + ‖y‖ ^ 2)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hne : {y : Vec k | shellRadius k h < √(k + ‖y‖ ^ 2)}.Nonempty := by
    refine ⟨EuclideanSpace.single 0 (|shellRadius k h| + 1), ?_⟩
    rw [Set.mem_ofPred_eq, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    refine Real.lt_sqrt_of_sq_lt ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [sq_abs (shellRadius k h), abs_nonneg (shellRadius k h)]
  have h2 : {y : Vec k | shellRadius k h < √(k + ‖y‖ ^ 2)} ⊆
      {y | shellRadius k h ≤ √(k + ‖y‖ ^ 2)} := by
    intro y hy; rw [Set.mem_ofPred_eq] at hy ⊢; exact hy.le
  exact ENNReal.toReal_pos ((ho.measure_pos (stdG k) hne).trans_le (measure_mono h2)).ne'
    (measure_ne_top _ _)

theorem hazard_pos [NeZero k] (hh : 0 ≤ h) : 0 < hazard k h :=
  div_pos (radDens_pos hh) (tailProb_pos h)

/-! ### Identification with the calculus of `pot` -/

theorem shellU_eq [NeZero k] (hh : 0 ≤ h) (σ : ℝ) :
    shellU (k := k) h σ = pot 0 0 Zb⁻¹ (hazard k h) (shellRadius k h) σ 0 := by
  ext θ
  rw [shellU, shellProfile_eq (hazard_pos hh).ne', pot, arg, shellCoord]
  ring

theorem shellA_eq (k : ℕ) (h σ : ℝ) :
    shellA k h σ = aI k (hazard k h) (shellRadius k h) σ / Zb := by
  rw [shellA, aI, ← integral_div]
  exact integral_congr_ae (.of_forall fun θ => shellCurv_eq _ _)

theorem shellB_eq [NeZero k] (hh : 0 ≤ h) (σ : ℝ) :
    shellB k h σ = bI k (hazard k h) (shellRadius k h) σ / Zb := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hω := hazard_pos (k := k) hh
  have e (θ : Vec (k + 1)) (i : Fin k) : hess (shellU h σ) θ i.succ i.succ =
      Zb⁻¹ * entB (hazard k h) (shellRadius k h) σ i θ := by
    rw [shellU_eq hh, hess_pot hω.ne']
    simp only [D2, q_succ, single_zero, single_succ, entB]; ring
  rw [shellB]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (entB_int hω.le i).const_mul _]
  simp only [integral_const_mul, integral_entB hω.le]
  simp
  field_simp

section weights
variable [NeZero k] {a b w l r₀ m : ℝ}

theorem abs_ph1_mul_le (w s t : ℝ) : |w * (ph1 s * t)| ≤ |w| * (2 * |t|) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (ph1_nonneg s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ph1_le s) (abs_nonneg t))
    (abs_nonneg w)

omit [NeZero k] in
theorem norm_zero_le (v : Vec (k + 1)) : |v 0| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v 0

omit [NeZero k] in
theorem q_le_norm (v : Vec (k + 1)) : q v v ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq]; linarith [sq_nonneg (v 0)]

theorem grad_integrable (hl : l ≠ 0) :
    Integrable (gradient (pot (k := k) 0 0 w l r₀ σ 0)) (stdG (k + 1)) := by
  have hc : ContDiff ℝ 2 (pot (k := k) 0 0 w l r₀ σ 0) := by
    exact_mod_cast contDiff_infty.1 pot_contDiff 2
  refine .of_bound (StochasticAux.continuous_gradient hc).aestronglyMeasurable
    (|w| * (2 * (1 + |σ|)))
    (.of_forall fun θ => ?_)
  rw [gradient, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_pot _ _ hl]
  have h1 : |q θ v / rad θ| ≤ ‖v‖ :=
    abs_le_of_sq_le_sq ((proj_sq_le θ v).trans (q_le_norm v)) (norm_nonneg v)
  have h2 : |q θ v / rad θ + σ * v 0| ≤ (1 + |σ|) * ‖v‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (norm_zero_le v) (abs_nonneg σ)]
  have e : D1 0 0 w l r₀ σ 0 θ v = w * (ph1 (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0)) := by
    rw [D1]; ring
  rw [e, Real.norm_eq_abs]
  refine (abs_ph1_mul_le _ _ _).trans ?_
  calc _ ≤ |w| * (2 * ((1 + |σ|) * ‖v‖)) := by gcongr
    _ = _ := by ring

theorem grad_mean (hl : l ≠ 0) : ∫ z, gradient (pot (k := k) 0 0 w l r₀ σ 0) z ∂stdG (k + 1) =
    EuclideanSpace.single 0 (w * σ * mI k l r₀ σ) := by
  ext i
  have := (EuclideanSpace.proj i : Vec (k + 1) →L[ℝ] ℝ).integral_comp_comm
    (grad_integrable (k := k) (w := w) (r₀ := r₀) (σ := σ) hl)
  refine this.symm.trans ?_
  simp only [PiLp.proj_apply, gradient_entry, fderiv_pot _ _ hl]
  induction i using Fin.cases with
  | zero =>
    have e (θ : Vec (k + 1)) : D1 0 0 w l r₀ σ 0 θ (EuclideanSpace.single 0 1) =
        w * σ * ph1 (arg l r₀ σ θ) := by
      simp only [D1, q_zero, single_self]; ring
    simp only [e]
    rw [integral_const_mul, ← mI]
    simp
  | succ i =>
    rw [integral_odd i fun θ => ?_]
    · simp [Fin.succ_ne_zero]
    obtain ⟨-, h2, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (flip_inv i θ)
    simp only [D1, q_succ, single_zero, h2, h3, flip_apply, if_true]
    ring

end weights

/-- The weight `w = 1 / (2 B_σ Z)`. -/
noncomputable def wt (k : ℕ) (h σ : ℝ) : ℝ := (2 * shellB k h σ * Zb)⁻¹

theorem shellV_eq [NeZero k] (hh : 0 ≤ h) (σ : ℝ) :
    shellV k h σ = pot (1 / (4 * h)) (1 / 2) (wt k h σ) (hazard k h) (shellRadius k h) σ
      (mI k (hazard k h) (shellRadius k h) σ) := by
  ext θ
  rw [shellV, shellU_eq hh, grad_mean (hazard_pos hh).ne', EuclideanSpace.inner_single_left, pot,
    pot, wt, mul_inv]
  simp only [map_mul, conj_trivial]
  ring

/-! ### Two-sided comparison -/

section comp
variable {a b x y z w : ℝ}

theorem comp_mono (ha : 0 < a) (hab : a ≤ b) (hy : 0 ≤ y) (H : Comparable a x y) :
    Comparable b x y :=
  ⟨(div_le_div_of_nonneg_left hy ha hab).trans H.1, H.2.trans (mul_le_mul_of_nonneg_right hab hy)⟩

theorem comp_pos (ha : 0 < a) (hy : 0 < y) (H : Comparable a x y) : 0 < x :=
  (div_pos hy ha).trans_le H.1

theorem comp_trans (ha : 0 < a) (H : Comparable a x y) (H' : Comparable b y z) :
    Comparable (a * b) x z := by
  refine ⟨?_, H.2.trans ?_⟩
  · rw [mul_comm, ← div_div]; exact (div_le_div_of_nonneg_right H'.1 ha.le).trans H.1
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left H'.2 ha.le

theorem comp_mul (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hw : 0 < w) (H : Comparable a x y)
    (H' : Comparable b z w) : Comparable (a * b) (x * z) (y * w) := by
  have hx := comp_pos ha hy H
  have hz := comp_pos hb hw H'
  refine ⟨?_, ?_⟩
  · rw [← div_mul_div_comm]; exact mul_le_mul H.1 H'.1 (by positivity) hx.le
  · calc _ ≤ (a * y) * (b * w) := mul_le_mul H.2 H'.2 hz.le (by positivity)
      _ = _ := by ring

theorem comp_inv (ha : 0 < a) (hy : 0 < y) (H : Comparable a x y) : Comparable a x⁻¹ y⁻¹ := by
  have hx := comp_pos ha hy H
  obtain ⟨h1, h2⟩ := H
  rw [div_le_iff₀ ha] at h1
  constructor
  · rw [div_eq_mul_inv, ← mul_inv]; exact inv_anti₀ hx (by linarith)
  · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hx hy]; linarith

end comp

/-! ### The two-rate tail estimate -/

theorem gauss_int (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun t => (1 + t ^ 2) * (Real.exp (a * t) + Real.exp (-(a * t))))
      (gaussianReal 0 1) := by
  have h (s : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s
  refine ((((h (a + 1)).add (h (-(a + 1)))).const_mul 4)).mono' (by fun_prop)
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  have h1 : 1 + t ^ 2 ≤ 2 * Real.exp |t| := by
    have := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
    rw [sq_abs] at this
    linarith [abs_nonneg t]
  have h2 : Real.exp (a * t) + Real.exp (-(a * t)) ≤ 2 * Real.exp (a * |t|) := by
    have e1 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self t) ha)
    have e2 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (neg_le_abs t) ha)
    rw [mul_neg] at e2
    linarith
  have h3 : Real.exp |t| * Real.exp (a * |t|) ≤
      Real.exp ((a + 1) * t) + Real.exp (-(a + 1) * t) := by
    rw [← Real.exp_add]
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [show t + a * t = (a + 1) * t by ring]; linarith [Real.exp_pos (-(a + 1) * t)]
    · rw [show -t + a * -t = -(a + 1) * t by ring]; linarith [Real.exp_pos ((a + 1) * t)]
  calc _ ≤ (2 * Real.exp |t|) * (2 * Real.exp (a * |t|)) := by gcongr
    _ = 4 * (Real.exp |t| * Real.exp (a * |t|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- The constant of the tail estimate. -/
noncomputable def Kt (c : ℝ) : ℝ := 16 * c ^ 3 * Real.exp (2 * c) *
  ∫ t, (1 + t ^ 2) * (Real.exp (2 * c * t) + Real.exp (-(2 * c * t))) ∂gaussianReal 0 1

/-- The dominating function of all upper bounds. -/
noncomputable def dom (h σ : ℝ) (θ : Vec (k + 1)) : ℝ :=
  ind (arg (hazard k h) (shellRadius k h) σ θ) *
    ((1 + θ 0 ^ 2) * (1 + (hazard k h * (rad θ - shellRadius k h)) ^ 2))

/-- The scalar inequality behind the tail estimate, with `v` the displacement from `r₀`. -/
theorem tail_scalar {c s ω v t σ : ℝ} (hc : 1 ≤ c) (hω : 0 < ω) (h1 : ω / c ≤ s) (h2 : s ≤ c * ω)
    (hσ : 0 ≤ σ) (hωσ : ω * σ ≤ 1) (hv : -(σ * t) - 1 / ω ≤ v) :
    (1 + (ω * v) ^ 2) * Real.exp (-s * v) ≤
      8 * c ^ 2 * Real.exp (c * (|t| + 1)) * Real.exp (-(s / 2) * v) := by
  have hc0 : 0 < c := by linarith
  have hs : 0 < s := (div_pos hω hc0).trans_le h1
  have hsv : 0 ≤ s * |v| / 2 := by positivity
  have h3 : 1 + (ω * v) ^ 2 ≤ 8 * c ^ 2 * Real.exp (s * |v| / 2) := by
    have e1 : ω * |v| ≤ 2 * c * (s * |v| / 2) := by
      rw [div_le_iff₀ hc0] at h1
      nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg v)]
    have e2 : (ω * v) ^ 2 ≤ (2 * c * (s * |v| / 2)) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hω]
      exact pow_le_pow_left₀ (by positivity) e1 2
    have e3 := Real.quadratic_le_exp_of_nonneg hsv
    have e4 : 1 ≤ c ^ 2 := one_le_pow₀ hc
    have e5 : (1 : ℝ) + (2 * c * (s * |v| / 2)) ^ 2 ≤ 4 * c ^ 2 * (1 + (s * |v| / 2) ^ 2) := by
      nlinarith [sq_nonneg (s * |v| / 2)]
    have e6 : 1 + (s * |v| / 2) ^ 2 ≤ 2 * Real.exp (s * |v| / 2) := by linarith
    calc _ ≤ 4 * c ^ 2 * (1 + (s * |v| / 2) ^ 2) := by linarith
      _ ≤ 4 * c ^ 2 * (2 * Real.exp (s * |v| / 2)) := by gcongr
      _ = _ := by ring
  have h4 : s * |v| / 2 + -s * v ≤ c * (|t| + 1) + -(s / 2) * v := by
    have p1 : 0 ≤ c * (|t| + 1) := by positivity
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]
      have e1 : -v ≤ σ * |t| + 1 / ω := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs t) hσ
        have := mul_le_mul_of_nonneg_left (le_abs_self t) hσ
        linarith
      have e2 : s * -v ≤ c * ω * (σ * |t| + 1 / ω) :=
        mul_le_mul h2 e1 (by linarith) (by positivity)
      have e3 : c * ω * (σ * |t| + 1 / ω) = c * (ω * σ * |t| + 1) := by field_simp
      have e4 : c * (ω * σ * |t| + 1) ≤ c * (|t| + 1) := by
        have := mul_le_mul_of_nonneg_right hωσ (abs_nonneg t)
        nlinarith
      linarith
  calc _ ≤ 8 * c ^ 2 * Real.exp (s * |v| / 2) * Real.exp (-s * v) := by gcongr
    _ = 8 * c ^ 2 * Real.exp (s * |v| / 2 + -s * v) := by rw [Real.exp_add]; ring
    _ ≤ 8 * c ^ 2 * Real.exp (c * (|t| + 1) + -(s / 2) * v) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

theorem dom_nonneg (θ : Vec (k + 1)) : 0 ≤ dom h σ θ := mul_nonneg (ind_nonneg _) (by positivity)

theorem ind_measurable : Measurable ind :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem dom_measurable : Measurable (dom (k := k) h σ) := by
  have hr : Measurable (rad : Vec (k + 1) → ℝ) := rad_continuous.measurable
  have h0 : Measurable fun θ : Vec (k + 1) => θ 0 :=
    (by fun_prop : Continuous fun θ : Vec (k + 1) => θ 0).measurable
  exact (ind_measurable.comp arg_continuous.measurable).mul
    ((measurable_const.add (h0.pow_const 2)).mul
      (measurable_const.add ((measurable_const.mul (hr.sub measurable_const)).pow_const 2)))

theorem tail_inner {f : ℝ → ℝ} (hf : ∀ v, 0 ≤ f v) {c s ω r₀ p σ : ℝ} (hc : 1 ≤ c) (hω : 0 < ω)
    (h1 : ω / c ≤ s) (h2 : s ≤ c * ω) (hσ : 0 ≤ σ) (hωσ : ω * σ ≤ 1) (hp : 0 ≤ p)
    (htan : ∀ v, f (r₀ + v) ≤ ω * p * Real.exp (-s * v)) (t : ℝ) :
    ∫⁻ v, ENNReal.ofReal (f v) *
      ENNReal.ofReal (ind (ω * (v - r₀ + σ * t)) * ((1 + t ^ 2) * (1 + (ω * (v - r₀)) ^ 2))) ≤
      ENNReal.ofReal (16 * c ^ 3 * Real.exp (2 * c) * p *
        ((1 + t ^ 2) * (Real.exp (2 * c * t) + Real.exp (-(2 * c * t))))) := by
  have hc0 : 0 < c := by linarith
  have hs : 0 < s := (div_pos hω hc0).trans_le h1
  have hs2 : -(s / 2) < 0 := by linarith
  set c0 := r₀ - σ * t - 1 / ω with hc0'
  set A := ω * p * (1 + t ^ 2) * (8 * c ^ 2 * Real.exp (c * (|t| + 1))) *
    Real.exp (s / 2 * r₀) with hA
  have hA0 : 0 ≤ A := by positivity
  have hi : IntegrableOn (fun v => A * Real.exp (-(s / 2) * v)) (Set.Ioi c0) :=
    (integrableOn_exp_mul_Ioi hs2 c0).const_mul _
  calc _ ≤ ∫⁻ v in Set.Ioi c0, ENNReal.ofReal (A * Real.exp (-(s / 2) * v)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_mul (hf v)]
        by_cases hv : v ∈ Set.Ioi c0
        · rw [Set.indicator_of_mem hv]
          refine ENNReal.ofReal_le_ofReal ?_
          have hv' : c0 < v := hv
          have e1 := htan (v - r₀)
          rw [add_sub_cancel] at e1
          have e2 := tail_scalar (v := v - r₀) hc hω h1 h2 hσ hωσ (t := t) (by linarith)
          have e3 : Real.exp (-(s / 2) * (v - r₀)) =
              Real.exp (s / 2 * r₀) * Real.exp (-(s / 2) * v) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e3] at e2
          have e4 : ind (ω * (v - r₀ + σ * t)) * ((1 + t ^ 2) * (1 + (ω * (v - r₀)) ^ 2)) ≤
              (1 + t ^ 2) * (1 + (ω * (v - r₀)) ^ 2) :=
            mul_le_of_le_one_left (by positivity) (ind_le_one _)
          calc _ ≤ ω * p * Real.exp (-s * (v - r₀)) * ((1 + t ^ 2) * (1 + (ω * (v - r₀)) ^ 2)) :=
                mul_le_mul e1 e4 (mul_nonneg (ind_nonneg _) (by positivity)) (by positivity)
            _ = ω * p * (1 + t ^ 2) *
                ((1 + (ω * (v - r₀)) ^ 2) * Real.exp (-s * (v - r₀))) := by ring
            _ ≤ ω * p * (1 + t ^ 2) * (8 * c ^ 2 * Real.exp (c * (|t| + 1)) *
                (Real.exp (s / 2 * r₀) * Real.exp (-(s / 2) * v))) :=
                mul_le_mul_of_nonneg_left e2 (by positivity)
            _ = _ := by rw [hA]; ring
        · have hv' : v ≤ c0 := not_lt.1 hv
          have : ind (ω * (v - r₀ + σ * t)) = 0 := by
            rw [ind, if_neg]
            have h5 : v - r₀ + σ * t ≤ -(1 / ω) := by linarith
            have h6 := mul_le_mul_of_nonneg_left h5 hω.le
            rw [mul_neg, mul_one_div_cancel hω.ne'] at h6
            exact not_lt.2 h6
          rw [this]; simp
    _ = ENNReal.ofReal (A * (Real.exp (-(s / 2) * c0) / (s / 2))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun v => by positivity),
          integral_const_mul, integral_exp_mul_Ioi hs2, neg_div_neg_eq]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : Real.exp (s / 2 * r₀) * Real.exp (-(s / 2) * c0) ≤ Real.exp (c * (|t| + 1)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have p1 : s / 2 * r₀ + -(s / 2) * c0 = s / 2 * (σ * t + 1 / ω) := by rw [hc0']; ring
          have p2 : σ * t ≤ σ * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hσ
          have p3 : s / 2 * (σ * t + 1 / ω) ≤ c * ω * (σ * |t| + 1 / ω) := by
            calc _ ≤ s / 2 * (σ * |t| + 1 / ω) := by gcongr
              _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have p4 : c * ω * (σ * |t| + 1 / ω) = c * (ω * σ * |t| + 1) := by field_simp
          have p5 : ω * σ * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg t) hωσ
          have p6 := mul_le_mul_of_nonneg_left (add_le_add_left p5 1) hc0.le
          linarith
        have e2 : ω / (s / 2) ≤ 2 * c := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hc0] at h1
          linarith
        have e3 : Real.exp (c * (|t| + 1)) * Real.exp (c * (|t| + 1)) ≤
            Real.exp (2 * c) * (Real.exp (2 * c * t) + Real.exp (-(2 * c * t))) := by
          have p1 : Real.exp (c * (|t| + 1)) * Real.exp (c * (|t| + 1)) =
              Real.exp (2 * c) * Real.exp (2 * c * |t|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [p1]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · linarith [Real.exp_pos (-(2 * c * t))]
          · rw [mul_neg]; linarith [Real.exp_pos (2 * c * t)]
        calc _ = p * (1 + t ^ 2) * (8 * c ^ 2) * (ω / (s / 2)) * (Real.exp (c * (|t| + 1)) *
              (Real.exp (s / 2 * r₀) * Real.exp (-(s / 2) * c0))) := by rw [hA]; ring
          _ ≤ p * (1 + t ^ 2) * (8 * c ^ 2) * (2 * c) *
              (Real.exp (c * (|t| + 1)) * Real.exp (c * (|t| + 1))) := by gcongr
          _ ≤ p * (1 + t ^ 2) * (8 * c ^ 2) * (2 * c) *
              (Real.exp (2 * c) * (Real.exp (2 * c * t) + Real.exp (-(2 * c * t)))) := by gcongr
          _ = _ := by ring

theorem Kt_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ Kt c :=
  mul_nonneg (by positivity) (integral_nonneg fun t => by positivity)

theorem tail_estimate' [NeZero k] {c l : ℝ} (hc : 1 ≤ c) (R : RadialBounds c k l h) (hσ : 0 ≤ σ)
    (hωσ : hazard k h * σ ≤ 1) : Integrable (dom (k := k) h σ) (stdG (k + 1)) ∧
      ∫ θ : Vec (k + 1), dom h σ θ ∂stdG (k + 1) ≤ Kt c * tailProb k h := by
  have hc0 : 0 < c := by linarith
  have hω := hazard_pos (k := k) R.h_pos.le
  have hp := R.tail_pos
  have hF : radDens k (shellRadius k h) = hazard k h * tailProb k h :=
    (div_mul_cancel₀ _ hp.ne').symm
  obtain ⟨s, hs⟩ : ∃ s, s = -deriv (fun v => Real.log (radDens k v)) (shellRadius k h) := ⟨_, rfl⟩
  have hsl := R.slope
  have htan := R.tangent
  rw [← hs] at hsl
  rw [← neg_eq_iff_eq_neg.2 hs, hF] at htan
  have inner := tail_inner (radDens_nonneg k) hc hω hsl.1 hsl.2 hσ hωσ hp.le
    (fun v => (htan v).trans_eq (by ring_nf))
  have hG : Measurable (Function.uncurry fun t v : ℝ =>
      ENNReal.ofReal (ind (hazard k h * (v - shellRadius k h + σ * t)) *
        ((1 + t ^ 2) * (1 + (hazard k h * (v - shellRadius k h)) ^ 2)))) := by
    refine Measurable.ennreal_ofReal (Measurable.mul (ind_measurable.comp ?_) ?_) <;> fun_prop
  have hK := Kt_nonneg hc0.le
  have key : ∫⁻ θ : Vec (k + 1), ENNReal.ofReal (dom h σ θ) ∂stdG (k + 1) ≤
      ENNReal.ofReal (Kt c * tailProb k h) := by
    refine (lintegral_split (radDens_measurable k) R.law hG).trans_le
      ((lintegral_mono inner).trans_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((gauss_int (2 * c) (by positivity)).const_mul _)
      (.of_forall fun t => by positivity), integral_const_mul, Kt]
    congr 1; ring
  refine ⟨⟨dom_measurable.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall dom_nonneg)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall dom_nonneg)
      dom_measurable.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

/-! ### Mass of the shell -/

section mass

/-- `P(|T| ≤ 1)`. -/
noncomputable def P1 : ℝ := (gaussianReal 0 1).real (Set.Icc (-1) 1)

theorem P1_pos : 0 < P1 := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [Real.volume_Icc] at this
  norm_num at this

/-- The three scalar estimates behind every bound. -/
structure Mass (K : ℝ) (k : ℕ) (h σ : ℝ) : Prop where
  int : Integrable (dom (k := k) h σ) (stdG (k + 1))
  upper : ∫ θ : Vec (k + 1), dom h σ θ ∂stdG (k + 1) ≤ K * tailProb k h
  lower : tailProb k h / K ≤ (stdG (k + 1)).real (good k (hazard k h) (shellRadius k h) σ)

theorem exists_mass {c : ℝ} (hc : 1 ≤ c) : ∃ K, 1 ≤ K ∧ ∀ (k : ℕ) [NeZero k] (l h σ : ℝ),
    RadialBounds c k l h → 0 ≤ σ → hazard k h * σ ≤ 1 → Mass K k h σ := by
  have hc0 : 0 < c := by linarith
  have hP := P1_pos
  have h0 : 0 < c / P1 := by positivity
  have h1 := Kt_nonneg hc0.le
  refine ⟨Kt c + c / P1 + 1, by linarith, fun k _ l h σ R hσ hωσ => ?_⟩
  have hp := R.tail_pos
  have hω := hazard_pos (k := k) R.h_pos.le
  obtain ⟨i1, i2⟩ := tail_estimate' hc R hσ hωσ
  refine ⟨i1, i2.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le), ?_⟩
  refine le_trans ?_ (good_estimate (radDens_measurable k) (radDens_nonneg k) R.law hω hσ hωσ hc0
    fun v hv => (R.near v hv).1)
  have hF : radDens k (shellRadius k h) / hazard k h = tailProb k h := by
    rw [hazard, div_div_cancel₀ (radDens_pos R.h_pos.le).ne']
  rw [hF, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  rw [show (gaussianReal 0 1).real (Set.Icc (-1) 1) / c = (c / P1)⁻¹ by rw [inv_div]; rfl]
  exact inv_anti₀ h0 (by linarith)

/-- Consequences of `k ≥ 100 c⁴` and `1 ≤ ℓ ≤ k / c⁴` for the parameters. -/
structure Facts (c : ℝ) (k : ℕ) (h : ℝ) : Prop where
  c1 : 1 ≤ c
  h1 : 1 ≤ h
  k10 : 10 * c ^ 2 ≤ √(k : ℝ)
  hk : h ≤ k
  ω_up : hazard k h ≤ √(k : ℝ)
  ω_lo : 1 / c ^ 2 ≤ hazard k h
  ω_sq : ∀ s : ℝ, 0 ≤ s → ∀ l, l ≤ s ^ 2 * k → h ≤ c * √(k * l) → hazard k h ^ 2 ≤ c ^ 3 * s * h
  r_up : shellRadius k h ≤ c * √(k : ℝ)

theorem facts {c l : ℝ} (hc : 1 ≤ c) (R : RadialBounds c k l h) (hk : 100 * c ^ 4 ≤ k) (hl : 1 ≤ l)
    (hlk : l ≤ k / c ^ 4) : Facts c k h := by
  have hc0 : 0 < c := by linarith
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hk0 : (0 : ℝ) < k := by
    have : 0 < 100 * c ^ 4 := by positivity
    linarith
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hh := R.h_pos
  have k10 : 10 * c ^ 2 ≤ √(k : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have e1 : √(k * l) = √(k : ℝ) * √l := Real.sqrt_mul hk0.le l
  have hsl : 1 ≤ √l := Real.one_le_sqrt.2 hl
  have a1 := R.h_scale.1
  have a2 := R.h_scale.2
  have b1 := R.hazard_scale.1
  have b2 := R.hazard_scale.2
  have hω : 0 < hazard k h := (by positivity : 0 < h / √k / c).trans_le b1
  have a3 : √(k : ℝ) ≤ c * h := by
    rw [div_le_iff₀ hc0, e1] at a1
    nlinarith
  have hsl2 : √l ≤ √(k : ℝ) / c ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, hxx]; calc _ ≤ _ := hlk
      _ = _ := by ring
  have a4 : h ≤ k / c := by
    refine a2.trans ?_
    rw [e1]
    calc _ ≤ c * (√(k : ℝ) * (√(k : ℝ) / c ^ 2)) := by gcongr
      _ = √(k : ℝ) ^ 2 / c := by field_simp
      _ = _ := by rw [hxx]
  refine ⟨hc, ?_, k10, a4.trans (div_le_self hk0.le hc), ?_, ?_, ?_, R.radius_scale.2⟩
  · nlinarith
  · refine b2.trans ?_
    calc _ ≤ c * (k / c / √k) := by gcongr
      _ = k / √k := by field_simp
      _ = _ := Real.div_sqrt
  · refine le_trans ?_ b1
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro s hs l' hl' hh'
    have e2 : √(k * l') ≤ s * k := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith
    have e3 : h ≤ c * (s * k) := hh'.trans (by gcongr)
    calc _ ≤ (c * (h / √k)) ^ 2 := pow_le_pow_left₀ hω.le b2 2
      _ = c ^ 2 * h * (h / k) := by rw [mul_pow, div_pow, hxx]; ring
      _ ≤ c ^ 2 * h * (c * s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hk0]; linarith
      _ = _ := by ring

variable [NeZero k]

omit [NeZero k] in
theorem ind_le_dom (θ : Vec (k + 1)) :
    ind (arg (hazard k h) (shellRadius k h) σ θ) ≤ dom h σ θ :=
  le_mul_of_one_le_right (ind_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by linarith [sq_nonneg (θ 0)]) (by
      linarith [sq_nonneg (hazard k h * (rad θ - shellRadius k h))]))

omit [NeZero k] in
/-- Upper bound for an expectation dominated by `M · dom`. -/
theorem Mass.le {K : ℝ} (M : Mass K k h σ) {F : Vec (k + 1) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ θ, 0 ≤ F θ) (hF : ∀ θ, F θ ≤ C * dom h σ θ) :
    ∫ θ, F θ ∂stdG (k + 1) ≤ C * K * tailProb k h := by
  refine (integral_mono_of_nonneg (.of_forall hF0) (M.int.const_mul C) (.of_forall hF)).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left M.upper hC

omit [NeZero k] in
/-- Lower bound for an expectation that is at least `a` on the good event. -/
theorem Mass.ge {K : ℝ} (M : Mass K k h σ) {F : Vec (k + 1) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hi : Integrable F (stdG (k + 1))) (hF0 : ∀ θ, 0 ≤ F θ)
    (hF : ∀ θ ∈ good k (hazard k h) (shellRadius k h) σ, a ≤ F θ) :
    a * (tailProb k h / K) ≤ ∫ θ, F θ ∂stdG (k + 1) := by
  refine (mul_le_mul_of_nonneg_left M.lower ha).trans ?_
  have e : a * (stdG (k + 1)).real (good k (hazard k h) (shellRadius k h) σ) =
      ∫ θ, (good k (hazard k h) (shellRadius k h) σ).indicator (fun _ => a) θ ∂stdG (k + 1) := by
    rw [integral_indicator good_measurable, setIntegral_const, smul_eq_mul, mul_comm]
  rw [e]
  refine integral_mono ((integrable_const _).indicator good_measurable) hi fun θ => ?_
  by_cases hθ : θ ∈ good k (hazard k h) (shellRadius k h) σ
  · rw [Set.indicator_of_mem hθ]; exact hF θ hθ
  · rw [Set.indicator_of_notMem hθ]; exact hF0 θ

omit [NeZero k] in
theorem ph1_good {θ : Vec (k + 1)} (hθ : θ ∈ good k (hazard k h) (shellRadius k h) σ) :
    cb ≤ ph1 (arg (hazard k h) (shellRadius k h) σ θ) :=
  ph1_mono (by linarith [(abs_le.1 hθ.1).1])

/-- On the good event `r ≍ √k`. -/
theorem Facts.rad_good {c : ℝ} (D : Facts c k h) (hσ : 0 ≤ σ) (hωσ : hazard k h * σ ≤ 1)
    {θ : Vec (k + 1)} (hθ : θ ∈ good k (hazard k h) (shellRadius k h) σ) :
    6 / 5 * √(k : ℝ) ≤ rad θ ∧ rad θ ≤ 2 * c * √(k : ℝ) := by
  have hω : 0 < hazard k h := hazard_pos (by linarith [D.h1])
  have hc := D.c1
  have hk := D.k10
  have h1 := good_close hω hσ hωσ hθ.1 hθ.2
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have h2 : 3 / (2 * hazard k h) ≤ 3 / 2 * c ^ 2 := by
    have := D.ω_lo
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h3, h4⟩ := abs_le.1 (h1.trans h2)
  have h5 : 7 / 5 * √(k : ℝ) ≤ shellRadius k h := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    nlinarith [D.h1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h6 := D.r_up
  exact ⟨by linarith, by nlinarith⟩

theorem trB_continuous (l r₀ σ : ℝ) : Continuous (trB (k := k) l r₀ σ) := by
  have hr (θ : Vec (k + 1)) : rad θ ≠ 0 := (rad_pos θ).ne'
  have c1 := rad_continuous (k := k)
  have c2 : Continuous fun θ : Vec (k + 1) => ph (arg l r₀ σ θ) :=
    ph_contDiff.continuous.comp arg_continuous
  have c3 : Continuous fun θ : Vec (k + 1) => ph1 (arg l r₀ σ θ) :=
    ph1_continuous.comp arg_continuous
  have c4 : Continuous fun θ : Vec (k + 1) => q θ θ := q_contDiff.continuous
  exact ((continuous_const.mul c2).mul (c4.div (c1.pow 2) fun θ => pow_ne_zero 2 (hr θ))).add
    (c3.mul ((continuous_const.div c1 hr).sub (c4.div (c1.pow 3) fun θ => pow_ne_zero 3 (hr θ))))

theorem trB_le {l : ℝ} (hl : 0 ≤ l) (r₀ σ : ℝ) (θ : Vec (k + 1)) :
    |trB l r₀ σ θ| ≤ l + √k * 2 := by
  obtain ⟨h1, h2⟩ := trB_bounds (r₀ := r₀) (σ := σ) hl θ
  rw [abs_of_nonneg h1]
  refine h2.trans (add_le_add (mul_le_of_le_one_right hl (ph_le_one _)) ?_)
  exact mul_le_mul_of_nonneg_left (ph1_le _) (Real.sqrt_nonneg _)

theorem trB_int {l : ℝ} (hl : 0 ≤ l) (r₀ σ : ℝ) : Integrable (trB (k := k) l r₀ σ) (stdG (k + 1)) :=
  .of_bound (trB_continuous _ _ _).aestronglyMeasurable _ (.of_forall (trB_le hl r₀ σ))

theorem mass_A {K c : ℝ} (hK : 1 ≤ K) (M : Mass K k h σ) (D : Facts c k h) :
    Comparable (2 * K) (shellA k h σ) (hazard k h * tailProb k h) := by
  have hω : 0 < hazard k h := hazard_pos (by linarith [D.h1])
  have hp := tailProb_pos (k := k) h
  have hZ := Zb_pos
  have h1 := M.le (F := fun θ => hazard k h * ph (arg (hazard k h) (shellRadius k h) σ θ)) hω.le
    (fun θ => mul_nonneg hω.le (ph_nonneg _))
    fun θ => mul_le_mul_of_nonneg_left ((ph_le_ind _).trans (ind_le_dom θ)) hω.le
  have h2 := M.ge (F := fun θ => hazard k h * ph (arg (hazard k h) (shellRadius k h) σ θ)) hω.le
    (ph_int.const_mul _) (fun θ => mul_nonneg hω.le (ph_nonneg _))
    fun θ hθ => by rw [ph_one hθ.1, mul_one]
  rw [← aI] at h1 h2
  rw [shellA_eq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hZ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left Zb_le (by positivity : 0 ≤ hazard k h * tailProb k h)
    linarith
  · rw [div_le_iff₀ hZ]
    have h3 : 0 ≤ hazard k h * K * tailProb k h := by positivity
    nlinarith [one_le_Zb]

/-- The constant of the lower bound for `B_σ`. -/
noncomputable def Kb (c K : ℝ) : ℝ := 8 * c * K / cb + 3 * K

theorem mass_B {K c : ℝ} (hK : 1 ≤ K) (M : Mass K k h σ) (D : Facts c k h) (hσ : 0 ≤ σ)
    (hωσ : hazard k h * σ ≤ 1) : Comparable (Kb c K) (shellB k h σ) (tailProb k h / √k) := by
  have hω : 0 < hazard k h := hazard_pos (by linarith [D.h1])
  have hp := tailProb_pos (k := k) h
  have hZ := Zb_pos
  have hcb := cb_pos
  have hc0 : 0 < c := by linarith [D.c1]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have h1 := M.le (F := trB (hazard k h) (shellRadius k h) σ) (C := 3 * √k) (by positivity)
    (fun θ => (trB_bounds hω.le θ).1) fun θ => by
      refine (trB_bounds hω.le θ).2.trans ?_
      have e1 := mul_le_mul D.ω_up (ph_le_ind (arg (hazard k h) (shellRadius k h) σ θ))
        (ph_nonneg _) hx.le
      have e2 := mul_le_mul_of_nonneg_left (ph1_le_ind (arg (hazard k h) (shellRadius k h) σ θ))
        hx.le
      have e3 := mul_le_mul_of_nonneg_left (ind_le_dom (h := h) (σ := σ) θ) hx.le
      linarith
  have h2 := M.ge (F := trB (hazard k h) (shellRadius k h) σ) (a := cb * (√k / (4 * c)))
    (by positivity) (trB_int hω.le _ _) (fun θ => (trB_bounds hω.le θ).1) fun θ hθ => by
      have hr := rad_pos θ
      have hq := q_nonneg θ
      have e1 : 0 ≤ hazard k h * ph (arg (hazard k h) (shellRadius k h) σ θ) *
          (q θ θ / rad θ ^ 2) := mul_nonneg (mul_nonneg hω.le (ph_nonneg _)) (by positivity)
      have e2 : √k / (4 * c) ≤ k / rad θ - q θ θ / rad θ ^ 3 := by
        have e3 : q θ θ / rad θ ^ 3 ≤ 1 / rad θ := by
          rw [div_le_div_iff₀ (by positivity) hr]
          have := rad_sq θ
          nlinarith
        have e4 : √k / (4 * c) ≤ (k - 1) / rad θ := by
          have h9 := (D.rad_good hσ hωσ hθ).2
          rw [div_le_div_iff₀ (by positivity) hr]
          have e5 := mul_le_mul_of_nonneg_left h9 hx.le
          have e6 : (2 : ℝ) ≤ k := by
            have := D.k10
            have := one_le_pow₀ (n := 2) D.c1
            nlinarith
          have e7 : √(k : ℝ) * (2 * c * √k) = 2 * c * k := by linear_combination (2 * c) * hxx
          nlinarith
        rw [sub_div] at e4
        linarith
      rw [trB]
      have := mul_le_mul (ph1_good hθ) e2 (by positivity) (ph1_nonneg _)
      linarith
  have hk : 0 < Kb c K := by rw [Kb]; positivity
  rw [shellB_eq (by linarith [D.h1]), bI, div_div]
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : tailProb k h * k ≤ (∫ θ, trB (hazard k h) (shellRadius k h) σ θ ∂stdG (k + 1)) *
        (√k * (4 * c * K / cb)) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ √(k : ℝ) * (4 * c * K / cb))
      refine le_trans (le_of_eq ?_) this
      have e : cb * (√k / (4 * c)) * (tailProb k h / K) * (√k * (4 * c * K / cb)) =
          tailProb k h * √k ^ 2 := by field_simp
      rw [e, hxx]
    have hI : 0 ≤ ∫ θ, trB (hazard k h) (shellRadius k h) σ θ ∂stdG (k + 1) :=
      integral_nonneg fun θ => (trB_bounds hω.le θ).1
    calc _ = tailProb k h * k * Zb := by ring
      _ ≤ tailProb k h * k * 2 := by gcongr; exact Zb_le
      _ ≤ (∫ θ, trB (hazard k h) (shellRadius k h) σ θ ∂stdG (k + 1)) *
        (√k * (4 * c * K / cb)) * 2 := by gcongr
      _ = (∫ θ, trB (hazard k h) (shellRadius k h) σ θ ∂stdG (k + 1)) *
        (√k * (8 * c * K / cb)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hI
        rw [Kb]
        exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * √(k : ℝ) * K * tailProb k h = 3 * K * (tailProb k h / √k) * (k * 1) := by
      have e : 3 * K * (tailProb k h / √k) * (√(k : ℝ) ^ 2 * 1) = 3 * √k * K * tailProb k h := by
        field_simp
      rw [← e, hxx]
    refine h1.trans (e2.trans_le ?_)
    have : 3 * K ≤ Kb c K := by rw [Kb]; linarith [(by positivity : 0 ≤ 8 * c * K / cb)]
    gcongr
    exact one_le_Zb

end mass

/-! ### Continuity in `σ` and the tuning -/

section tuning
variable [NeZero k]

omit [NeZero k] in
theorem arg_cont_σ (l r₀ : ℝ) (θ : Vec (k + 1)) : Continuous fun σ => arg l r₀ σ θ := by
  unfold arg; fun_prop

omit [NeZero k] in
theorem aI_continuous {l : ℝ} (hl : 0 ≤ l) (r₀ : ℝ) : Continuous fun σ => aI k l r₀ σ := by
  refine continuous_of_dominated (bound := fun _ => l) (fun σ => (ph_int.const_mul l).1)
    (fun σ => .of_forall fun θ => ?_) (integrable_const _) (.of_forall fun θ => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg hl (ph_nonneg _))]
    exact mul_le_of_le_one_right hl (ph_le_one _)
  · exact continuous_const.mul (ph_contDiff.continuous.comp (arg_cont_σ l r₀ θ))

theorem bI_continuous {l : ℝ} (hl : 0 ≤ l) (r₀ : ℝ) : Continuous fun σ => bI k l r₀ σ := by
  refine (continuous_of_dominated (bound := fun _ => l + √k * 2) (fun σ => (trB_int hl r₀ σ).1)
    (fun σ => .of_forall fun θ => trB_le hl r₀ σ θ) (integrable_const _)
    (.of_forall fun θ => ?_)).div_const _
  have c1 := ph_contDiff.continuous.comp (arg_cont_σ l r₀ θ)
  have c2 := ph1_continuous.comp (arg_cont_σ l r₀ θ)
  exact ((continuous_const.mul c1).mul continuous_const).add (c2.mul continuous_const)

theorem shellA_continuous (hh : 0 ≤ h) : Continuous (shellA k h) := by
  rw [funext (shellA_eq k h)]
  exact (aI_continuous (hazard_pos hh).le _).div_const _

theorem shellB_continuous (hh : 0 ≤ h) : Continuous (shellB k h) := by
  rw [funext (shellB_eq (k := k) hh)]
  exact (bI_continuous (hazard_pos hh).le _).div_const _

/-- Intermediate value argument for (D.14). -/
theorem exists_tuned {C : ℝ} (hC : 1 ≤ C) (hh : 1 ≤ h) (hω : hazard k h ^ 2 * (2 * C) ≤ h)
    (H : ∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 →
      0 < shellB k h σ ∧ Comparable C (shellA k h σ / shellB k h σ) h) :
    ∃ σ, ShellTuned k h σ ∧ Comparable (2 * C) (σ ^ 2) h⁻¹ := by
  have hh0 : 0 < h := by linarith
  have hC0 : 0 < C := by linarith
  have hω0 := hazard_pos (k := k) hh0.le
  have hq : 1 / (4 * h) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq0 : 0 < 1 / (4 * h) := by positivity
  have hs1 : √(1 / (C * h)) ^ 2 = 1 / (C * h) := Real.sq_sqrt (by positivity)
  have hs2 : √(2 * C / h) ^ 2 = 2 * C / h := Real.sq_sqrt (by positivity)
  have hle : √(1 / (C * h)) ≤ √(2 * C / h) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hh0]
    nlinarith [mul_le_mul hC hC zero_le_one hC0.le]
  have small {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ √(2 * C / h)) : hazard k h * σ ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    have h2 := pow_le_pow_left₀ h0 h1 2
    rw [hs2] at h2
    calc _ = hazard k h ^ 2 * σ ^ 2 := by ring
      _ ≤ hazard k h ^ 2 * (2 * C / h) := by gcongr
      _ = hazard k h ^ 2 * (2 * C) / h := by ring
      _ ≤ _ := by rw [one_pow, div_le_one hh0]; exact hω
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun σ =>
      σ ^ 2 * shellA k h σ - 2 * (1 - 1 / (4 * h)) * shellB k h σ := ⟨_, rfl⟩
  have hgc : Continuous g := by
    have := shellA_continuous (k := k) hh0.le
    have := shellB_continuous (k := k) hh0.le
    rw [hg]; fun_prop
  have g1 : g √(1 / (C * h)) ≤ 0 := by
    obtain ⟨b0, b1⟩ := H _ (Real.sqrt_nonneg _) (small (Real.sqrt_nonneg _) hle)
    have b2 := b1.2
    rw [div_le_iff₀ b0] at b2
    rw [hg]; simp only
    rw [hs1]
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1 / (C * h))
    have b4 (x : ℝ) : 1 / (C * h) * (C * h * x) = x := by field_simp
    rw [b4] at b3
    nlinarith
  have g2 : 0 ≤ g √(2 * C / h) := by
    obtain ⟨b0, b1⟩ := H _ (Real.sqrt_nonneg _) (small (Real.sqrt_nonneg _) le_rfl)
    have b2 := b1.1
    rw [le_div_iff₀ b0] at b2
    rw [hg]; simp only
    rw [hs2]
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * C / h)
    have b4 (x : ℝ) : 2 * C / h * (h / C * x) = 2 * x := by field_simp
    rw [b4] at b3
    nlinarith
  obtain ⟨σ, ⟨m1, m2⟩, m3⟩ := intermediate_value_Icc hle hgc.continuousOn ⟨g1, g2⟩
  have h0 : 0 < σ := (Real.sqrt_pos.2 (by positivity)).trans_le m1
  refine ⟨σ, ⟨h0, by rw [hg] at m3; exact sub_eq_zero.1 m3, small h0.le m2⟩, ?_, ?_⟩
  · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) m1 2
    rw [hs1] at this
    refine le_trans ?_ this
    rw [inv_eq_one_div, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · have := pow_le_pow_left₀ h0.le m2 2
    rwa [hs2, div_eq_mul_inv] at this

end tuning

/-- `A_σ / B_σ ≍ h`. -/
theorem mass_ratio [NeZero k] {K c l : ℝ} (hK : 1 ≤ K) (R : RadialBounds c k l h) (D : Facts c k h)
    (HA : Comparable (2 * K) (shellA k h σ) (hazard k h * tailProb k h))
    (HB : Comparable (Kb c K) (shellB k h σ) (tailProb k h / √k)) :
    Comparable (2 * K * Kb c K * c) (shellA k h σ / shellB k h σ) h := by
  have hc := D.c1
  have hcb := cb_pos
  have hKb : 0 < Kb c K := by rw [Kb]; positivity
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hω : 0 < hazard k h := hazard_pos R.h_pos.le
  have hp := R.tail_pos
  have h1 := comp_mul (by positivity) hKb (by positivity) (by positivity) HA
    (comp_inv hKb (by positivity) HB)
  have e : hazard k h * tailProb k h * (tailProb k h / √k)⁻¹ = hazard k h * √k := by field_simp
  rw [← div_eq_mul_inv, e] at h1
  refine comp_trans (by positivity) h1 ?_
  obtain ⟨h2, h3⟩ := R.hazard_scale
  constructor
  · calc _ = h / √k / c * √k := by field_simp
      _ ≤ _ := by gcongr
  · calc _ ≤ c * (h / √k) * √k := by gcongr
      _ = _ := by field_simp

/-- All scalar estimates, with constants that depend only on `c`. -/
theorem exists_params {c : ℝ} (hc : 1 ≤ c) : ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧
    ∀ (k : ℕ) [NeZero k] (l h : ℝ), RadialBounds c k l h → 100 * c ^ 4 ≤ k → 1 ≤ l → l ≤ ε * k →
      Facts c k h ∧ (∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 → Mass K k h σ) ∧
      ∃ σ, ShellTuned k h σ ∧ Comparable (4 * K * Kb c K * c) (σ ^ 2) h⁻¹ := by
  obtain ⟨K, hK, HM⟩ := exists_mass hc
  have hcb := cb_pos
  have hKb : 1 ≤ Kb c K := by rw [Kb]; linarith [(by positivity : 0 ≤ 8 * c * K / cb)]
  have hR1 : 1 ≤ 2 * K * Kb c K * c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hKb) hc
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * K * Kb c K * c := ⟨_, rfl⟩
  rw [← hC] at hR1
  have hC0 : 0 < C := by linarith
  have hc0 : 0 < c := by linarith
  have hs : (0 : ℝ) < 1 / (2 * c ^ 3 * C) := by positivity
  refine ⟨(1 / (2 * c ^ 3 * C)) ^ 2, K, by positivity, hK, fun k _ l h R hk hl hlk => ?_⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hc3 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hR1
  have D := facts hc R hk hl (hlk.trans (by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_left hk0.le (by positivity) ?_
    calc c ^ 4 = c ^ 4 * (1 * 1) := by ring
      _ ≤ c ^ 4 * (4 * c ^ 2 * C ^ 2) := by gcongr; linarith
      _ = _ := by ring))
  refine ⟨D, fun σ h1 h2 => HM k l h σ R h1 h2, ?_⟩
  have := exists_tuned hR1 D.h1 (by
    have := D.ω_sq _ hs.le l hlk R.h_scale.2
    calc _ ≤ c ^ 3 * (1 / (2 * c ^ 3 * C)) * h * (2 * C) := by gcongr
      _ = _ := by field_simp) fun σ h1 h2 => by
      have M := HM k l h σ R h1 h2
      have HB := mass_B hK M D h1 h2
      refine ⟨comp_pos (by linarith) (div_pos R.tail_pos (Real.sqrt_pos.2 hk0)) HB, ?_⟩
      rw [hC]; exact mass_ratio hK R D (mass_A hK M D) HB
  rwa [hC, show 2 * (2 * K * Kb c K * c) = 4 * K * Kb c K * c by ring] at this

/-! ### The mean Hessian of the profile -/

section meanHess
variable [NeZero k] {a b w l r₀ m : ℝ}

theorem D2_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hl : 0 ≤ l) (θ v : Vec (k + 1)) :
    D2 a b w l r₀ σ θ v v ≤ (a + b + w * (l * (2 + 2 * σ ^ 2) + 2)) * ‖v‖ ^ 2 := by
  have hk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hq := q_nonneg v
  have h0 := sq_nonneg (v 0)
  have h1 : ph1 (arg l r₀ σ θ) * (q v v / rad θ - q θ v * q θ v / rad θ ^ 3) ≤ 2 * q v v :=
    mul_le_mul (ph1_le _) ((radial_le θ v).trans (div_le_self hq hk)) (radial_nonneg θ v)
      zero_le_two
  have h2 : (q θ v / rad θ + σ * v 0) ^ 2 ≤ (2 + 2 * σ ^ 2) * (v 0 ^ 2 + q v v) := by
    nlinarith [proj_sq_le θ v, sq_nonneg (q θ v / rad θ - σ * v 0), mul_nonneg (sq_nonneg σ) hq]
  have h3 : l * (ph (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0) ^ 2) ≤
      l * ((2 + 2 * σ ^ 2) * (v 0 ^ 2 + q v v)) :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg _) (ph_le_one _)).trans h2) hl
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h1) hw
  have h5 := mul_nonneg hw h0
  rw [norm_sq_eq]
  simp only [D2]
  nlinarith [mul_nonneg ha hq, mul_nonneg hb h0]

theorem D2_continuous {v : Vec (k + 1) → Vec (k + 1)} (hv : Continuous v) :
    Continuous fun z => D2 a b w l r₀ σ z (v z) (v z) := by
  have hr (θ : Vec (k + 1)) : rad θ ≠ 0 := (rad_pos θ).ne'
  have c1 := rad_continuous (k := k)
  have c2 : Continuous fun θ : Vec (k + 1) => ph (arg l r₀ σ θ) :=
    ph_contDiff.continuous.comp arg_continuous
  have c3 : Continuous fun θ : Vec (k + 1) => ph1 (arg l r₀ σ θ) :=
    ph1_continuous.comp arg_continuous
  have c4 := q_continuous hv hv
  have c5 := q_continuous continuous_id hv
  have c6 : Continuous fun θ => v θ 0 := by fun_prop
  have c7 := (c5.div c1 hr).add (c6.const_mul σ)
  exact (((c6.const_mul a).mul c6).add (c4.const_mul b)).add
    (((((c2.const_mul l).mul c7).mul c7).add (c3.mul ((c4.div c1 hr).sub
      ((c5.mul c5).div (c1.pow 3) fun θ => pow_ne_zero 3 (hr θ))))).const_mul w)

theorem D2_int (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hl : 0 ≤ l)
    {v : Vec (k + 1) → Vec (k + 1)} (hv : Continuous v)
    (hi : Integrable (fun z => ‖v z‖ ^ 2) (stdG (k + 1))) :
    Integrable (fun z => D2 a b w l r₀ σ z (v z) (v z)) (stdG (k + 1)) := by
  refine (hi.const_mul (a + b + w * (l * (2 + 2 * σ ^ 2) + 2))).mono'
    (D2_continuous hv).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg]
  · exact D2_le ha hb hw hl z _
  · exact (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (q_nonneg _))).trans
      (D2_lower hw hl z _)

theorem D2_entry_int (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hl : 0 < l) (v z : Vec (k + 1)) :
    Integrable (fun θ => D2 a b w l r₀ σ θ v z) (stdG (k + 1)) := by
  have e (θ : Vec (k + 1)) : D2 a b w l r₀ σ θ v z = (D2 a b w l r₀ σ θ (v + z) (v + z) -
      D2 a b w l r₀ σ θ v v - D2 a b w l r₀ σ θ z z) / 2 := by
    have hc := D2_comm (a := a) (b := b) (w := w) (l := l) (r₀ := r₀) (σ := σ) θ z v
    simp only [← fderiv_fderiv_pot (m := 0) _ _ _ hl.ne', map_add, add_apply] at hc ⊢
    linarith
  simp only [e]
  have i (v : Vec (k + 1)) := D2_int (r₀ := r₀) (σ := σ) ha hb hw hl.le
    (continuous_const (y := v)) (integrable_const _)
  exact (((i _).sub (i _)).sub (i _)).div_const 2

theorem meanHess_profile (hw : 0 ≤ w) (hl : 0 < l) : meanHess (pot (k := k) 0 0 w l r₀ σ m) (0, 1) =
    H0 k (w * (σ ^ 2 * aI k l r₀ σ)) (w * bI k l r₀ σ) := by
  have h := meanHess_pot (k := k) (a := 1 - w * (σ ^ 2 * aI k l r₀ σ)) (b := 1 - w * bI k l r₀ σ)
    (m := m) hl (sub_add_cancel _ _) (sub_add_cancel _ _)
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [meanHess, Matrix.of_apply, law_zero_one, hess_pot hl.ne'] at hij ⊢
  have e (θ : Vec (k + 1)) : D2 (1 - w * (σ ^ 2 * aI k l r₀ σ)) (1 - w * bI k l r₀ σ) w l r₀ σ θ
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ((1 : Mat (k + 1)) i j - H0 k (w * (σ ^ 2 * aI k l r₀ σ)) (w * bI k l r₀ σ) i j) +
        D2 0 0 w l r₀ σ θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [D2, H0, q_zero]
      | succ j =>
        rw [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm, H0,
          Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
        simp [D2, q_comm _ (EuclideanSpace.single j.succ 1), q_zero]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [Matrix.one_apply_ne (Fin.succ_ne_zero i), H0,
          Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i)]
        simp [D2, q_zero]
      | succ j =>
        by_cases hij : i = j
        · subst hij
          simp [D2, H0, q_succ]
        · rw [Matrix.one_apply_ne fun h => hij (Fin.succ_injective _ h), H0,
            Matrix.diagonal_apply_ne _ fun h => hij (Fin.succ_injective _ h)]
          have : ¬ j = i := fun h => hij h.symm
          simp [D2, q_succ, this]
  simp only [e] at hij
  rw [integral_add (integrable_const _) (D2_entry_int le_rfl le_rfl hw hl _ _)] at hij
  simp only [integral_const, probReal_univ, one_smul] at hij
  linarith

end meanHess

theorem bI_pos [NeZero k] {l r₀ : ℝ} (hl : 0 < l) (σ : ℝ) : 0 < bI k l r₀ σ := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le (n := k)
  refine div_pos ?_ hk0
  have hnn (θ : Vec (k + 1)) := (trB_bounds (r₀ := r₀) (σ := σ) hl.le θ).1
  have hc := trB_continuous (k := k) l r₀ σ
  refine (integral_pos_iff_support_of_nonneg hnn (trB_int hl.le r₀ σ)).2
    (hc.isOpen_support.measure_pos _ ?_)
  obtain ⟨M, hM⟩ : ∃ M, M = |r₀| + 1 / l := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  let i0 : Fin k := ⟨0, NeZero.pos k⟩
  let θ : Vec (k + 1) := EuclideanSpace.single i0.succ M
  have h0 : θ 0 = 0 := by simp [θ, (Fin.succ_ne_zero i0).symm]
  have hq : q θ θ = M ^ 2 := by
    rw [q_eq, h0, PiLp.norm_single, Real.norm_eq_abs, sq_abs]; ring
  have hr := rad_pos θ
  have hr1 : M ≤ rad θ := Real.le_sqrt_of_sq_le (by rw [hq]; linarith)
  have ha : 1 ≤ arg l r₀ σ θ := by
    rw [arg, h0, mul_zero, add_zero]
    have h1 : 1 / l ≤ rad θ - r₀ := by linarith [le_abs_self r₀]
    calc 1 = l * (1 / l) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hl.le
  refine ⟨θ, ne_of_gt ?_⟩
  rw [trB, ph1_eq_Zb ha]
  have h2 : 0 < k / rad θ - q θ θ / rad θ ^ 3 := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hr]
    have := rad_sq θ
    have h3 : q θ θ < k * rad θ ^ 2 := by nlinarith [q_nonneg θ]
    nlinarith
  have h4 := mul_nonneg (mul_nonneg hl.le (ph_nonneg (arg l r₀ σ θ)))
    (div_nonneg (q_nonneg θ) (sq_nonneg (rad θ)))
  have := mul_pos Zb_pos h2
  linarith

/-- The second derivative of the radius. -/
theorem fderiv_fderiv_rad [NeZero k] (θ v z : Vec (k + 1)) :
    fderiv ℝ (fderiv ℝ rad) θ v z = q v z / rad θ - q θ v * q θ z / rad θ ^ 3 := by
  have hr : ContDiff ℝ 2 (rad : Vec (k + 1) → ℝ) :=
    (contDiff_const.add (by exact_mod_cast contDiff_infty.1 q_contDiff 2)).sqrt fun θ => by
      rw [← rad_sq]; exact (pow_pos (rad_pos θ) 2).ne'
  have hd' := (hr.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have e : fderiv ℝ (fderiv ℝ rad) θ v z = fderiv ℝ (fun x => fderiv ℝ rad x z) θ v := by
    have := (hd' θ).hasFDerivAt.clm_apply (hasFDerivAt_const z θ)
    rw [this.fderiv]; simp
  have e1 (x : Vec (k + 1)) : fderiv ℝ rad x z = q x z / rad x :=
    fderiv_of_line (hr.differentiable (by simp)) (line_rad x z)
  rw [e]
  refine fderiv_of_line (hd'.clm_apply (differentiable_const z)) ?_
  simp only [e1]
  have hr0 : rad (θ + (0 : ℝ) • v) ≠ 0 := (rad_pos _).ne'
  refine ((line_q θ v z).div (line_rad θ v) hr0).congr_deriv ?_
  simp only [zero_smul, add_zero]
  have := (rad_pos θ).ne'
  field_simp

end ShellPotentialAux

open ShellPotentialAux

/-! ### The paper's displayed identities -/

section identities
variable {k : ℕ} [NeZero k] {h σ : ℝ}

/-- The normal `(σ, y / r(y))` of the shell. -/
noncomputable def shellNormal (σ : ℝ) (θ : Vec (k + 1)) : Fin (k + 1) → ℝ :=
  Fin.cons σ fun i => θ i.succ / rad θ

/-- `diag(0, ∇²r(y))` with `∇²r(y) = I / r(y) - y yᵀ / r(y)³`. -/
noncomputable def radHess (θ : Vec (k + 1)) : Mat (k + 1) :=
  (rad θ)⁻¹ • Matrix.diagonal (Fin.cons 0 fun _ => 1) -
    (rad θ ^ 3)⁻¹ • Matrix.vecMulVec (Fin.cons 0 fun i => θ i.succ) (Fin.cons 0 fun i => θ i.succ)

/-- `radHess` is the Hessian of `(x, y) ↦ r(y)`. -/
theorem hess_rad (θ : Vec (k + 1)) : hess rad θ = radHess θ := by
  ext i j
  simp only [hess, Matrix.of_apply, fderiv_fderiv_rad, radHess, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [q_zero]
    | succ j => simp [q_succ, q_zero, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [q_zero]
    | succ j =>
      by_cases hij : i = j
      · subst hij; simp [q_succ]; ring
      · have : ¬ j = i := fun h => hij h.symm
        simp [q_succ, Fin.succ_inj, hij, this]; ring

/-- The Hessian formula (D.18):
`∇²U_σ = ψ'' (σ, y/r)(σ, y/r)ᵀ + ψ' diag(0, ∇²r)`. -/
theorem shellU_hess (hh : 0 ≤ h) (θ : Vec (k + 1)) : hess (shellU h σ) θ =
    shellCurv (hazard k h) (shellCoord h σ θ) •
      Matrix.vecMulVec (shellNormal σ θ) (shellNormal σ θ) +
    shellSlope (hazard k h) (shellCoord h σ θ) • radHess θ := by
  have hn (i : Fin (k + 1)) : shellNormal σ θ i = q θ (EuclideanSpace.single i 1) / rad θ +
      σ * (EuclideanSpace.single i (1 : ℝ) : Vec (k + 1)) 0 := by
    induction i using Fin.cases <;> simp [shellNormal, q_zero, q_succ, (Fin.succ_ne_zero _).symm]
  ext i j
  rw [shellU_eq hh, hess_pot (hazard_pos hh).ne', ← hess_rad]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hn, smul_eq_mul, hess,
    Matrix.of_apply, fderiv_fderiv_rad, shellCurv_eq, shellSlope_eq, D2]
  rw [show hazard k h * shellCoord h σ θ = arg (hazard k h) (shellRadius k h) σ θ from rfl]
  ring

/-- `B_σ > 0`. -/
theorem shellB_pos (hh : 0 ≤ h) (σ : ℝ) : 0 < shellB k h σ := by
  rw [shellB_eq hh]; exact div_pos (bI_pos (hazard_pos hh) σ) Zb_pos

/-- `B_σ = k⁻¹ E[ψ'' ‖Y‖² / r² + ψ' (k / r - ‖Y‖² / r³)]`. -/
theorem shellB_formula (hh : 0 ≤ h) (σ : ℝ) : shellB k h σ =
    (∫ θ : Vec (k + 1), (shellCurv (hazard k h) (shellCoord h σ θ) * (q θ θ / rad θ ^ 2) +
      shellSlope (hazard k h) (shellCoord h σ θ) * (k / rad θ - q θ θ / rad θ ^ 3))
        ∂stdG (k + 1)) / k := by
  rw [shellB_eq hh, bI, div_right_comm, ← integral_div]
  congr 1
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [trB, shellCurv_eq, shellSlope_eq]
  rw [show hazard k h * shellCoord h σ θ = arg (hazard k h) (shellRadius k h) σ θ from rfl]
  ring

/-- `E[∇²U_σ(T, Y)] = diag(σ² A_σ, B_σ I_k)`. -/
theorem shellU_meanHess (hh : 0 ≤ h) (σ : ℝ) : meanHess (shellU (k := k) h σ) (0, 1) =
    Matrix.diagonal (Fin.cons (σ ^ 2 * shellA k h σ) fun _ => shellB k h σ) := by
  rw [shellU_eq hh, meanHess_profile (inv_nonneg.2 Zb_pos.le) (hazard_pos hh), shellA_eq,
    shellB_eq hh, H0]
  congr 2
  · ring
  · ext; ring

/-- `E[∇V_{k,ℓ}(T, Y)] = 0`. -/
theorem shellV_meanGrad (hh : 0 ≤ h) (σ : ℝ) :
    ∫ θ, gradient (shellV k h σ) θ ∂stdG (k + 1) = 0 := by
  have := score_pot (k := k) (a := 1 / (4 * h)) (b := 1 / 2) (w := wt k h σ) (r₀ := shellRadius k h)
    (σ := σ) (hazard_pos (k := k) hh).ne'
  rwa [score, law_zero_one, neg_eq_zero, ← shellV_eq hh] at this

/-- `E[∇²V_{k,ℓ}(T, Y)] = I` under the tuning (D.14). -/
theorem shellV_meanHess (hh : 0 ≤ h) (H : ShellTuned k h σ) :
    meanHess (shellV k h σ) (0, 1) = 1 := by
  have hB := shellB_pos (k := k) hh σ
  have hZ := Zb_pos
  have h1 : aI k (hazard k h) (shellRadius k h) σ = shellA k h σ * Zb := by
    rw [shellA_eq]; field_simp
  have h2 : bI k (hazard k h) (shellRadius k h) σ = shellB k h σ * Zb := by
    rw [shellB_eq hh]; field_simp
  rw [shellV_eq hh]
  refine meanHess_pot (hazard_pos hh) ?_ ?_
  · rw [h1, ← mul_assoc (σ ^ 2), H.tuned, wt]; field_simp; ring
  · rw [h2, wt]; field_simp; norm_num

/-- The shell potential is smooth. -/
theorem shellV_contDiff (hh : 0 ≤ h) (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shellV k h σ) := by
  rw [shellV_eq hh]; exact pot_contDiff

end identities

/-! ### Two-sided estimates, uniform for `ω σ ≤ 1` -/

namespace ShellPotentialAux

variable {k : ℕ} [NeZero k] {h σ : ℝ}

theorem shellCurv_nonneg {ω : ℝ} (hω : 0 ≤ ω) (v : ℝ) : 0 ≤ shellCurv ω v := by
  rw [shellCurv_eq]; exact div_nonneg (mul_nonneg hω (ph_nonneg _)) Zb_pos.le

theorem shellSlope_nonneg (ω v : ℝ) : 0 ≤ shellSlope ω v := by
  rw [shellSlope_eq]; exact div_nonneg (ph1_nonneg _) Zb_pos.le

/-- The boundary of the shell is a null set. -/
theorem boundary_null {c l : ℝ} (R : RadialBounds c k l h) (σ : ℝ) :
    stdG (k + 1) {θ : Vec (k + 1) | arg (hazard k h) (shellRadius k h) σ θ = -1} = 0 := by
  have hω := hazard_pos (k := k) R.h_pos.le
  have hm : MeasurableSet {θ : Vec (k + 1) | arg (hazard k h) (shellRadius k h) σ θ = -1} :=
    (isClosed_eq arg_continuous continuous_const).measurableSet
  have hG : Measurable (Function.uncurry fun t v : ℝ =>
      (if hazard k h * (v - shellRadius k h + σ * t) = -1 then 1 else 0 : ENNReal)) := by
    have h1 : Measurable fun p : ℝ × ℝ => hazard k h * (p.2 - shellRadius k h + σ * p.1) := by
      fun_prop
    exact Measurable.ite (measurableSet_eq_fun h1 measurable_const) measurable_const
      measurable_const
  have hsp := lintegral_split (radDens_measurable k) R.law hG
  rw [← lintegral_indicator_one hm]
  refine (lintegral_congr fun θ => ?_).trans (hsp.trans ?_)
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, arg, Pi.one_apply]
  · refine (lintegral_congr fun t => ?_).trans lintegral_zero
    rw [lintegral_eq_zero_iff' (Measurable.aemeasurable (by
      exact (radDens_measurable k).ennreal_ofReal.mul (hG.comp measurable_prodMk_left)))]
    filter_upwards [(Set.countable_singleton (shellRadius k h - σ * t - 1 / hazard k h)).ae_notMem
      volume] with v hv
    rw [if_neg, mul_zero]; · rfl
    intro h1
    refine hv (Set.mem_singleton_iff.2 ?_)
    have h2 : v - shellRadius k h + σ * t = -1 / hazard k h := by rw [← h1]; field_simp
    rw [neg_div] at h2
    linarith

end ShellPotentialAux

/-- The summary display of the shell estimates: `A_σ ≍ ω p_tail`, `B_σ ≍ p_tail / √k` and
`A_σ / B_σ ≍ h`, uniformly for `ω σ ≤ 1`. -/
theorem shell_mass {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (k : ℕ) (l h : ℝ),
    RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k → ∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 →
      Comparable C (shellA k h σ) (hazard k h * tailProb k h) ∧
      Comparable C (shellB k h σ) (tailProb k h / √k) ∧
      Comparable C (shellA k h σ / shellB k h σ) h := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_params hc
  have hcb := cb_pos
  have hc0 : 0 < c := by linarith
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  have hKb : 0 < Kb c K := by rw [Kb]; positivity
  have hR : 0 < 2 * K * Kb c K * c := by positivity
  refine ⟨ε, 100 * c ^ 4 + 2 * K + Kb c K + 2 * K * Kb c K * c, hε, by linarith,
    fun k l h R hk hl hlk σ hσ hωσ => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  obtain ⟨D, M, -⟩ := H k l h R (by linarith) hl hlk
  have hω := hazard_pos (k := k) R.h_pos.le
  have hp := R.tail_pos
  have HA := mass_A hK (M σ hσ hωσ) D
  have HB := mass_B hK (M σ hσ hωσ) D hσ hωσ
  exact ⟨comp_mono (by positivity) (by linarith) (by positivity) HA,
    comp_mono hKb (by linarith) (by positivity) HB,
    comp_mono hR (by linarith) R.h_pos.le (mass_ratio hK R D HA HB)⟩

/-- The remaining expectations over the shell: `P(|r(Y) - r₀ + σ T| ≤ 1/ω) ≍ p_tail`,
`E[ψ'] ≍ p_tail`, `E[ψ'' T²] ≲ A_σ`, and (D.19). -/
theorem shell_moments {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (k : ℕ) (l h : ℝ),
    RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k → ∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 →
      Comparable C ((stdG (k + 1)).real {θ | |shellCoord h σ θ| ≤ 1 / hazard k h}) (tailProb k h) ∧
      Comparable C (∫ θ, shellSlope (hazard k h) (shellCoord h σ θ) ∂stdG (k + 1)) (tailProb k h) ∧
      ∫ θ, shellCurv (hazard k h) (shellCoord h σ θ) * θ 0 ^ 2 ∂stdG (k + 1) ≤ C * shellA k h σ ∧
      ∫ θ, shellCurv (hazard k h) (shellCoord h σ θ) * (rad θ - shellRadius k h) ^ 2 ∂stdG (k + 1) ≤
        C * (shellA k h σ * ((hazard k h)⁻¹ ^ 2 + σ ^ 2)) ∧
      ∫ θ, shellSlope (hazard k h) (shellCoord h σ θ) * (q θ θ / rad θ ^ 3) ∂stdG (k + 1) ≤
        C * (tailProb k h / √k) := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_params hc
  have hcb := cb_pos
  have hc0 : 0 < c := by linarith
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  have h2c : 0 < 2 * K / cb := by positivity
  have hZ := Zb_pos
  have hZ1 := one_le_Zb
  refine ⟨ε, 100 * c ^ 4 + 2 * K ^ 2 + 2 * K + 2 * K / cb, hε,
    by linarith [(by positivity : 0 ≤ 2 * K ^ 2)], fun k l h R hk hl hlk σ hσ hωσ => ?_⟩
  have hK2 : 0 ≤ 2 * K ^ 2 := by positivity
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  obtain ⟨D, M, -⟩ := H k l h R (by linarith) hl hlk
  replace M := M σ hσ hωσ
  have hω := hazard_pos (k := k) R.h_pos.le
  have hp := R.tail_pos
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have HA := (mass_A hK M D).1
  rw [div_le_iff₀ (by positivity)] at HA
  have HA0 : 0 < shellA k h σ := comp_pos (by positivity) (by positivity) (mass_A hK M D)
  have ea (θ : Vec (k + 1)) :
    hazard k h * shellCoord h σ θ = arg (hazard k h) (shellRadius k h) σ θ := rfl
  have div_Z {x : ℝ} (hx : 0 ≤ x) : x / Zb ≤ x := div_le_self hx hZ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hS : MeasurableSet {θ : Vec (k + 1) | |shellCoord h σ θ| ≤ 1 / hazard k h} := by
      have : Continuous (shellCoord (k := k) h σ) := by
        have := rad_continuous (k := k)
        unfold shellCoord; fun_prop
      exact (isClosed_le this.abs continuous_const).measurableSet
    have hiff (θ : Vec (k + 1)) : |shellCoord h σ θ| ≤ 1 / hazard k h ↔
        |arg (hazard k h) (shellRadius k h) σ θ| ≤ 1 := by
      rw [← ea, abs_mul, abs_of_pos hω, le_div_iff₀ hω, mul_comm]
    refine comp_mono (a := K) (by linarith) (by linarith) hp.le ⟨M.lower.trans ?_, ?_⟩
    · refine measureReal_mono fun θ hθ => ?_
      rw [Set.mem_ofPred_eq, hiff]; exact hθ.1.trans (by norm_num)
    · rw [← integral_indicator_one hS]
      refine le_trans (integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS) M.int ?_) M.upper
      have h0 : ∀ᵐ θ : Vec (k + 1) ∂stdG (k + 1), arg (hazard k h) (shellRadius k h) σ θ ≠ -1 := by
        rw [ae_iff]; simpa using boundary_null R σ
      filter_upwards [h0] with θ hθ
      by_cases hm : θ ∈ {θ : Vec (k + 1) | |shellCoord h σ θ| ≤ 1 / hazard k h}
      · rw [Set.indicator_of_mem hm]
        rw [Set.mem_ofPred_eq, hiff] at hm
        refine le_trans ?_ (ind_le_dom θ)
        rw [ind, if_pos (lt_of_le_of_ne (abs_le.1 hm).1 (Ne.symm hθ))]; rfl
      · rw [Set.indicator_of_notMem hm]; exact dom_nonneg θ
  · simp only [shellSlope_eq, ea, integral_div]
    have h1 := M.le (F := fun θ => ph1 (arg (hazard k h) (shellRadius k h) σ θ)) (C := 2)
      (by norm_num) (fun θ => ph1_nonneg _) fun θ => (ph1_le_ind _).trans
        (mul_le_mul_of_nonneg_left (ind_le_dom θ) (by norm_num))
    have h2 := M.ge (F := fun θ => ph1 (arg (hazard k h) (shellRadius k h) σ θ)) hcb.le ph1_int
      (fun θ => ph1_nonneg _) fun θ hθ => ph1_good hθ
    refine ⟨?_, ?_⟩
    · have h3 : tailProb k h / (100 * c ^ 4 + 2 * K ^ 2 + 2 * K + 2 * K / cb) ≤
          tailProb k h / (2 * K / cb) := div_le_div_of_nonneg_left hp.le h2c (by linarith)
      refine h3.trans ?_
      rw [le_div_iff₀ hZ]
      calc _ ≤ tailProb k h / (2 * K / cb) * 2 := by gcongr; exact Zb_le
        _ = cb * (tailProb k h / K) := by field_simp
        _ ≤ _ := h2
    · refine (div_Z (integral_nonneg fun θ => ph1_nonneg _)).trans (h1.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  · have h1 := M.le (F := fun θ => shellCurv (hazard k h) (shellCoord h σ θ) * θ 0 ^ 2) hω.le
      (fun θ => mul_nonneg (shellCurv_nonneg hω.le _) (sq_nonneg _)) fun θ => by
        rw [shellCurv_eq, ea, dom]
        have e1 := ph_le_ind (arg (hazard k h) (shellRadius k h) σ θ)
        have e2 : hazard k h * ph (arg (hazard k h) (shellRadius k h) σ θ) / Zb ≤
            hazard k h * ind (arg (hazard k h) (shellRadius k h) σ θ) :=
          (div_Z (mul_nonneg hω.le (ph_nonneg _))).trans (mul_le_mul_of_nonneg_left e1 hω.le)
        have e3 : θ 0 ^ 2 ≤ (1 + θ 0 ^ 2) *
            (1 + (hazard k h * (rad θ - shellRadius k h)) ^ 2) := by
          nlinarith [sq_nonneg (hazard k h * (rad θ - shellRadius k h)),
            mul_nonneg (sq_nonneg (θ 0)) (sq_nonneg (hazard k h * (rad θ - shellRadius k h)))]
        have := mul_le_mul e2 e3 (sq_nonneg _) (mul_nonneg hω.le (ind_nonneg _))
        linarith
    refine h1.trans ?_
    calc _ = K * (hazard k h * tailProb k h) := by ring
      _ ≤ K * (shellA k h σ * (2 * K)) := by gcongr
      _ = 2 * K ^ 2 * shellA k h σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) HA0.le
  · have h1 := M.le (F := fun θ => shellCurv (hazard k h) (shellCoord h σ θ) *
      (rad θ - shellRadius k h) ^ 2) (C := (hazard k h)⁻¹) (by positivity)
      (fun θ => mul_nonneg (shellCurv_nonneg hω.le _) (sq_nonneg _)) fun θ => by
        rw [shellCurv_eq, ea, dom]
        have e1 := ph_le_ind (arg (hazard k h) (shellRadius k h) σ θ)
        have e2 : hazard k h * ph (arg (hazard k h) (shellRadius k h) σ θ) / Zb ≤
            hazard k h * ind (arg (hazard k h) (shellRadius k h) σ θ) :=
          (div_Z (mul_nonneg hω.le (ph_nonneg _))).trans (mul_le_mul_of_nonneg_left e1 hω.le)
        have e3 : (hazard k h * (rad θ - shellRadius k h)) ^ 2 ≤ (1 + θ 0 ^ 2) *
            (1 + (hazard k h * (rad θ - shellRadius k h)) ^ 2) := by
          nlinarith [sq_nonneg (θ 0), sq_nonneg (hazard k h * (rad θ - shellRadius k h)),
            mul_nonneg (sq_nonneg (θ 0)) (sq_nonneg (hazard k h * (rad θ - shellRadius k h)))]
        have e4 := mul_le_mul e2 e3 (sq_nonneg _) (mul_nonneg hω.le (ind_nonneg _))
        have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ (hazard k h)⁻¹ ^ 2)
        refine le_trans (le_of_eq ?_) (e5.trans (le_of_eq ?_)) <;> field_simp
    refine h1.trans ?_
    calc _ = K * (hazard k h)⁻¹ ^ 2 * (hazard k h * tailProb k h) := by field_simp
      _ ≤ K * (hazard k h)⁻¹ ^ 2 * (shellA k h σ * (2 * K)) := by gcongr
      _ = 2 * K ^ 2 * (shellA k h σ * (hazard k h)⁻¹ ^ 2) := by ring
      _ ≤ _ := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg σ]) HA0.le
  · have h1 := M.le (F := fun θ => shellSlope (hazard k h) (shellCoord h σ θ) *
      (q θ θ / rad θ ^ 3)) (C := 2 / √k) (by positivity)
      (fun θ => mul_nonneg (shellSlope_nonneg _ _)
        (div_nonneg (q_nonneg _) (pow_nonneg (rad_pos θ).le 3))) fun θ => by
        have hr := rad_pos θ
        rw [shellSlope_eq, ea]
        have e1 := (div_Z (ph1_nonneg (arg (hazard k h) (shellRadius k h) σ θ))).trans
          ((ph1_le_ind _).trans (mul_le_mul_of_nonneg_left (ind_le_dom θ) (by norm_num)))
        have e2 : q θ θ / rad θ ^ 3 ≤ 1 / √k := by
          rw [div_le_div_iff₀ (by positivity) hx, one_mul]
          have h3 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith
          calc _ ≤ rad θ ^ 2 * rad θ := mul_le_mul h3 (rad_ge θ) hx.le (sq_nonneg _)
            _ = _ := by ring
        have := mul_le_mul e1 e2 (div_nonneg (q_nonneg _) (pow_nonneg hr.le 3))
          (mul_nonneg (by norm_num) (dom_nonneg θ))
        refine this.trans_eq ?_
        ring
    refine h1.trans ?_
    calc _ = 2 * K * (tailProb k h / √k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The tuning (D.14) has a solution with `σ² ≍ h⁻¹`. -/
theorem shell_tuning {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (k : ℕ) (l h : ℝ),
    RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∃ σ, ShellTuned k h σ ∧ Comparable C (σ ^ 2) h⁻¹ := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_params hc
  have hcb := cb_pos
  have hc0 : 0 < c := by linarith
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  have hKb : 0 < Kb c K := by rw [Kb]; positivity
  have hR : 0 < 4 * K * Kb c K * c := by positivity
  refine ⟨ε, 100 * c ^ 4 + 4 * K * Kb c K * c, hε, by linarith, fun k l h R hk hl hlk => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  obtain ⟨-, -, σ, h1, h2⟩ := H k l h R (by linarith) hl hlk
  exact ⟨σ, h1, comp_mono hR (by linarith) (inv_nonneg.2 R.h_pos.le) h2⟩

end FisherRaoGVI
