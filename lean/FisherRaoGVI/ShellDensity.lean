module

public import FisherRaoGVI.Stein
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Theorem 6.5: the density of the radius `r(Y) = √(k + ‖Y‖²)`

The threshold `r₀` is chosen by the logarithmic slope `l = -(log f)'(r₀)` of the density. Strong
log-concavity, `(log f)'' ≤ -1`, gives every estimate below, with no asymptotics for the Gamma
function. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace FisherRaoGVI

namespace ShellDensityAux

/-- `-log` of the unnormalized density of `r(Y)` on `(s, ∞)`, where `s = √k` and `m = k / 2 - 1`. -/
noncomputable def phi (s m v : ℝ) : ℝ :=
  v ^ 2 / 2 - Real.log v - m * (Real.log (v - s) + Real.log (v + s))

/-- Radial part of Lebesgue measure, from the volume of balls. -/
theorem map_norm (n : ℕ) : (volume : Measure (Vec (n + 2))).map norm =
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity fun ρ =>
      volume (Metric.ball (0 : Vec (n + 2)) 1) * ENNReal.ofReal ((n + 2) * ρ ^ (n + 1)) := by
  set A := volume (Metric.ball (0 : Vec (n + 2)) 1)
  have hA : A ≠ ⊤ := measure_ball_lt_top.ne
  have hball : ∀ r : ℝ, volume (Metric.ball (0 : Vec (n + 2)) r) =
      ENNReal.ofReal (max r 0 ^ (n + 2)) * A := fun r => by
    rcases le_total r 0 with h | h
    · simp [Metric.ball_eq_empty.2 h, max_eq_right h]
    · rw [max_eq_left h]; simpa using Measure.addHaar_ball volume (0 : Vec (n + 2)) h
  have hpre : ∀ a b : ℝ, (norm : Vec (n + 2) → ℝ) ⁻¹' Set.Ico a b =
      Metric.ball 0 b \ Metric.ball 0 a := fun a b => by
    ext z; simp [and_comm]
  have hval : ∀ a b : ℝ, a < b → (volume : Measure (Vec (n + 2))).map norm (Set.Ico a b) =
      ENNReal.ofReal (max b 0 ^ (n + 2) - max a 0 ^ (n + 2)) * A := fun a b hab => by
    rw [Measure.map_apply measurable_norm measurableSet_Ico, hpre,
      measure_sdiff (Metric.ball_subset_ball hab.le) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, hball, hball, ENNReal.ofReal_sub _ (by positivity),
      ENNReal.sub_mul fun _ _ => hA]
  refine Measure.ext_of_Ico' _ _ (fun a b hab => ?_) fun a b hab => ?_
  · rw [hval a b hab]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  · have hab' : max a 0 ≤ max b 0 := max_le_max_right 0 hab.le
    rw [hval a b hab, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico, lintegral_const_mul' _ _ hA, mul_comm]
    congr 1
    have hset : (Set.Ico a b ∩ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.Ioc (max a 0) (max b 0) := by
      have h0 : (Set.Ioc (max a 0) (max b 0) : Set ℝ) = Set.Ioc a b ∩ Set.Ioi 0 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff, le_max_iff]
        constructor
        · rintro ⟨⟨h1, h3⟩, h2 | h2⟩
          · exact ⟨⟨h1, h2⟩, h3⟩
          · linarith
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, .inl h2⟩
      rw [h0]
      exact Ico_ae_eq_Ioc.inter (Filter.EventuallyEq.refl _ _)
    rw [setLIntegral_congr hset, ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun ρ : ℝ => ((n : ℝ) + 2) * ρ ^ (n + 1)).integrableOn_Ioc),
      ← intervalIntegral.integral_of_le hab', intervalIntegral.integral_const_mul, integral_pow]
    · congr 1
      push_cast
      field_simp
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have : 0 < ρ := (le_max_right a 0).trans_lt hρ.1
      positivity

theorem lintegral_norm (n : ℕ) : ∃ A : ENNReal, A ≠ ⊤ ∧ ∀ F : ℝ → ENNReal, Measurable F →
    ∫⁻ z : Vec (n + 2), F ‖z‖ =
      A * ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (n + 1)) * F ρ := by
  have hB : volume (Metric.ball (0 : Vec (n + 2)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hC : volume (Metric.ball (0 : Vec (n + 2)) 1) * ENNReal.ofReal (n + 2) ≠ ⊤ :=
    ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  refine ⟨_, hC, fun F hF => ?_⟩
  rw [← lintegral_map hF measurable_norm, map_norm,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, ← lintegral_const_mul' _ _ hC]
  refine lintegral_congr fun ρ => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (by positivity)]
  ring

/-- Change of variables `v = √(k + ρ²)`. -/
theorem lintegral_shell {k : ℝ} (hk : 0 < k) (G : ℝ → ENNReal) :
    ∫⁻ v in Set.Ioi √k, G v =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ / √(k + ρ ^ 2)) * G (√(k + ρ ^ 2)) := by
  have him : (fun ρ : ℝ => √(k + ρ ^ 2)) '' Set.Ioi 0 = Set.Ioi √k := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact Real.sqrt_lt_sqrt hk.le (by nlinarith)
    · intro hv
      have hv0 : 0 < v := (Real.sqrt_nonneg k).trans_lt hv
      have h : k < v ^ 2 := (Real.sqrt_lt' hv0).1 hv
      exact ⟨√(v ^ 2 - k), Real.sqrt_pos.2 (by linarith), by
        rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_sq hv0.le]⟩
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun ρ => ρ / √(k + ρ ^ 2))]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ : 0 < ρ := hρ
    rw [abs_of_nonneg (by positivity)]
  · intro ρ _
    have h := ((hasDerivAt_pow 2 ρ).const_add k).sqrt (by positivity)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have : 0 < √(k + ρ ^ 2) := by positivity
    field_simp
    norm_num
  · intro a ha b hb h
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    have h := (Real.sqrt_inj (by positivity) (by positivity)).1 h
    exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 (by linarith)

theorem exp_neg_phi (n : ℕ) {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    Real.exp (-phi (√k) (n / 2) (√(k + ρ ^ 2))) =
      Real.exp (-(k + ρ ^ 2) / 2) * √(k + ρ ^ 2) * ρ ^ n := by
  have hT : 0 < √(k + ρ ^ 2) := by positivity
  have hlt : √k < √(k + ρ ^ 2) := Real.sqrt_lt_sqrt hk.le (by nlinarith)
  have h1 : Real.log (√(k + ρ ^ 2) - √k) + Real.log (√(k + ρ ^ 2) + √k) = 2 * Real.log ρ := by
    rw [← Real.log_mul (by linarith) (by positivity), show
      (√(k + ρ ^ 2) - √k) * (√(k + ρ ^ 2) + √k) = √(k + ρ ^ 2) ^ 2 - √k ^ 2 by ring,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hk.le, add_sub_cancel_left, Real.log_pow]
    norm_num
  rw [phi, h1, Real.sq_sqrt (by positivity), show -((k + ρ ^ 2) / 2 - Real.log √(k + ρ ^ 2) -
    n / 2 * (2 * Real.log ρ)) = -(k + ρ ^ 2) / 2 + Real.log √(k + ρ ^ 2) + n * Real.log ρ by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hT, Real.exp_nat_mul, Real.exp_log hρ]

theorem integrable_exp_quad {d : ℕ} {b : ℝ} (hb : 0 < b) (w : Vec d) :
    Integrable (fun v : Vec d => Real.exp (-b * ‖v‖ ^ 2 + inner ℝ w v)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    1 w).re
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [one_mul]
  rw [show (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + ((inner ℝ w v : ℝ) : ℂ)) =
    ((-b * ‖v‖ ^ 2 + inner ℝ w v : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- The standard Gaussian has a Lebesgue density proportional to `exp (-‖z‖² / 2)`. -/
theorem stdG_density (d : ℕ) : ∃ c : ℝ, stdG d =
    volume.withDensity fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c)) := by
  have hi : Integrable (fun v : Vec d => Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
    simpa using integrable_exp_quad (d := d) (b := 1 / 2) (by norm_num) 0
  set Z : ℝ := ∫ v : Vec d, Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) with hZ
  have hZpos : 0 < Z := integral_exp_pos hi
  have hexp : ∀ z : Vec d, Real.exp (-‖z‖ ^ 2 / 2 - Real.log Z) =
      Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := fun z => by
    rw [Real.exp_sub, Real.exp_log hZpos, div_eq_inv_mul]; congr 2; ring
  refine ⟨Real.log Z, ?_⟩
  simp_rw [hexp]
  have : IsFiniteMeasure (volume.withDensity fun z : Vec d =>
      ENNReal.ofReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) :=
    isFiniteMeasure_withDensity_ofReal (hi.const_mul _).2
  apply Measure.ext_of_charFun
  ext t
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num)
  have hZ' : (Z : ℂ) = ∫ v : Vec d, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := by
    rw [hZ, ← integral_complex_ofReal]; congr 1; ext v; push_cast; rfl
  rw [← h0, ← hZ'] at h1
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h2 : ∀ x : Vec d, (ENNReal.ofReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))).toReal •
      Complex.exp (inner ℝ x t * Complex.I) =
      (Z : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * inner ℝ t x) := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), Complex.exp_add, real_inner_comm, Complex.real_smul,
      mul_comm Complex.I]
    push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
  congr 1
  rw [Complex.I_sq]; ring

/-- The law of `r(Y)` has density `a exp (-φ)` on `(√k, ∞)`, with `k = n + 2`. -/
theorem shell_law (n : ℕ) : ∃ a : ℝ, 0 ≤ a ∧
    (stdG (n + 2)).map (fun y => √(((n + 2 : ℕ) : ℝ) + ‖y‖ ^ 2)) =
      volume.withDensity fun v => ENNReal.ofReal
        (if √((n + 2 : ℕ) : ℝ) < v then a * Real.exp (-phi (√((n + 2 : ℕ) : ℝ)) (n / 2) v) else 0) := by
  obtain ⟨c, hc⟩ := stdG_density (n + 2)
  set k : ℝ := ((n + 2 : ℕ) : ℝ) with hkdef
  have hk : 0 < k := by positivity
  obtain ⟨A, hAtop, hnorm⟩ := lintegral_norm n
  refine ⟨A.toReal * Real.exp (k / 2 - c), by positivity, ?_⟩
  have hT : Measurable fun y : Vec (n + 2) => √(k + ‖y‖ ^ 2) := by fun_prop
  ext S hS
  have hSi : Measurable (S.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hS
  rw [Measure.map_apply hT hS, hc, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT hS), ← lintegral_indicator hS]
  have hF : Measurable fun ρ : ℝ => ENNReal.ofReal (Real.exp (-ρ ^ 2 / 2 - c)) *
      S.indicator (fun _ => (1 : ENNReal)) (√(k + ρ ^ 2)) := by
    exact Measurable.mul (by fun_prop) (hSi.comp (by fun_prop))
  have hL := hnorm _ hF
  have hR := lintegral_shell hk fun v =>
    ENNReal.ofReal (A.toReal * Real.exp (k / 2 - c) * Real.exp (-phi (√k) (n / 2) v)) *
      S.indicator (fun _ => (1 : ENNReal)) v
  rw [← lintegral_indicator measurableSet_Ioi] at hR
  have h1 : ∀ z : Vec (n + 2), ((fun y : Vec (n + 2) => √(k + ‖y‖ ^ 2)) ⁻¹' S).indicator
      (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c))) z =
      ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c)) *
      S.indicator (fun _ => (1 : ENNReal)) (√(k + ‖z‖ ^ 2)) := fun z => by
    by_cases h : √(k + ‖z‖ ^ 2) ∈ S <;> simp [Set.indicator, h]
  have h2 : ∀ v : ℝ, S.indicator (fun v => ENNReal.ofReal
      (if √k < v then A.toReal * Real.exp (k / 2 - c) * Real.exp (-phi (√k) (n / 2) v) else 0)) v =
      (Set.Ioi √k).indicator (fun v =>
        ENNReal.ofReal (A.toReal * Real.exp (k / 2 - c) * Real.exp (-phi (√k) (n / 2) v)) *
        S.indicator (fun _ => (1 : ENNReal)) v) v := fun v => by
    by_cases h : v ∈ S <;> by_cases h' : √k < v <;> simp [Set.indicator, h, h']
  simp_rw [h1, h2]
  rw [hL, hR, ← lintegral_const_mul' _ _ hAtop]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ : 0 < ρ := hρ
  rw [exp_neg_phi n hk hρ, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  nth_rewrite 1 [← ENNReal.ofReal_toReal hAtop]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hT0 : 0 < √(k + ρ ^ 2) := by positivity
  have he : Real.exp (-ρ ^ 2 / 2 - c) = Real.exp (k / 2 - c) * Real.exp (-(k + ρ ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he, pow_succ]
  field_simp

theorem log_le {x v : ℝ} (hx : 0 < x) (hv : 0 < x + v) :
    Real.log (x + v) ≤ Real.log x + v / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hx)
  rw [Real.log_div hv.ne' hx.ne', add_div, div_self hx.ne'] at h
  linarith

theorem le_log {x v : ℝ} (hx : 0 < x) (hv : |v| ≤ x / 2) :
    Real.log x + v / x - 2 * (v / x) ^ 2 ≤ Real.log (x + v) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hv' : 0 < x + v := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hv' hx)
  rw [Real.log_div hv'.ne' hx.ne'] at h
  have ht : -(1 / 2) ≤ v / x := by rw [le_div_iff₀ hx]; linarith
  have h3 : v / x - 2 * (v / x) ^ 2 ≤ 1 - ((x + v) / x)⁻¹ := by
    rw [add_div, div_self hx.ne']
    set t := v / x
    have : 0 < 1 + t := by linarith
    rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring, le_div_iff₀ this]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 + 2 * t)]
  linarith

/-- The slope `φ'`. -/
noncomputable def slope (s m r : ℝ) : ℝ := r - 1 / r - m * (1 / (r - s) + 1 / (r + s))

theorem phi_ge {s m r v : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hr : s < r) (hv : s < r + v) :
    phi s m r + slope s m r * v + v ^ 2 / 2 ≤ phi s m (r + v) := by
  have h1 := log_le (x := r) (v := v) (by linarith) (by linarith)
  have h2 := log_le (x := r - s) (v := v) (by linarith) (by linarith)
  have h3 := log_le (x := r + s) (v := v) (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hm
  rw [phi, phi, slope, show r + v - s = r - s + v by ring, show r + v + s = r + s + v by ring]
  ring_nf at h1 h4 ⊢
  linarith

theorem phi_le {s m r v : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hr : s < r) (hv : |v| ≤ (r - s) / 2) :
    phi s m (r + v) ≤ phi s m r + slope s m r * v + v ^ 2 / 2 + 2 * (v / r) ^ 2 +
      m * (2 * (v / (r - s)) ^ 2 + 2 * (v / (r + s)) ^ 2) := by
  have h1 := le_log (x := r) (v := v) (by linarith) (by linarith)
  have h2 := le_log (x := r - s) (v := v) (by linarith) (by linarith)
  have h3 := le_log (x := r + s) (v := v) (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hm
  rw [phi, phi, slope, show r + v - s = r - s + v by ring, show r + v + s = r + s + v by ring]
  ring_nf at h1 h4 ⊢
  linarith

/-- The threshold: a point with prescribed slope, of order `√k`. -/
theorem exists_threshold {k l : ℝ} (hk : 10000 ≤ k) (hl : 0 ≤ l) (hlk : l ≤ √k) :
    ∃ r, 0 < r ∧ 2 * k - 2 ≤ r ^ 2 ∧ r ^ 2 ≤ 4 * k ∧ slope (√k) ((k - 2) / 2) r = l := by
  set s := √k with hs
  have hs2 : s ^ 2 = k := Real.sq_sqrt (by linarith)
  have hs100 : 100 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  set u := √(2 * k - 2) with hu
  have hu2 : u ^ 2 = 2 * k - 2 := Real.sq_sqrt (by linarith)
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hsu : s < u := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hu2s : u ≤ 2 * s := by nlinarith
  have hcont : ContinuousOn (slope s ((k - 2) / 2)) (Set.Icc u (2 * s)) := by
    unfold slope
    have h1 : ∀ x ∈ Set.Icc u (2 * s), x ≠ 0 := fun x hx => by linarith [hx.1]
    have h2 : ∀ x ∈ Set.Icc u (2 * s), x - s ≠ 0 := fun x hx => by linarith [hx.1]
    have h3 : ∀ x ∈ Set.Icc u (2 * s), x + s ≠ 0 := fun x hx => by linarith [hx.1]
    fun_prop (disch := assumption)
  have hsl : ∀ r, s < r → slope s ((k - 2) / 2) r = r - 1 / r - (k - 2) * r / (r ^ 2 - k) := by
    intro r hr
    have h0 : r ≠ 0 := by linarith
    have h1 : r - s ≠ 0 := by linarith
    have h2 : r + s ≠ 0 := by linarith
    rw [slope, ← hs2, show r ^ 2 - s ^ 2 = (r - s) * (r + s) by ring]
    field_simp
    ring
  have hlo : slope s ((k - 2) / 2) u ≤ l := by
    rw [hsl u hsu, hu2, show 2 * k - 2 - k = k - 2 by ring,
      mul_div_cancel_left₀ _ (by linarith : k - 2 ≠ 0)]
    have : 0 < 1 / u := by positivity
    linarith
  have hhi : l ≤ slope s ((k - 2) / 2) (2 * s) := by
    rw [hsl _ (by linarith), show (2 * s) ^ 2 - k = 3 * k by rw [mul_pow, hs2]; ring]
    have h1 : 1 / (2 * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : (k - 2) * (2 * s) / (3 * k) ≤ 2 * s / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  obtain ⟨r, hr, hrl⟩ := intermediate_value_Icc hu2s hcont ⟨hlo, hhi⟩
  refine ⟨r, hu0.trans_le hr.1, ?_, ?_, hrl⟩
  · rw [← hu2]; exact pow_le_pow_left₀ hu0.le hr.1 2
  · have := pow_le_pow_left₀ (hu0.le.trans hr.1) hr.2 2
    rw [mul_pow, hs2] at this; linarith

theorem phi_le_const {k l r v : ℝ} (hk : 10000 ≤ k) (hl : 1 ≤ l) (hr0 : 0 < r)
    (hr : 2 * k - 2 ≤ r ^ 2) (hsl : slope (√k) ((k - 2) / 2) r = l) (hv : |v| ≤ 3 / l) :
    √k < r + v ∧ phi (√k) ((k - 2) / 2) (r + v) ≤ phi (√k) ((k - 2) / 2) r + 400 := by
  set s := √k with hs
  have hs2 : s ^ 2 = k := Real.sq_sqrt (by linarith)
  have hs100 : 100 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hsr : s / 4 ≤ r - s := by nlinarith
  have hv3 : |v| ≤ 3 := hv.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hv9 : v ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  have hlv : l * v ≤ 3 := by
    rw [le_div_iff₀ (by linarith)] at hv
    nlinarith [le_abs_self v]
  refine ⟨by linarith [(abs_le.1 hv3).1], ?_⟩
  have h := phi_le (s := s) (m := (k - 2) / 2) (r := r) (v := v) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have key : ∀ x, s / 4 ≤ x → (v / x) ^ 2 ≤ 144 / k := fun x hx => by
    have hx0 : 0 < x := by linarith
    rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
    have : k ≤ 16 * x ^ 2 := by rw [← hs2]; nlinarith
    nlinarith
  have h1 := key r (by linarith)
  have h2 := key (r - s) hsr
  have h3 := key (r + s) (by linarith)
  have h4 : (k - 2) / 2 * (2 * (v / (r - s)) ^ 2 + 2 * (v / (r + s)) ^ 2) ≤ 288 := by
    calc _ ≤ (k - 2) / 2 * (2 * (144 / k) + 2 * (144 / k)) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ 288 := by
          rw [show (k - 2) / 2 * (2 * (144 / k) + 2 * (144 / k)) = 288 * (k - 2) / k by ring,
            div_le_iff₀ (by linarith)]
          linarith
  have h5 : 144 / k ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [hsl] at h
  linarith

/-- A probability density below a tilted Gaussian at `r` is not small at `r`. -/
theorem mass_bound {f : ℝ → ℝ} {r l : ℝ} (hf0 : 0 ≤ f r)
    (hint : ∫⁻ v, ENNReal.ofReal (f v) = 1)
    (hf : ∀ v, f (r + v) ≤ f r * Real.exp (-(l * v + v ^ 2 / 2))) :
    Real.exp (-l ^ 2 / 2) / √(2 * Real.pi) ≤ f r := by
  have h1 : ∀ v, f (r + v) ≤ f r * (√(2 * Real.pi) * Real.exp (l ^ 2 / 2)) *
      gaussianPDFReal (-l) 1 v := fun v => by
    refine (hf v).trans (le_of_eq ?_)
    have : 0 < √(2 * Real.pi) := by positivity
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    rw [show f r * (√(2 * Real.pi) * Real.exp (l ^ 2 / 2)) *
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(v - -l) ^ 2 / 2)) = f r * (Real.exp (l ^ 2 / 2) *
      Real.exp (-(v - -l) ^ 2 / 2)) by field_simp, ← Real.exp_add]
    congr 2; ring
  have h2 : (1 : ENNReal) ≤ ENNReal.ofReal (f r * (√(2 * Real.pi) * Real.exp (l ^ 2 / 2))) := by
    calc (1 : ENNReal) = ∫⁻ v, ENNReal.ofReal (f (r + v)) := by
          rw [← hint, lintegral_add_left_eq_self (fun v => ENNReal.ofReal (f v)) r]
      _ ≤ ∫⁻ v, ENNReal.ofReal (f r * (√(2 * Real.pi) * Real.exp (l ^ 2 / 2))) *
            ENNReal.ofReal (gaussianPDFReal (-l) 1 v) := by
          refine lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (h1 v)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  have h3 := ENNReal.one_le_ofReal.1 h2
  rw [div_le_iff₀ (by positivity), neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

end ShellDensityAux

end FisherRaoGVI
