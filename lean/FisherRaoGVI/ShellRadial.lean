module

public import FisherRaoGVI.ShellDefs
public import FisherRaoGVI.ShellDensity
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Appendix D.4: the Gaussian shell estimates, (D.13) and (D.17)

`f_r = C exp (-φ)` with the potential `φ` of `ShellDensity`, whose convexity gives the tail, hazard
and density bounds; the same bounds at `√(2k)` give `f_k(k) ≍ k^{-1/2}`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace FisherRaoGVI

/-- The slope `φ'` of `ShellDensity`. -/
local notation "slp" => ShellDensityAux.slope

namespace ShellRadialAux

open ShellDensityAux hiding slope

/-- The constant `C` in `f_r = C exp (-φ)`. -/
noncomputable def nc (k : ℕ) : ℝ :=
  2 * Real.exp (k / 2) / (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2))

theorem nc_pos {k : ℕ} (hk : 0 < k) : 0 < nc k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k / 2)
  unfold nc
  positivity

theorem above_sqrt {k : ℕ} {v : ℝ} (hv : √(k : ℝ) < v) : 0 < v ∧ 0 < v ^ 2 - k := by
  have hv0 : 0 < v := (Real.sqrt_nonneg _).trans_lt hv
  exact ⟨hv0, sub_pos.2 ((Real.sqrt_lt' hv0).1 hv)⟩

theorem radDens_eq {k : ℕ} {v : ℝ} (hv : √(k : ℝ) < v) :
    radDens k v = nc k * Real.exp (-phi (√k) (((k : ℝ) - 2) / 2) v) := by
  obtain ⟨hv0, hq⟩ := above_sqrt hv
  have hs := Real.sqrt_nonneg (k : ℝ)
  have h1 : Real.log (v - √k) + Real.log (v + √k) = Real.log (v ^ 2 - k) := by
    rw [← Real.log_mul (by linarith) (by linarith),
      show (v - √k) * (v + √k) = v ^ 2 - √k ^ 2 by ring, Real.sq_sqrt (by positivity)]
  rw [radDens, if_pos hv, chiSqDens, if_pos hq, phi, h1, nc, Real.rpow_def_of_pos hq,
    show -(v ^ 2 / 2 - Real.log v - ((k : ℝ) - 2) / 2 * Real.log (v ^ 2 - k)) =
      Real.log v + (Real.log (v ^ 2 - k) * (k / 2 - 1) + -(v ^ 2 - k) / 2) - k / 2 by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hv0]
  field_simp

theorem chiSqDens_nonneg {k : ℕ} (hk : 0 < k) (v : ℝ) : 0 ≤ chiSqDens k v := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k / 2)
  unfold chiSqDens
  split_ifs <;> positivity

theorem radDens_nonneg (k : ℕ) (v : ℝ) : 0 ≤ radDens k v := by
  by_cases hv : √(k : ℝ) < v
  · rcases k.eq_zero_or_pos with rfl | hk
    · simp [radDens, chiSqDens]
    · rw [radDens_eq hv]; exact mul_nonneg (nc_pos hk).le (Real.exp_pos _).le
  · rw [radDens, if_neg hv]

theorem phi_deriv {s m v : ℝ} (hs : 0 ≤ s) (hv : s < v) : HasDerivAt (phi s m) (slp s m v) v := by
  have h1 := (hasDerivAt_pow 2 v).div_const 2
  have h2 := Real.hasDerivAt_log (by linarith : v ≠ 0)
  have h3 := ((hasDerivAt_id v).sub_const s).log (by simp only [id]; linarith)
  have h4 := ((hasDerivAt_id v).add_const s).log (by simp only [id]; linarith)
  refine ((h1.sub h2).sub ((h3.add h4).const_mul m)).congr_deriv ?_
  simp [ShellDensityAux.slope]

theorem slope_deriv {s m v : ℝ} (hs : 0 ≤ s) (hv : s < v) :
    HasDerivAt (slp s m) (1 + 1 / v ^ 2 + m * (1 / (v - s) ^ 2 + 1 / (v + s) ^ 2)) v := by
  have h2 := (hasDerivAt_id v).inv (by simp only [id]; linarith)
  have h3 := ((hasDerivAt_id v).sub_const s).inv (by simp only [id]; linarith)
  have h4 := ((hasDerivAt_id v).add_const s).inv (by simp only [id]; linarith)
  have h := ((hasDerivAt_id v).sub h2).sub ((h3.add h4).const_mul m)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · simp only [id]; ring
  · simp [ShellDensityAux.slope]

theorem deriv_log_radDens {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : √(k : ℝ) < v) :
    deriv (fun v => Real.log (radDens k v)) v = -slp (√k) (((k : ℝ) - 2) / 2) v := by
  refine HasDerivAt.deriv (((phi_deriv (Real.sqrt_nonneg _) hv).const_sub
    (Real.log (nc k))).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hv] with x hx
  rw [radDens_eq hx, Real.log_mul (nc_pos hk).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- `f_r` lies below its tangent Gaussian at every point. -/
theorem radDens_tangent {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : √(k : ℝ) < r) (v : ℝ) :
    radDens k (r + v) ≤ radDens k r *
      Real.exp (-(slp (√k) (((k : ℝ) - 2) / 2) r * v + v ^ 2 / 2)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hv : √(k : ℝ) < r + v
  · rw [radDens_eq hv, radDens_eq hr, mul_assoc, ← Real.exp_add]
    have := phi_ge (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ ((k : ℝ) - 2) / 2) hr hv
    have := nc_pos (by omega : 0 < k)
    gcongr
    linarith
  · rw [show radDens k (r + v) = 0 from if_neg hv]
    exact mul_nonneg (radDens_nonneg k r) (Real.exp_pos _).le

/-- Change of variables `u = v² - k`. -/
theorem lintegral_sq (k : ℕ) (G : ℝ → ENNReal) :
    ∫⁻ v in Set.Ioi √(k : ℝ), ENNReal.ofReal (2 * v) * G (v ^ 2 - k) = ∫⁻ u in Set.Ioi 0, G u := by
  have him : (fun v : ℝ => v ^ 2 - k) '' Set.Ioi √(k : ℝ) = Set.Ioi 0 := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (above_sqrt hv).2
    · intro hu
      have hu : 0 < u := hu
      exact ⟨√(k + u), Real.sqrt_lt_sqrt (by positivity) (by linarith), by
        simp only; rw [Real.sq_sqrt (by positivity)]; ring⟩
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun v => 2 * v)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have := (above_sqrt hv).1
    rw [abs_of_nonneg (by positivity)]
  · intro v _
    simpa using ((hasDerivAt_pow 2 v).sub_const (k : ℝ)).hasDerivWithinAt
  · intro a ha b hb h
    have ha := (above_sqrt ha).1
    have hb := (above_sqrt hb).1
    simp only at h
    exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 (by linarith)

theorem lintegral_chiSqDens {k : ℕ} (hk : 0 < k) :
    ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (chiSqDens k v) = 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hG := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k / 2)
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < k / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div_one_div] at h
  have hi : IntegrableOn (fun t : ℝ => t ^ ((k : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * t)))
      (Set.Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (by positivity : (0 : ℝ) < 2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2)).ne h
  rw [setLIntegral_congr_fun (g := fun v => ENNReal.ofReal ((2 ^ ((k : ℝ) / 2) *
    Real.Gamma (k / 2))⁻¹ * (v ^ ((k : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * v))))) measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _), integral_const_mul, h,
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have : 0 < v := hv
    positivity
  · intro v hv
    have hv : 0 < v := hv
    simp only [chiSqDens]
    rw [if_pos hv, show -v / 2 = -(1 / 2 * v) by ring, div_eq_inv_mul]

theorem radDens_ofReal (k : ℕ) (v : ℝ) : ENNReal.ofReal (radDens k v) =
    (Set.Ioi √(k : ℝ)).indicator
      (fun v => ENNReal.ofReal (2 * v) * ENNReal.ofReal (chiSqDens k (v ^ 2 - k))) v := by
  by_cases h : √(k : ℝ) < v
  · have := (above_sqrt h).1
    rw [Set.indicator_of_mem (by simpa using h), radDens, if_pos h,
      ENNReal.ofReal_mul (by positivity)]
  · rw [Set.indicator_of_notMem (by simpa using h), radDens, if_neg h, ENNReal.ofReal_zero]

theorem lintegral_radDens {k : ℕ} (hk : 0 < k) : ∫⁻ v, ENNReal.ofReal (radDens k v) = 1 := by
  simp_rw [radDens_ofReal]
  rw [lintegral_indicator measurableSet_Ioi,
    lintegral_sq k fun u => ENNReal.ofReal (chiSqDens k u), lintegral_chiSqDens hk]

/-- `ℓ = ½[h - k log(1 + h/k)]` at `h = k(2u + u²)` is at least `k u² / 2`. -/
theorem dev_ge {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    k * u ^ 2 / 2 ≤ shellDev k (k * (2 * u + u ^ 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)
  rw [shellDev, mul_div_cancel_left₀ _ hk0.ne', show 1 + (2 * u + u ^ 2) = (1 + u) ^ 2 by ring,
    Real.log_pow]
  push_cast
  nlinarith

theorem dev_le {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : 0 ≤ h) : shellDev k h ≤ h ^ 2 / (4 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_left
    (Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ h / k)) hk0.le
  have h2 : h - k * (2 * (h / k) / (h / k + 2)) ≤ h ^ 2 / (2 * k) := by
    rw [show h - k * (2 * (h / k) / (h / k + 2)) = h ^ 2 / (h + 2 * k) by field_simp; ring]
    gcongr
    linarith
  rw [shellDev, show h ^ 2 / (4 * k) = h ^ 2 / (2 * k) / 2 by field_simp; norm_num]
  linarith

/-- A lower bound for the mass of `[r, r + L]`. -/
theorem mass_ge {f : ℝ → ℝ} {r L a : ℝ} (ha : 0 ≤ a) (h : ∀ v ∈ Set.Icc 0 L, a ≤ f (r + v)) :
    ENNReal.ofReal (a * L) ≤ ∫⁻ v in Set.Ici r, ENNReal.ofReal (f v) := by
  calc ENNReal.ofReal (a * L) = ∫⁻ _ in Set.Icc r (r + L), ENNReal.ofReal a := by
        rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_mul ha]
    _ ≤ ∫⁻ v in Set.Icc r (r + L), ENNReal.ofReal (f v) := by
        refine setLIntegral_mono' measurableSet_Icc fun v hv => ENNReal.ofReal_le_ofReal ?_
        simpa using h (v - r) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    _ ≤ _ := lintegral_mono_set Set.Icc_subset_Ici_self

/-- Integration of the tangent exponential. -/
theorem mass_le {f : ℝ → ℝ} {r s : ℝ} (hs : 0 < s) (h0 : 0 ≤ f r)
    (h : ∀ v, f (r + v) ≤ f r * Real.exp (-(s * v + v ^ 2 / 2))) :
    ∫⁻ v in Set.Ici r, ENNReal.ofReal (f v) ≤ ENNReal.ofReal (f r / s) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs) r).const_mul (f r * Real.exp (s * r))
  calc ∫⁻ v in Set.Ici r, ENNReal.ofReal (f v)
      ≤ ∫⁻ v in Set.Ici r, ENNReal.ofReal (f r * Real.exp (s * r) * Real.exp (-s * v)) := by
        refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
        have := h (v - r)
        rw [add_sub_cancel] at this
        refine this.trans ?_
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith [sq_nonneg (v - r)]
    _ = _ := by
        rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal hi
          (.of_forall fun v => by positivity), integral_const_mul,
          integral_exp_mul_Ioi (neg_lt_zero.2 hs), neg_div_neg_eq, mul_div_assoc', mul_assoc,
          ← Real.exp_add]
        simp

/-- The slope of `-log f_r` at `r = √(2k + h)`. -/
theorem slope_eq {k h r : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hr0 : 0 < r) (hr : r ^ 2 = 2 * k + h) :
    slp (√k) ((k - 2) / 2) r = r * ((h + 2) / (k + h) - 1 / (2 * k + h)) := by
  have hs := Real.sq_sqrt hk.le
  have h1 : (r - √k) * (r + √k) = k + h := by linear_combination hr - hs
  have h0 : (r - √k) * (r + √k) ≠ 0 := by rw [h1]; positivity
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 : 1 / (r - √k) + 1 / (r + √k) = 2 * r / (k + h) := by
    rw [← h1]; field_simp; ring
  rw [ShellDensityAux.slope, h4, ← hr]
  field_simp
  ring

end ShellRadialAux

open ShellRadialAux in
/-- The left side of (D.13) is strictly increasing. -/
theorem shellDev_strictMonoOn {k : ℕ} (hk : 0 < k) : StrictMonoOn (shellDev k) (Set.Ici 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  intro a ha b hb hab
  have ha : 0 ≤ a := ha
  have hb : 0 < b := ha.trans_lt hab
  have h1 : 0 < 1 + a / k := by positivity
  have h2 : 0 < 1 + b / k := by positivity
  have h3 : (1 + b / k) / (1 + a / k) - 1 = (b - a) / (k + a) := by field_simp; ring
  have h := Real.log_lt_sub_one_of_pos (div_pos h2 h1) fun h => by
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at h3
    rcases h3 with h3 | h3 <;> linarith
  rw [h3, Real.log_div h2.ne' h1.ne', lt_div_iff₀ (by positivity)] at h
  have h4 : 0 ≤ Real.log (1 + b / k) - Real.log (1 + a / k) :=
    sub_nonneg.2 (Real.log_le_log h1 (by gcongr))
  simp only [shellDev]
  nlinarith

namespace ShellRadialAux

open ShellDensityAux hiding slope

theorem rad_law {k : ℕ} (hk : 2 ≤ k) : (stdG k).map (fun y => √(k + ‖y‖ ^ 2)) =
    volume.withDensity fun v => ENNReal.ofReal (radDens k v) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨a, ha, hlaw⟩ := shell_law n
  have hC := nc_pos (by omega : 0 < n + 2)
  have hf : ∀ v, ENNReal.ofReal (if √((n + 2 : ℕ) : ℝ) < v then
      a * Real.exp (-phi (√((n + 2 : ℕ) : ℝ)) (n / 2) v) else 0) =
      ENNReal.ofReal (a / nc (n + 2)) * ENNReal.ofReal (radDens (n + 2) v) := fun v => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    split_ifs with h
    · rw [radDens_eq h, show (((n + 2 : ℕ) : ℝ) - 2) / 2 = n / 2 by push_cast; ring]
      field_simp
    · rw [radDens, if_neg h, mul_zero]
  simp_rw [hf] at hlaw
  have h1 := congrArg (fun μ : Measure ℝ => μ Set.univ) hlaw
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_radDens (by omega), mul_one] at h1
  simpa only [← h1, one_mul] using hlaw

theorem lt_radius {k : ℕ} {h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    √(k : ℝ) < shellRadius k h ∧ shellRadius k h ^ 2 = 2 * k + h := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨Real.sqrt_lt_sqrt hk0.le (by linarith), Real.sq_sqrt (by positivity)⟩

end ShellRadialAux

/-- `f_k(k + h) = f_k(k) e^{-ℓ} / (1 + h/k)`, where `ℓ` is the left side of (D.13). -/
theorem chiSqDens_shift {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : 0 ≤ h) :
    chiSqDens k (k + h) = chiSqDens k k * Real.exp (-shellDev k h) / (1 + h / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 0 < 1 + h / k := by positivity
  rw [chiSqDens, chiSqDens, if_pos (by positivity), if_pos hk0, shellDev,
    show (k : ℝ) + h = k * (1 + h / k) by field_simp, Real.mul_rpow hk0.le h1.le,
    Real.rpow_sub_one h1.ne', Real.rpow_def_of_pos h1,
    show -(k * (1 + h / k)) / 2 = -(k : ℝ) / 2 + -h / 2 by field_simp; ring,
    show -((h - k * Real.log (1 + h / k)) / 2) = Real.log (1 + h / k) * (k / 2) + -h / 2 by ring,
    Real.exp_add, Real.exp_add]
  ring

open ShellRadialAux in
/-- `f_r(r₀) = 2 r₀ f_k(k + h)`. -/
theorem radDens_shellRadius {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : 0 ≤ h) :
    radDens k (shellRadius k h) = 2 * shellRadius k h * chiSqDens k (k + h) := by
  obtain ⟨h1, h2⟩ := lt_radius hk hh
  rw [radDens, if_pos h1, h2]
  congr 2
  ring

namespace ShellRadialAux

open ShellDensityAux hiding slope

theorem tailProb_eq {k : ℕ} (hk : 2 ≤ k) (h : ℝ) : ENNReal.ofReal (tailProb k h) =
    ∫⁻ v in Set.Ici (shellRadius k h), ENNReal.ofReal (radDens k v) := by
  rw [tailProb, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← withDensity_apply _ measurableSet_Ici, ← rad_law hk,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

/-- `f_r` is at least `e^{-400} f_r(r₀)` within `3 / s` of `r₀`, for the slope `s ≥ 1` at `r₀`. -/
theorem radDens_near {k : ℕ} (hk : (10000 : ℝ) ≤ k) {r s v : ℝ} (hs : 1 ≤ s) (hr0 : 0 < r)
    (hr : 2 * (k : ℝ) - 2 ≤ r ^ 2) (hsl : slp (√k) (((k : ℝ) - 2) / 2) r = s) (hv : |v| ≤ 3 / s) :
    radDens k r / Real.exp 400 ≤ radDens k (r + v) := by
  obtain ⟨h1, h2⟩ := phi_le_const hk hs hr0 hr hsl hv
  have hk0 : 0 < k := by have : (0 : ℝ) < k := by linarith
                         exact_mod_cast this
  have := nc_pos hk0
  rw [radDens_eq h1, radDens_eq (by rw [Real.sqrt_lt' hr0]; linarith), mul_div_assoc,
    ← Real.exp_sub]
  gcongr
  linarith

theorem tail_bounds {k : ℕ} (hk : (10000 : ℝ) ≤ k) {h s : ℝ} (hh : 0 < h) (hs : 1 ≤ s)
    (hsl : slp (√k) (((k : ℝ) - 2) / 2) (shellRadius k h) = s) :
    radDens k (shellRadius k h) / Real.exp 400 / s ≤ tailProb k h ∧
      tailProb k h ≤ radDens k (shellRadius k h) / s := by
  have hk2 : 2 ≤ k := by have : (2 : ℝ) ≤ k := by linarith
                         exact_mod_cast this
  obtain ⟨hr1, hr2⟩ := lt_radius (by omega : 0 < k) hh.le
  have hr0 := (above_sqrt hr1).1
  have hf0 := radDens_nonneg k (shellRadius k h)
  have hp0 : 0 ≤ tailProb k h := measureReal_nonneg
  constructor
  · rw [← ENNReal.ofReal_le_ofReal_iff hp0, tailProb_eq hk2, div_eq_mul_one_div _ s]
    refine mass_ge (by positivity) fun v hv => ?_
    refine radDens_near hk hs hr0 (by linarith) hsl ?_
    rw [abs_of_nonneg hv.1]
    exact hv.2.trans (by gcongr; norm_num)
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), tailProb_eq hk2]
    exact mass_le (by linarith) hf0 fun v => hsl ▸ radDens_tangent hk2 hr1 v

/-- `f_r(√(2k)) ≍ 1`: total mass one and the quadratic bounds on `log f_r`. -/
theorem radDens_center {k : ℕ} (hk : (10000 : ℝ) ≤ k) :
    1 / 6 ≤ radDens k (shellRadius k 0) ∧ radDens k (shellRadius k 0) ≤ Real.exp 40 := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hk2 : 2 ≤ k := by have : (2 : ℝ) ≤ k := by linarith
                         exact_mod_cast this
  obtain ⟨hr1, hr2⟩ := lt_radius (by omega : 0 < k) le_rfl
  have hr0 := (above_sqrt hr1).1
  have hf0 := radDens_nonneg k (shellRadius k 0)
  set r := shellRadius k 0
  have hs2 : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hs100 : 100 ≤ √(k : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  set s := √(k : ℝ)
  have hsl : slp s (((k : ℝ) - 2) / 2) r = 3 * r / (2 * k) := by
    rw [slope_eq hk0 le_rfl hr0 hr2]; field_simp; ring
  have hl0 : 0 ≤ slp s (((k : ℝ) - 2) / 2) r := by rw [hsl]; positivity
  have hl1 : slp s (((k : ℝ) - 2) / 2) r ≤ 1 := by
    rw [hsl, div_le_one (by positivity)]; nlinarith
  have hmass := lintegral_radDens (by omega : 0 < k)
  constructor
  · refine le_trans ?_ (mass_bound hf0 hmass (radDens_tangent hk2 hr1))
    have h1 : √(2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
    have h2 : 1 / 2 ≤ Real.exp (-slp s (((k : ℝ) - 2) / 2) r ^ 2 / 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith
    rw [show (1 : ℝ) / 6 = 1 / 2 / 3 by norm_num]
    gcongr
  · have hsr : s / 4 ≤ r - s := by nlinarith
    have hlow : ∀ v ∈ Set.Icc (0 : ℝ) 1, radDens k r / Real.exp 40 ≤ radDens k (r + v) := by
      rintro v ⟨hv0, hv1⟩
      have h := phi_le (s := s) (m := ((k : ℝ) - 2) / 2) (r := r) (v := v) (by linarith)
        (by linarith) hr1 (by rw [abs_of_nonneg hv0]; linarith)
      have key : ∀ x, s / 4 ≤ x → (v / x) ^ 2 ≤ 16 / k := fun x hx => by
        have hx0 : 0 < x := by linarith
        rw [div_pow, div_le_div_iff₀ (by positivity) hk0]
        have h1 : (k : ℝ) ≤ 16 * x ^ 2 := by rw [← hs2]; nlinarith
        have h2 : v ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h2 hk0.le]
      have h1 := key r (by linarith)
      have h4 : ((k : ℝ) - 2) / 2 * (2 * (v / (r - s)) ^ 2 + 2 * (v / (r + s)) ^ 2) ≤ 32 := by
        calc _ ≤ (k : ℝ) / 2 * (2 * (16 / k) + 2 * (16 / k)) := by
              gcongr
              · linarith
              · exact key _ hsr
              · exact key _ (by linarith)
          _ = 32 := by field_simp; norm_num
      have h5 : 16 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; linarith
      have h6 := mul_le_one₀ hl1 hv0 hv1
      have := nc_pos (by omega : 0 < k)
      rw [radDens_eq hr1, radDens_eq (by linarith : s < r + v), mul_div_assoc, ← Real.exp_sub]
      gcongr
      nlinarith
    have h := (mass_ge (by positivity) hlow).trans
      ((setLIntegral_le_lintegral _ _).trans hmass.le)
    rw [mul_one, ENNReal.ofReal_le_one, div_le_one (Real.exp_pos _)] at h
    exact h

theorem chiSqDens_center {k : ℕ} (hk : (10000 : ℝ) ≤ k) :
    1 / 24 ≤ √(k : ℝ) * chiSqDens k k ∧ √(k : ℝ) * chiSqDens k k ≤ Real.exp 40 := by
  have hk0 : 0 < k := by have : (0 : ℝ) < k := by linarith
                         exact_mod_cast this
  obtain ⟨h1, h2⟩ := radDens_center hk
  obtain ⟨h3, h4⟩ := lt_radius hk0 le_rfl
  have hq := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hq0 := Real.sqrt_nonneg (k : ℝ)
  have hf := chiSqDens_nonneg hk0 k
  have h5 : shellRadius k 0 ≤ 2 * √(k : ℝ) := by nlinarith
  rw [radDens, if_pos h3, show shellRadius k 0 ^ 2 - k = k by rw [h4]; ring] at h1 h2
  constructor <;> linarith [mul_le_mul_of_nonneg_right h5 hf, mul_le_mul_of_nonneg_right h3.le hf]

/-- `h ≍ √(kℓ)`, for any positive solution of (D.13). -/
theorem dev_scale {k : ℕ} {l h : ℝ} (hk : (10000 : ℝ) ≤ k) (hl : 1 ≤ l) (hlk : l ≤ 1 / 50 * k)
    (hh : 0 < h) (hdev : shellDev k h = l) :
    2 * (√(k : ℝ) * √l) ≤ h ∧ h ≤ 4 * (√(k : ℝ) * √l) ∧ h ≤ k ∧ 2 ≤ h := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hw : √l ^ 2 = l := Real.sq_sqrt (by linarith)
  have hq0 : 100 ≤ √(k : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hw0 : 1 ≤ √l := Real.one_le_sqrt.2 hl
  set q := √(k : ℝ)
  set w := √l
  have h1 : 2 * (q * w) ≤ h := by
    have := dev_le hk1 hh.le
    rw [hdev, le_div_iff₀ (by positivity)] at this
    refine abs_le_of_sq_le_sq' ?_ hh.le |>.2
    calc (2 * (q * w)) ^ 2 = l * (4 * k) := by rw [← hq, ← hw]; ring
      _ ≤ h ^ 2 := this
  have hwq : 7 * w ≤ q := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, hw, hq]; linarith
  have h2 : h ≤ k * (2 * (3 / 2 * w / q) + (3 / 2 * w / q) ^ 2) := by
    refine ((shellDev_strictMonoOn hk1).le_iff_le hh.le ?_).1 ?_
    · simp only [Set.mem_Ici]; positivity
    · refine le_trans ?_ (dev_ge hk1 (by positivity))
      rw [hdev, div_pow, hq, mul_pow, hw]
      field_simp
      linarith
  have h3 : k * (2 * (3 / 2 * w / q) + (3 / 2 * w / q) ^ 2) = 3 * (q * w) + 9 / 4 * w ^ 2 := by
    rw [← hq]; field_simp; ring
  have h5 := mul_le_mul_of_nonneg_left hwq (by linarith : 0 ≤ w)
  have h6 := mul_le_mul_of_nonneg_left hwq (by linarith : 0 ≤ q)
  have h7 := mul_le_mul_of_nonneg_left hw0 (by linarith : 0 ≤ q)
  have h4 : h ≤ 4 * (q * w) := by rw [h3] at h2; linarith [sq_nonneg w]
  exact ⟨h1, h4, by linarith, by linarith⟩

/-- `-(log f_r)'(r₀) ≍ h / √k`. -/
theorem slope_scale {k : ℕ} {l h : ℝ} (hk : (10000 : ℝ) ≤ k) (hl : 1 ≤ l) (hlk : l ≤ 1 / 50 * k)
    (hh : 0 < h) (hdev : shellDev k h = l) :
    1 ≤ slp (√k) (((k : ℝ) - 2) / 2) (shellRadius k h) ∧
    1 / 2 * (h / √k) ≤ slp (√k) (((k : ℝ) - 2) / 2) (shellRadius k h) ∧
    slp (√k) (((k : ℝ) - 2) / 2) (shellRadius k h) ≤ 4 * (h / √k) ∧
    √(k : ℝ) ≤ shellRadius k h ∧ shellRadius k h ≤ 2 * √k := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  obtain ⟨h1, h2, h3, h4⟩ := dev_scale hk hl hlk hh hdev
  obtain ⟨hr1, hr2⟩ := lt_radius hk1 hh.le
  have hr0 := (above_sqrt hr1).1
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hq0 : 0 < √(k : ℝ) := by positivity
  have hw0 : 1 ≤ √l := Real.one_le_sqrt.2 hl
  have hr3 : shellRadius k h ≤ 2 * √k := by nlinarith
  rw [slope_eq hk0 hh.le hr0 hr2]
  set r := shellRadius k h
  have h5 : h / (2 * k) ≤ (h + 2) / (k + h) - 1 / (2 * k + h) := by
    have h6 : (h + 2) / (2 * k) ≤ (h + 2) / (k + h) := by gcongr; linarith
    have h7 : 1 / (2 * k + h) ≤ 1 / (2 * k) := by gcongr; linarith
    have h8 : (h + 2) / (2 * k) - 1 / (2 * k) = h / (2 * k) + 1 / (2 * k) := by ring
    have : 0 < 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have h6 : (h + 2) / (k + h) - 1 / (2 * k + h) ≤ 2 * h / k := by
    have h7 : (h + 2) / (k + h) ≤ 2 * h / k := by gcongr <;> linarith
    have : 0 < 1 / (2 * k + h) := by positivity
    linarith
  have h7 : 1 / 2 * (h / √k) ≤ r * ((h + 2) / (k + h) - 1 / (2 * k + h)) := by
    calc 1 / 2 * (h / √k) = √k * (h / (2 * √k ^ 2)) := by field_simp
      _ = √k * (h / (2 * k)) := by rw [hq]
      _ ≤ _ := by gcongr
  refine ⟨le_trans ?_ h7, h7, ?_, hr1.le, hr3⟩
  · rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  · calc r * ((h + 2) / (k + h) - 1 / (2 * k + h)) ≤ 2 * √k * (2 * h / k) := by
          have : 0 ≤ (h + 2) / (k + h) - 1 / (2 * k + h) :=
            (by positivity : 0 ≤ h / (2 * (k : ℝ))).trans h5
          gcongr
      _ = 2 * √k * (2 * h / √k ^ 2) := by rw [hq]
      _ = 4 * (h / √k) := by field_simp; ring

/-- `p_tail ≍ (k/h) f_k(k + h)`. -/
theorem tail_scale {k : ℕ} {l h : ℝ} (hk : (10000 : ℝ) ≤ k) (hl : 1 ≤ l) (hlk : l ≤ 1 / 50 * k)
    (hh : 0 < h) (hdev : shellDev k h = l) :
    1 / (2 * Real.exp 400) * (k / h * chiSqDens k (k + h)) ≤ tailProb k h ∧
      tailProb k h ≤ 8 * (k / h * chiSqDens k (k + h)) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  obtain ⟨h1, h2, h3, h4, h5⟩ := slope_scale hk hl hlk hh hdev
  obtain ⟨h6, h7⟩ := tail_bounds hk hh h1 rfl
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hq0 : 0 < √(k : ℝ) := by positivity
  have hf := chiSqDens_nonneg hk1 (k + h)
  rw [radDens_shellRadius hk1 hh.le] at h6 h7
  constructor
  · refine le_trans ?_ h6
    calc _ = 2 * √k * chiSqDens k (k + h) / Real.exp 400 / (4 * (h / √k)) := by
          nth_rewrite 1 [← hq]; field_simp; ring
      _ ≤ _ := by have := hq0.trans_le h4; gcongr
  · refine h7.trans ?_
    calc _ ≤ 2 * (2 * √k) * chiSqDens k (k + h) / (1 / 2 * (h / √k)) := by gcongr
      _ = _ := by field_simp; linear_combination (8 * chiSqDens k (k + h)) * hq

/-- `p_tail ≍ e^{-ℓ} / √ℓ`. -/
theorem tail_exp {k : ℕ} {l h : ℝ} (hk : (10000 : ℝ) ≤ k) (hl : 1 ≤ l) (hlk : l ≤ 1 / 50 * k)
    (hh : 0 < h) (hdev : shellDev k h = l) :
    1 / (384 * Real.exp 400) * (Real.exp (-l) / √l) ≤ tailProb k h ∧
      tailProb k h ≤ 4 * Real.exp 40 * (Real.exp (-l) / √l) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  obtain ⟨d1, d2, d3, -⟩ := dev_scale hk hl hlk hh hdev
  obtain ⟨u1, u2⟩ := tail_scale hk hl hlk hh hdev
  obtain ⟨v1, v2⟩ := chiSqDens_center hk
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hq0 : 0 < √(k : ℝ) := by positivity
  have hw0 : 0 < √l := Real.sqrt_pos.2 (by linarith)
  have hG := chiSqDens_shift hk1 hh.le
  rw [hdev] at hG
  have hg := chiSqDens_nonneg hk1 k
  have hx1 : 1 ≤ 1 + h / k := by have : 0 < h / k := by positivity
                                 linarith
  have hx2 : 1 + h / k ≤ 2 := by have : h / k ≤ 1 := (div_le_one hk0).2 d3
                                 linarith
  have e1 : k / h * chiSqDens k (k + h) ≤ Real.exp 40 / 2 * (Real.exp (-l) / √l) := by
    calc _ ≤ √k ^ 2 / (2 * (√k * √l)) * (chiSqDens k k * Real.exp (-l) / 1) := by
          rw [hG, hq]; gcongr
      _ = √k * chiSqDens k k * (Real.exp (-l) / √l) / 2 := by field_simp
      _ ≤ Real.exp 40 * (Real.exp (-l) / √l) / 2 := by gcongr
      _ = _ := by ring
  have e2 : 1 / 192 * (Real.exp (-l) / √l) ≤ k / h * chiSqDens k (k + h) := by
    calc _ = 1 / 24 * (Real.exp (-l) / √l) / 8 := by ring
      _ ≤ √k * chiSqDens k k * (Real.exp (-l) / √l) / 8 := by gcongr
      _ = √k ^ 2 / (4 * (√k * √l)) * (chiSqDens k k * Real.exp (-l) / 2) := by
          field_simp; ring
      _ ≤ _ := by rw [hG, hq]; gcongr
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left e2 (by positivity)).trans u1)
    field_simp; norm_num
  · refine (u2.trans (mul_le_mul_of_nonneg_left e1 (by norm_num))).trans (le_of_eq ?_)
    ring

theorem const_bounds : (10000 : ℝ) ≤ Real.exp 500 ∧ 1000 * Real.exp 400 ≤ Real.exp 500 ∧
    4 * Real.exp 40 ≤ Real.exp 500 := by
  have h1 : (1000 : ℝ) ≤ Real.exp 100 := by
    rw [show (100 : ℝ) = 50 + 50 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (50 : ℝ)]
  have h2 : Real.exp 500 = Real.exp 400 * Real.exp 100 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.add_one_le_exp (400 : ℝ)
  have h4 : Real.exp 40 ≤ Real.exp 400 := Real.exp_le_exp.2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem comparable {c x y a b : ℝ} (hy : 0 ≤ y) (h1 : a * y ≤ x) (h2 : x ≤ b * y) (hc : 0 < c)
    (ha : 1 ≤ c * a) (hb : b ≤ c) : Comparable c x y := by
  refine ⟨?_, h2.trans (by gcongr)⟩
  rw [div_le_iff₀ hc]
  nlinarith

/-- The case `k = 1` of the `χ²` density: `Y² ∼ χ²₁` for `Y ∼ N(0, 1)`. -/
theorem chiSq_law_one : (stdG 1).map (fun y => ‖y‖ ^ 2) =
    volume.withDensity fun v => ENNReal.ofReal (chiSqDens 1 v) := by
  have hT : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  have h1 : (stdG 1).map (fun y => ‖y‖ ^ 2) = (gaussianReal 0 1).map fun x => x ^ 2 := by
    have he := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
    have h := Measure.map_map (μ := Measure.pi fun _ : Fin 1 => gaussianReal 0 1) hT
      (measurable_pi_apply 0)
    rw [show stdG 1 = _ from map_pi_eq_stdGaussian.symm,
      Measure.map_map (by fun_prop) (by fun_prop)]
    refine Eq.trans ?_ (h.symm.trans (congrArg (Measure.map _) he))
    congr 1
    ext x
    simp [EuclideanSpace.norm_sq_eq]
  rw [h1, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT hS), ← lintegral_indicator hS]
  set I : ℝ → ENNReal := S.indicator fun _ => 1 with hI
  have h2 := lintegral_sq 0 fun u => I u * ENNReal.ofReal (chiSqDens 1 u)
  have hneg : ∫⁻ x in Set.Iio 0, I (x ^ 2) * gaussianPDF 0 1 x =
      ∫⁻ x in Set.Ioi 0, I (x ^ 2) * gaussianPDF 0 1 x := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_sub_left_eq_self _ (0 : ℝ)]
    refine lintegral_congr fun x => ?_
    simp [Set.indicator, gaussianPDF, gaussianPDFReal]
  have h3 : ∫⁻ u, S.indicator (fun u => ENNReal.ofReal (chiSqDens 1 u)) u =
      ∫⁻ u in Set.Ioi 0, I u * ENNReal.ofReal (chiSqDens 1 u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun v => ?_
    by_cases h : v ∈ S <;> by_cases h' : 0 < v <;> simp [hI, Set.indicator, h, h', chiSqDens]
  have h4 : ∀ x, ((fun x : ℝ => x ^ 2) ⁻¹' S).indicator (gaussianPDF 0 1) x =
      I (x ^ 2) * gaussianPDF 0 1 x := fun x => by
    by_cases h : x ^ 2 ∈ S
    · rw [Set.indicator_of_mem (by exact h), hI, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem (by exact h), hI, Set.indicator_of_notMem h, zero_mul]
  simp_rw [h4]
  rw [h3, ← h2, ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
    setLIntegral_congr Iio_ae_eq_Iic.symm, hneg, ← two_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, Nat.cast_zero, Real.sqrt_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv : 0 < v := hv
  have h5 : (v ^ 2) ^ (((1 : ℕ) : ℝ) / 2 - 1) = v⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_neg_one]
    norm_num
  have h6 : 2 * gaussianPDFReal 0 1 v = 2 * v * chiSqDens 1 (v ^ 2) := by
    rw [gaussianPDFReal, chiSqDens, if_pos (by positivity), h5, Nat.cast_one,
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, NNReal.coe_one, mul_one,
      Real.sqrt_mul zero_le_two, sub_zero, mul_one]
    field_simp
  simp only [sub_zero]
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← h6,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, gaussianPDF]

end ShellRadialAux

open ShellRadialAux

/-- Equation (D.13) has a unique positive solution `h`. -/
theorem shellDev_existsUnique {k : ℕ} (hk : 0 < k) {l : ℝ} (hl : 0 < l) :
    ∃! h, 0 < h ∧ shellDev k h = l := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := dev_ge hk (Real.sqrt_nonneg (2 * l / k))
  rw [Real.sq_sqrt (by positivity), show k * (2 * l / k) / 2 = l by field_simp] at h1
  have h0 : shellDev k 0 = 0 := by simp [shellDev]
  have hc : ContinuousOn (shellDev k) (Set.Icc 0 (k * (2 * √(2 * l / k) + 2 * l / k))) := by
    unfold shellDev
    have : ∀ x ∈ Set.Icc (0 : ℝ) (k * (2 * √(2 * l / k) + 2 * l / k)), 1 + x / k ≠ 0 :=
      fun x hx => by have := hx.1; positivity
    fun_prop (disch := assumption)
  obtain ⟨h, hh, hhl⟩ := intermediate_value_Icc (by positivity) hc ⟨h0.trans_le hl.le, h1⟩
  have hpos : 0 < h := hh.1.lt_of_ne fun h2 => by rw [← h2, h0] at hhl; exact hl.ne hhl
  exact ⟨h, ⟨hpos, hhl⟩, fun g hg =>
    (shellDev_strictMonoOn hk).injOn hg.1.le hpos.le (hg.2.trans hhl.symm)⟩

/-- `‖Y‖²` has density `f_k`. -/
theorem chiSq_law {k : ℕ} (hk : 1 ≤ k) : (stdG k).map (fun y => ‖y‖ ^ 2) =
    volume.withDensity fun v => ENNReal.ofReal (chiSqDens k v) := by
  obtain rfl | hk := hk.eq_or_lt
  · exact chiSq_law_one
  have h1 : (stdG k).map (fun y => ‖y‖ ^ 2) =
      ((stdG k).map (fun y => √(k + ‖y‖ ^ 2))).map fun v => v ^ 2 - (k : ℝ) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext y
    simp only [Function.comp]
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [h1, rad_law hk]
  ext S hS
  have hT : Measurable fun v : ℝ => v ^ 2 - (k : ℝ) := by fun_prop
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT hS), ← lintegral_indicator hS]
  have h2 := lintegral_sq k (S.indicator fun u => ENNReal.ofReal (chiSqDens k u))
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi] at h2
  classical
  refine (lintegral_congr fun v => ?_).trans (h2.trans (lintegral_congr fun v => ?_))
  · rw [show ((fun v : ℝ => v ^ 2 - (k : ℝ)) ⁻¹' S).indicator
      (fun v => ENNReal.ofReal (radDens k v)) v =
      if v ^ 2 - (k : ℝ) ∈ S then ENNReal.ofReal (radDens k v) else 0 from rfl, radDens_ofReal]
    by_cases h : v ^ 2 - (k : ℝ) ∈ S <;> by_cases h' : √(k : ℝ) < v <;>
      simp [Set.indicator, h, h']
  · by_cases h : v ∈ S <;> by_cases h' : 0 < v <;> simp [Set.indicator, h, h', chiSqDens]

/-- `-(log f_k)'(v) = (v - k + 2) / (2v)`. -/
theorem neg_deriv_log_chiSqDens {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : 0 < v) :
    -deriv (fun v => Real.log (chiSqDens k v)) v = (v - k + 2) / (2 * v) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hG := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k / 2)
  have h := (((Real.hasDerivAt_log hv.ne').const_mul ((k : ℝ) / 2 - 1)).add
    ((hasDerivAt_id v).neg.div_const 2)).sub_const
      (Real.log (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2)))
  rw [(h.congr_of_eventuallyEq ?_).deriv]
  · field_simp; ring
  filter_upwards [lt_mem_nhds hv] with x hx
  rw [chiSqDens, if_pos hx, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hx]
  rfl

/-- `(log f_r)''(v) = -v⁻² - (k - 2)(v² + k)/(v² - k)² - 1 < 0` for `v > √k`. -/
theorem deriv2_log_radDens {k : ℕ} (hk : 2 ≤ k) {v : ℝ} (hv : √(k : ℝ) < v) :
    deriv (deriv fun v => Real.log (radDens k v)) v =
      -(v ^ 2)⁻¹ - (k - 2) * (v ^ 2 + k) / (v ^ 2 - k) ^ 2 - 1 ∧
    deriv (deriv fun v => Real.log (radDens k v)) v < 0 := by
  obtain ⟨hv0, hq⟩ := above_sqrt hv
  have hk2 : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hs := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hs0 := Real.sqrt_nonneg (k : ℝ)
  have h : deriv (deriv fun v => Real.log (radDens k v)) v =
      -(v ^ 2)⁻¹ - (k - 2) * (v ^ 2 + k) / (v ^ 2 - k) ^ 2 - 1 := by
    rw [((slope_deriv (m := ((k : ℝ) - 2) / 2) hs0 hv).neg.congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hv] with x hx
          exact deriv_log_radDens (by omega) hx)).deriv]
    have h2 : v - √k ≠ 0 := by linarith
    have h3 : v + √k ≠ 0 := by linarith
    have h4 : 1 / (v - √k) ^ 2 + 1 / (v + √k) ^ 2 = 2 * (v ^ 2 + k) / (v ^ 2 - k) ^ 2 := by
      rw [show v ^ 2 - (k : ℝ) = (v - √k) * (v + √k) by linear_combination hs,
        show v ^ 2 + (k : ℝ) = v ^ 2 + √k ^ 2 by rw [hs]]
      field_simp
      ring
    rw [h4]
    ring
  refine ⟨h, h ▸ ?_⟩
  have : 0 < (v ^ 2)⁻¹ := by positivity
  have : 0 ≤ (k - 2) * (v ^ 2 + k) / (v ^ 2 - k) ^ 2 := by positivity
  linarith

/-- `f_k(k) ≍ k^{-1/2}`. -/
theorem chiSqDens_self : ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, c ≤ k →
    Comparable c (chiSqDens k k) (√(k : ℝ))⁻¹ := by
  refine ⟨Real.exp 500, Real.one_le_exp (by norm_num), fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := const_bounds
  obtain ⟨h4, h5⟩ := chiSqDens_center (h1.trans hk)
  have hq : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine comparable (a := 1 / 24) (b := Real.exp 40) (by positivity) ?_ ?_ (Real.exp_pos _)
    (by linarith) (by linarith [Real.exp_pos 40])
  · rwa [← div_eq_mul_inv, div_le_iff₀' hq]
  · rwa [← div_eq_mul_inv, le_div_iff₀' hq]

/-- The intermediate claims of the proof: `-(log f_k)'(k + h) ≍ h/k` and
`p_tail ≍ (k/h) f_k(k + h)`. -/
theorem shell_tail : ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 1 ≤ c ∧ ∀ (k : ℕ) (l h : ℝ), c ≤ k → 1 ≤ l →
    l ≤ ε₀ * k → 0 < h → shellDev k h = l →
      Comparable c (-deriv (fun v => Real.log (chiSqDens k v)) (k + h)) (h / k) ∧
      Comparable c (tailProb k h) (k / h * chiSqDens k (k + h)) := by
  refine ⟨1 / 50, Real.exp 500, by norm_num, Real.one_le_exp (by norm_num),
    fun k l h hk hl hlk hh hdev => ?_⟩
  obtain ⟨c1, c2, c3⟩ := const_bounds
  have hk := c1.trans hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hE := Real.exp_pos 400
  constructor
  · obtain ⟨-, -, h1, h2⟩ := dev_scale hk hl hlk hh hdev
    rw [neg_deriv_log_chiSqDens hk1 (by positivity)]
    refine comparable (a := 1 / 4) (b := 1) (by positivity) ?_ ?_ (Real.exp_pos _)
      (by linarith) (by linarith)
    · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · obtain ⟨h1, h2⟩ := tail_scale hk hl hlk hh hdev
    refine comparable (mul_nonneg (by positivity) (chiSqDens_nonneg hk1 _)) h1 h2 (Real.exp_pos _)
      ?_ (by linarith)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith

/-- The Gaussian shell estimates of Appendix D.4 with (D.17), for every positive solution of
(D.13). -/
theorem shell_radial_of_dev : ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 1 ≤ c ∧ ∀ (k : ℕ) (l h : ℝ), c ≤ k → 1 ≤ l →
    l ≤ ε₀ * k → 0 < h → shellDev k h = l → RadialBounds c k l h := by
  refine ⟨1 / 50, Real.exp 500, by norm_num, Real.one_le_exp (by norm_num),
    fun k l h hk hl hlk hh hdev => ?_⟩
  obtain ⟨c1, c2, c3⟩ := const_bounds
  have hk := c1.trans hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hk2 : 2 ≤ k := by have : (2 : ℝ) ≤ k := by linarith
                         exact_mod_cast this
  have hE := Real.exp_pos 400
  have hE1 : 1 ≤ Real.exp 400 := Real.one_le_exp (by norm_num)
  have hc := Real.exp_pos 500
  obtain ⟨d1, d2, d3, d4⟩ := dev_scale hk hl hlk hh hdev
  obtain ⟨s1, s2, s3, s4, s5⟩ := slope_scale hk hl hlk hh hdev
  obtain ⟨t1, t2⟩ := tail_bounds hk hh s1 rfl
  obtain ⟨hr1, hr2⟩ := lt_radius hk1 hh.le
  have hr0 := (above_sqrt hr1).1
  have hder := deriv_log_radDens hk1 hr1
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hq0 : 0 < √(k : ℝ) := by positivity
  have hw0 : 0 < √l := Real.sqrt_pos.2 (by linarith)
  have hf : 0 < radDens k (shellRadius k h) := by
    rw [radDens_eq hr1]; exact mul_pos (nc_pos hk1) (Real.exp_pos _)
  set s := slp (√k) (((k : ℝ) - 2) / 2) (shellRadius k h) with hs
  have hs0 : 0 < s := by linarith
  have hp : 0 < tailProb k h := (by positivity : (0 : ℝ) < _).trans_le t1
  have w1 : s ≤ hazard k h := by rw [hazard, le_div_iff₀ hp]; rwa [le_div_iff₀' hs0] at t2
  have w2 : hazard k h ≤ Real.exp 400 * s := by
    rw [hazard, div_le_iff₀ hp]
    rw [div_div, div_le_iff₀ (by positivity)] at t1
    linarith
  have hw : 0 < hazard k h := hs0.trans_le w1
  have hx : 0 < h / √k := by positivity
  have hy : 0 < Real.exp (-l) / √l := by positivity
  refine
    { h_pos := hh
      dev := hdev
      h_scale := ?_
      tail_pos := hp
      tail_scale := ?_
      hazard_scale := comparable (a := 1 / 2) (b := 4 * Real.exp 400) hx.le (s2.trans w1)
        (w2.trans (by nlinarith)) hc (by linarith) (by linarith)
      radius_scale := comparable (a := 1) (b := 2) hq0.le (by linarith) s5 hc (by linarith)
        (by linarith)
      law := rad_law hk2
      slope := ?_
      tangent := fun v => ?_
      near := fun v hv => ?_ }
  · rw [Real.sqrt_mul hk0.le]
    exact comparable (by positivity) d1 d2 hc (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := tail_exp hk hl hlk hh hdev
    refine comparable hy.le h1 h2 hc ?_ (by linarith)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [hder, neg_neg]
    refine comparable (a := 1 / Real.exp 400) (b := 1) hw.le ?_ (by linarith) hc ?_ (by linarith)
    · rw [one_div_mul_eq_div, div_le_iff₀ hE]; linarith
    · rw [mul_one_div, le_div_iff₀ hE]; linarith
  · rw [hder]
    refine (radDens_tangent hk2 hr1 v).trans ?_
    gcongr
    nlinarith [sq_nonneg v]
  · have hv' : |v| ≤ 3 / s := hv.trans (by gcongr)
    refine comparable (a := 1 / Real.exp 400) (b := Real.exp 3) hf.le ?_ ?_ hc ?_ ?_
    · rw [one_div_mul_eq_div]
      exact radDens_near hk s1 hr0 (by linarith) hs.symm hv'
    · refine (radDens_tangent hk2 hr1 v).trans ?_
      rw [mul_comm]
      gcongr
      rw [le_div_iff₀ hs0] at hv'
      nlinarith [neg_abs_le v, sq_nonneg v]
    · rw [mul_one_div, le_div_iff₀ hE]; linarith
    · exact Real.exp_le_exp.2 (by norm_num)

/-- The Gaussian shell estimates of Appendix D.4 with (D.17). -/
theorem shell_radial : ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 1 ≤ c ∧ ∀ (k : ℕ) (l : ℝ), c ≤ k → 1 ≤ l →
    l ≤ ε₀ * k → ∃ h : ℝ, RadialBounds c k l h := by
  obtain ⟨ε₀, c, hε, hc, H⟩ := shell_radial_of_dev
  refine ⟨ε₀, c, hε, hc, fun k l hk hl hlk => ?_⟩
  have hk1 : 0 < k := by have : (0 : ℝ) < k := by linarith
                         exact_mod_cast this
  obtain ⟨h, ⟨hh, hdev⟩, -⟩ := shellDev_existsUnique hk1 (by linarith : 0 < l)
  exact ⟨h, H k l h hk hl hlk hh hdev⟩

/-- On `[k + h, k + h + k/h]`, in particular at `v = k + h`, the negative logarithmic derivative of
`f_k` is of order `h/k`. -/
theorem neg_deriv_log_chiSqDens_scale : ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 1 ≤ c ∧ ∀ (k : ℕ) (l h : ℝ),
    c ≤ k → 1 ≤ l → l ≤ ε₀ * k → 0 < h → shellDev k h = l →
      ∀ v ∈ Set.Icc (k + h) (k + h + k / h),
        Comparable c (-deriv (fun v => Real.log (chiSqDens k v)) v) (h / k) := by
  refine ⟨1 / 50, 10000, by norm_num, by norm_num, fun k l h hk hl hlk hh hdev v hv => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨h1, -, h3, h4⟩ := dev_scale hk hl hlk hh hdev
  obtain ⟨hv1, hv2⟩ := hv
  have hv0 : 0 < v := by linarith
  have h5 : k / h ≤ h := by
    have h6 : √(k : ℝ) ≤ h := by
      nlinarith [Real.one_le_sqrt.2 hl, Real.sqrt_nonneg (k : ℝ)]
    rw [div_le_iff₀ hh, ← Real.sq_sqrt hk0.le]
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  rw [neg_deriv_log_chiSqDens (by exact_mod_cast hk0) hv0]
  refine comparable (a := 1 / 6) (b := 3 / 2) (by positivity) ?_ ?_ (by norm_num)
    (by norm_num) (by norm_num)
  · rw [div_mul_div_comm, one_mul]
    exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  · rw [div_mul_div_comm]
    gcongr <;> linarith

/-- `(log f_r)''` is bounded on `|v - r₀| ≤ 3/ω`, an interval inside `(√k, ∞)`. -/
theorem deriv2_log_radDens_bounded : ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 1 ≤ c ∧ ∀ (k : ℕ) (l h : ℝ),
    c ≤ k → 1 ≤ l → l ≤ ε₀ * k → 0 < h → shellDev k h = l →
      ∀ v, |v - shellRadius k h| ≤ 3 / hazard k h →
        √(k : ℝ) < v ∧ |deriv (deriv fun v => Real.log (radDens k v)) v| ≤ c := by
  refine ⟨1 / 50, 10000, by norm_num, by norm_num, fun k l h hk hl hlk hh hdev v hv => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hk2 : 2 ≤ k := by have : (2 : ℝ) ≤ k := by linarith
                         exact_mod_cast this
  obtain ⟨s1, -, -, -, s5⟩ := slope_scale hk hl hlk hh hdev
  obtain ⟨t1, t2⟩ := tail_bounds hk hh s1 rfl
  obtain ⟨hr1, hr2⟩ := lt_radius hk1 hh.le
  have hr0 := (above_sqrt hr1).1
  have hf : 0 < radDens k (shellRadius k h) := by
    rw [radDens_eq hr1]; exact mul_pos (nc_pos hk1) (Real.exp_pos _)
  have hp : 0 < tailProb k h := (by positivity : (0 : ℝ) < _).trans_le t1
  have hw : 1 ≤ hazard k h := by
    rw [hazard, one_le_div hp]
    exact t2.trans (div_le_self hf.le s1)
  obtain ⟨hv1, hv2⟩ := abs_le.1 (hv.trans (div_le_self (by norm_num) hw))
  have hq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hq0 : 100 ≤ √(k : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hr : 1.4 * √(k : ℝ) ≤ shellRadius k h := by
    refine abs_le_of_sq_le_sq' ?_ hr0.le |>.2
    rw [mul_pow, hq, hr2]; linarith
  have h1 : 1.3 * √(k : ℝ) ≤ v := by linarith
  have h2 : v ≤ 3 * √(k : ℝ) := by linarith
  have h3 : k / 2 ≤ v ^ 2 - k := by nlinarith
  have h4 : v ^ 2 + k ≤ 10 * k := by nlinarith
  have hlt : √(k : ℝ) < v := by linarith
  have h5 : (v ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have h6 : ((k : ℝ) - 2) * (v ^ 2 + k) / (v ^ 2 - k) ^ 2 ≤ 40 := by
    calc _ ≤ (k : ℝ) * (10 * k) / (k / 2) ^ 2 := by gcongr; linarith
      _ = 40 := by field_simp; norm_num
  obtain ⟨h7, h8⟩ := deriv2_log_radDens hk2 hlt
  refine ⟨hlt, ?_⟩
  rw [abs_of_neg h8, h7]
  linarith

end FisherRaoGVI
