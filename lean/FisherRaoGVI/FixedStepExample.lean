module

public import FisherRaoGVI.FixedStepSharp
public import FisherRaoGVI.SharpCorollaries
public import FisherRaoGVI.HessianVariance
public import FisherRaoGVI.LinearizedUpdates
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! # Theorem 4.3 and Appendix B.4: the potential `V_κ` of the fixed-step lower bound -/

@[expose] public section

open MeasureTheory
open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-! ### The construction of Appendix B.4 -/

/-- The profile `φ ∈ C_c^∞(ℝ)` of Appendix B.4: even, `0 ≤ φ ≤ 1`, `φ = 1` on `|u| ≤ 1/2`, `φ = 0` on
`|u| ≥ 1`. -/
structure IsFixedStepBump (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  even : ∀ u, φ (-u) = φ u
  nonneg : ∀ u, 0 ≤ φ u
  le_one : ∀ u, φ u ≤ 1
  one : ∀ u, |u| ≤ 1 / 2 → φ u = 1
  zero : ∀ u, 1 ≤ |u| → φ u = 0

/-- One fixed profile `φ`. -/
noncomputable def fixedStepBump : ℝ → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

section defs

variable (φ : ℝ → ℝ) (η L₀ T Y κ : ℝ)

/-- `w_κ = (κ - 1) ‖φ'‖_∞ / L₀`. -/
noncomputable def fixedStepWidth : ℝ := (κ - 1) * (⨆ u, |deriv φ u|) / L₀

/-- `J_κ = (κ - 1) w_κ ∫ φ`. -/
noncomputable def fixedStepMass : ℝ := (κ - 1) * fixedStepWidth φ L₀ κ * ∫ u, φ u

/-- `N_κ = ⌊T κ² / η⌋`. -/
noncomputable def fixedStepCount : ℕ := ⌊T * κ ^ 2 / η⌋₊

/-- The centers (B.9): `x₀ = Y κ⁴ / η`, `x_{j+1} = x_j - (η / κ²) [x_j + J_κ (N_κ - j + 1/2)]`. -/
noncomputable def fixedStepCenter : ℕ → ℝ
  | 0 => Y * κ ^ 4 / η
  | j + 1 => fixedStepCenter j -
      η / κ ^ 2 * (fixedStepCenter j + fixedStepMass φ L₀ κ * (fixedStepCount η T κ - j + 1 / 2))

/-- (B.10): `V_κ''(x) = 1 + (κ - 1) ∑_{j=0}^{N_κ} [φ((x - x_j) / w_κ) + φ((x + x_j) / w_κ)]`. -/
noncomputable def fixedStepCurv (x : ℝ) : ℝ :=
  1 + (κ - 1) * ∑ j ∈ Finset.range (fixedStepCount η T κ + 1),
    (φ ((x - fixedStepCenter φ η L₀ T Y κ j) / fixedStepWidth φ L₀ κ) +
      φ ((x + fixedStepCenter φ η L₀ T Y κ j) / fixedStepWidth φ L₀ κ))

/-- The potential `V_κ`: the double primitive of `V_κ''` with `V_κ(0) = V_κ'(0) = 0`. -/
noncomputable def fixedStepV (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, ∫ r in (0 : ℝ)..s, fixedStepCurv φ η L₀ T Y κ r

end defs

/-- The conclusions of Theorem 4.3 for the potential `v`, the initial mean `m₀` and the constants
`T`, `q`: `v` is even and smooth, `1 ≤ v'' ≤ κ`, `‖v'''‖_∞ ≤ L₀`, `κ_aff = κ_⋆ = κ`,
`c₀ = v''(m₀)⁻¹ = κ⁻¹`, and `Δ(a_n) ≥ q Δ(a₀)` for `n ≤ ⌊T κ² / η⌋` and both updates with
`Δt = η / κ`. -/
structure FixedStepSharpness (η L₀ T q κ : ℝ) (v : ℝ → ℝ) (m₀ : Vec 1) : Prop where
  smooth : ContDiff ℝ ∞ v
  even : ∀ x, v (-x) = v x
  curv : ∀ x, 1 ≤ iteratedDeriv 2 v x ∧ iteratedDeriv 2 v x ≤ κ
  third : ∀ x, |iteratedDeriv 3 v x| ≤ L₀
  uniform : UniformCurvature (pot1 v)
  kappaAff_eq : kappaAff (pot1 v) = κ
  kappaStar_eq : ∀ opt, IsOptimal (pot1 v) opt → kappaRel (pot1 v) opt.2 = κ
  init : (hess (pot1 v) m₀)⁻¹ = κ⁻¹ • (1 : Mat 1)
  gap_lower : ∀ opt, IsOptimal (pot1 v) opt → ∀ n : ℕ, n ≤ ⌊T * κ ^ 2 / η⌋₊ →
    q * gap (pot1 v) opt (m₀, κ⁻¹ • (1 : Mat 1)) ≤
      gap (pot1 v) opt ((riemUpdate (pot1 v) (η / κ))^[n] (m₀, κ⁻¹ • (1 : Mat 1))) ∧
    q * gap (pot1 v) opt (m₀, κ⁻¹ • (1 : Mat 1)) ≤
      gap (pot1 v) opt ((bregUpdate (pot1 v) (η / κ))^[n] (m₀, κ⁻¹ • (1 : Mat 1)))

namespace FixedStepExampleAux

open FixedStepSharpAux ProbabilityTheory

theorem isBump : IsFixedStepBump fixedStepBump := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  exact ⟨f.contDiff, f.neg, fun u => f.nonneg, fun u => f.le_one,
    fun u hu => f.one_of_mem_closedBall (by simpa [f, Real.dist_eq] using hu),
    fun u hu => f.zero_of_le_dist (by simpa [Real.dist_eq] using hu)⟩

variable {φ : ℝ → ℝ}

/-- A profile as in the paper supplies the data used in `FixedStepSharpAux`, with `A = ‖φ'‖_∞` and
`b = ½ ∫ φ`. -/
theorem bump (hφ : IsFixedStepBump φ) :
    Bump φ (fun y => ∫ s in (0 : ℝ)..y, φ s) (⨆ u, |deriv φ u|) ((∫ u, φ u) / 2) := by
  have hc := hφ.smooth.continuous
  have hsupp : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx => hφ.zero x (by
      by_contra h
      exact hx ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], (abs_lt.1 (not_le.1 h)).2.le⟩)
  have hdc : Continuous (deriv φ) := hφ.smooth.continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := hdc.bounded_above_of_compact_support hsupp.deriv
  have hbdd : BddAbove (Set.range fun u => |deriv φ u|) := ⟨A, by rintro _ ⟨u, rfl⟩; exact hA u⟩
  have hle (u : ℝ) : |deriv φ u| ≤ ⨆ u, |deriv φ u| := le_ciSup hbdd u
  have hP := hasDerivAt_prim hc
  set Φ : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, φ s with hΦ
  have hodd (u : ℝ) : Φ (-u) = -Φ u := by
    simp only [hΦ]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := u) (fun x => φ x)
    simp only [hφ.even, neg_zero] at this
    rw [this, intervalIntegral.integral_symm]
  have hmono : Monotone Φ := monotone_of_hasDerivAt_nonneg hP fun x => hφ.nonneg x
  have h0 : Φ 0 = 0 := by simp [hΦ]
  have h1 : Φ 1 ≤ 1 := by
    have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      (hc.intervalIntegrable _ _) (continuous_const (y := (1 : ℝ)).intervalIntegrable _ _)
      fun x _ => hφ.le_one x
    simpa [hΦ] using this
  have hr (u : ℝ) (hu : 1 ≤ u) : Φ u = Φ 1 := by
    simp only [hΦ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), add_eq_left]
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_).trans (by simp)
    rw [Set.uIcc_of_le hu] at hx
    exact hφ.zero x (hx.1.trans (le_abs_self x))
  have hb : (∫ u, φ u) / 2 = Φ 1 := by
    have h2 : ∫ u, φ u = ∫ u in (-1 : ℝ)..1, φ u := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      refine hφ.zero x ?_
      by_contra h
      exact hx ⟨(abs_lt.1 (not_le.1 h)).1.le, (abs_lt.1 (not_le.1 h)).2.le⟩
    have h3 : ∫ u in (-1 : ℝ)..0, φ u = Φ 1 := by
      rw [intervalIntegral.integral_symm]
      exact neg_eq_iff_eq_neg.2 (hodd 1)
    rw [h2, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h3]
    simp only [hΦ]; ring
  have hle' (u : ℝ) : Φ u ≤ Φ 1 := (le_total u 1).elim (fun h => hmono h) fun h => (hr u h).le
  rw [hb]
  refine ⟨?_, h0 ▸ hmono zero_le_one, h1, hφ.smooth, hφ.even, hφ.nonneg, hφ.le_one, hφ.one, hφ.zero,
    fun u hu => ?_, hle, hP, hodd, hr, fun u => ?_⟩
  · by_contra h
    have hz (u : ℝ) : deriv φ u = 0 := abs_nonpos_iff.1 ((hle u).trans (not_lt.1 h))
    have := is_const_of_deriv_eq_zero (hφ.smooth.differentiable (by simp)) hz 0 1
    rw [hφ.one 0 (by norm_num), hφ.zero 1 (by norm_num)] at this
    exact one_ne_zero this
  · have : IsLocalMin φ u := Filter.Eventually.of_forall fun x => by rw [hφ.zero u hu]; exact hφ.nonneg x
    exact this.deriv_eq_zero
  · rw [abs_le]
    have := hle' (-u)
    rw [hodd] at this
    constructor <;> linarith [hle' u]

/-- `exists_pot` for the double primitive itself. -/
theorem pot {Φ : ℝ → ℝ} {A b : ℝ} (hb : Bump φ Φ A b) {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ}
    (hκ : 1 ≤ κ) (hw : 0 < w) (hxw : ∀ j ≤ N, w ≤ x j)
    (hsep : ∀ i j, i < j → j ≤ N → 2 * w ≤ x i - x j)
    (hL : (κ - 1) * A ≤ L₀ * w) (hB : B = (κ - 1) * w * b) (hx₀ : (κ - 1) * w * (2 * (N + 1)) ≤ x₀) :
    Pot κ L₀ w B x₀ N x (fun y => ∫ s in (0 : ℝ)..y, ∫ r in (0 : ℝ)..s, (1 + (κ - 1) * S w N x φ r))
      (fun y => y + (κ - 1) * w * S w N x Φ y) fun y => 1 + (κ - 1) * S w N x φ y := by
  have hκ' : 0 ≤ κ - 1 := by linarith
  have hφ := S_contDiff (w := w) (N := N) (x := x) hb.smooth
  have hh : ContDiff ℝ ∞ fun y => 1 + (κ - 1) * S w N x φ y := contDiff_const.add (contDiff_const.mul hφ)
  have hd2 (y : ℝ) : HasDerivAt (fun y => y + (κ - 1) * w * S w N x Φ y) (1 + (κ - 1) * S w N x φ y) y := by
    refine ((hasDerivAt_id y).add ((S_hasDerivAt hb.prim y).const_mul ((κ - 1) * w))).congr_deriv ?_
    field_simp
  have hs' := contDiff_prim hh hd2
  have hodd (y : ℝ) : -y + (κ - 1) * w * S w N x Φ (-y) = -(y + (κ - 1) * w * S w N x Φ y) := by
    rw [S_odd hb.odd]; ring
  have h00 : 0 + (κ - 1) * w * S w N x Φ 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have hin (s : ℝ) : ∫ r in (0 : ℝ)..s, (1 + (κ - 1) * S w N x φ r) = s + (κ - 1) * w * S w N x Φ s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd2 y)
      (hh.continuous.intervalIntegrable _ _), h00, sub_zero]
  simp only [hin]
  have hd1 := hasDerivAt_prim hs'.continuous
  have hval (y : ℝ) : 0 ≤ S w N x φ y ∧ S w N x φ y ≤ 1 := by
    obtain ⟨u, hu⟩ := S_val hw hxw hsep y
    rw [hu φ hb.zero]
    exact ⟨hb.nonneg u, hb.le_one u⟩
  refine ⟨contDiff_prim hs' hd1, hh, hd1, hd2, fun y => ?_, by simp, h00, fun y => ?_,
    fun y => ?_, fun y => ?_, ?_, fun j hj y hy => ?_, fun j hj => ?_, fun y => ?_⟩
  · have := intervalIntegral.integral_comp_neg (a := 0) (b := y)
      (fun y => y + (κ - 1) * w * S w N x Φ y)
    rw [neg_zero] at this
    rw [intervalIntegral.integral_symm, ← this, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun z _ => by simp only [hodd, neg_neg]
  · linarith [mul_nonneg hκ' (hval y).1]
  · linarith [mul_le_mul_of_nonneg_left (hval y).2 hκ']
  · have hd := ((S_hasDerivAt (w := w) (N := N) (x := x)
      (fun u => (hb.smooth.differentiable (by simp) u).hasDerivAt) y).const_mul (κ - 1)).const_add 1
    rw [hd.deriv]
    obtain ⟨u, hu⟩ := S_val hw hxw hsep y
    rw [hu _ hb.deriv_zero, abs_mul, abs_of_nonneg hκ', abs_div, abs_of_pos hw, ← mul_div_assoc,
      div_le_iff₀ hw]
    exact (mul_le_mul_of_nonneg_left (hb.deriv_le u) hκ').trans hL
  · have : S w N x φ 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : w ≤ x i := hxw _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      have h1 : 1 ≤ |x i / w| := by
        rw [abs_div, abs_of_pos hw, one_le_div hw]; exact hi'.trans (le_abs_self _)
      rw [zero_sub, zero_add, neg_div, hb.even, hb.zero _ h1, add_zero]
    rw [this]; ring
  · rw [S_near hw hxw hsep hj (by linarith) hb.zero, hb.one]
    · ring
    · rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; linarith
  · rw [S_center hw hxw hsep hb hj, hB]; ring
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (mul_nonneg hκ' hw.le)]
    refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ' hw.le)).trans hx₀
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
    · exact (abs_add_le _ _).trans (by linarith [hb.bound ((y - x i) / w), hb.bound ((y + x i) / w)])
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; linarith

/-- `gap_compare` with the constant `9 / 128` of the paper. -/
theorem gap_compare {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ} {v v' h : ℝ → ℝ}
    (P : Pot κ L₀ w B x₀ N x v v' h) (hκ : 1 ≤ κ) (hx : 28 * κ ≤ x₀ ^ 2) {opt : Param 1}
    (ho : IsOptimal (pot1 v) opt) {m c : ℝ} (hc : 0 < c) (hm : x₀ / 2 ≤ m) (hx₀ : 0 ≤ x₀) :
    9 / 128 * gap (pot1 v) opt (par x₀ κ⁻¹) ≤ gap (pot1 v) opt (par m c) := by
  obtain ⟨C, hC⟩ := objective_eq_energy (P.normalized hκ)
  have hκi : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  have hoe : opt = par (opt.1 0) (opt.2 0 0) := Prod.ext (cst_eq _) (mat_eq _)
  have hq : 0 < opt.2 0 0 := by simpa using ho.posDef.diag_pos (i := (0 : Fin 1))
  have h1 := P.energy_lower hκ (opt.1 0) hq
  rw [← hoe] at h1
  have h2 := ho.le (par 0 κ⁻¹) (posDef_smul_one hκi)
  rw [hC _ ho.posDef, hC _ (posDef_smul_one hκi)] at h2
  rw [gap, gap, hC _ ho.posDef, hC (par m c) (posDef_smul_one hc), hC (par x₀ κ⁻¹) (posDef_smul_one hκi)]
  have h3 : (x₀ / 2) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
  linarith [P.energy_lower hκ m hc, P.energy_start hκ, P.energy_zero hκ, sq_nonneg (opt.1 0)]

/-- The size conditions, for `w = (κ - 1) a` and `x₀ = Y κ⁴ / η`. -/
theorem sizes {a Y η κ w x₀ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (ha : 0 < a) (hY : 4 * a ≤ Y)
    (hκ : 2 ≤ κ) (h1 : 1152 ≤ a ^ 2 * κ) (h2 : 12288 * Y ≤ κ * (η * a ^ 3)) (hw : w = (κ - 1) * a)
    (hx : x₀ = Y * κ ^ 4 / η) {N : ℕ} (hN : N ≤ 1 / 8 * (κ ^ 2 / η)) :
    (κ - 1) * w * (2 * (N + 1)) ≤ x₀ ∧ 2 * w ≤ η / κ ^ 2 * (3 / 4 * x₀) ∧
      36 / (κ * w ^ 2) ≤ 1 / 8 ∧ 36 / (κ * w ^ 2) * (2 * x₀) + 6 / w ≤ 7 / 64 * (κ * w) ∧
      28 * κ ≤ x₀ ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have hY0 : 0 < Y := by linarith
  have hkη := size_big hη hη' hκ
  have hw1 : a * κ / 2 ≤ w := by rw [hw]; nlinarith
  have hw2 : w ≤ a * κ := by rw [hw]; nlinarith
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw1
  have hx' : x₀ = Y * κ ^ 2 * (κ ^ 2 / η) := by rw [hx]; ring
  have hsq : (a * κ / 2) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by positivity) hw1 2
  have hκ2 : 4 ≤ κ ^ 2 := by nlinarith
  have hw3 : 1152 * κ ^ 2 / 4 ≤ κ * w ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hκ0.le
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg κ)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (κ - 1) * w ≤ a * κ ^ 2 := by nlinarith
    have e2 : 2 * ((N : ℝ) + 1) ≤ 4 * (κ ^ 2 / η) := by linarith
    calc _ ≤ a * κ ^ 2 * (4 * (κ ^ 2 / η)) := mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 4 * a * (κ ^ 2 * (κ ^ 2 / η)) := by ring
      _ ≤ Y * (κ ^ 2 * (κ ^ 2 / η)) := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = x₀ := by rw [hx']; ring
  · have e : η / κ ^ 2 * (3 / 4 * x₀) = 3 / 4 * Y * κ ^ 2 := by rw [hx]; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hY (sq_nonneg κ)]
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · have e1 : 36 / (κ * w ^ 2) * (2 * x₀) = 72 * Y * κ ^ 3 / (η * w ^ 2) := by
      rw [hx]; field_simp; ring
    have e2 : 72 * Y * κ ^ 3 / (η * w ^ 2) ≤ 3 / 64 * (κ * w) := by
      rw [div_le_iff₀ (by positivity)]
      have : (a * κ / 2) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by positivity) hw1 3
      have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 / 64 * κ * η)
      have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ κ ^ 3)
      nlinarith
    have e3 : 6 / w ≤ 4 / 64 * (κ * w) := by
      rw [div_le_iff₀ hw0]; nlinarith
    rw [e1]; linarith
  · have e1 : 32 * a * κ ^ 2 ≤ x₀ := by
      rw [hx']
      calc 32 * a * κ ^ 2 = 4 * a * κ ^ 2 * 8 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hY (sq_nonneg κ)) hkη (by norm_num) (by positivity)
    have e2 := pow_le_pow_left₀ (by positivity) e1 2
    have e3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ κ ^ 3)
    nlinarith

variable {η L₀ T Y κ : ℝ}

/-- The centers satisfy (B.11), and `V_κ` has the properties collected in `Pot`. -/
theorem main_aux (hφ : IsFixedStepBump φ) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T)
    (hT' : T ≤ 1 / 8) {a : ℝ} (ha : a = (⨆ u, |deriv φ u|) / L₀) (hY : 4 * a ≤ Y) (hκ : 2 ≤ κ)
    (h1 : 1152 ≤ a ^ 2 * κ) (h2 : 12288 * Y ≤ κ * (η * a ^ 3)) :
    0 < fixedStepWidth φ L₀ κ ∧ (∃ v' h : ℝ → ℝ, Pot κ L₀ (fixedStepWidth φ L₀ κ)
      (fixedStepMass φ L₀ κ / 2) (Y * κ ^ 4 / η) (fixedStepCount η T κ)
      (fixedStepCenter φ η L₀ T Y κ) (fixedStepV φ η L₀ T Y κ) v' h) ∧
      28 * κ ≤ (Y * κ ^ 4 / η) ^ 2 ∧ 0 < Y * κ ^ 4 / η ∧
      (∀ j ≤ fixedStepCount η T κ, 3 / 4 * (Y * κ ^ 4 / η) ≤ fixedStepCenter φ η L₀ T Y κ j) ∧
      (∀ j < fixedStepCount η T κ, 3 * Y / 4 * κ ^ 2 ≤
        fixedStepCenter φ η L₀ T Y κ j - fixedStepCenter φ η L₀ T Y κ (j + 1)) ∧
      ∀ F : Param 1 → Param 1,
        F = riemUpdate (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ) ∨
          F = bregUpdate (pot1 (fixedStepV φ η L₀ T Y κ)) (η / κ) → ∀ n ≤ fixedStepCount η T κ,
          ∃ m c : ℝ, 0 < c ∧ F^[n] (par (Y * κ ^ 4 / η) κ⁻¹) = par m c ∧ Y * κ ^ 4 / η / 2 ≤ m := by
  have hb := bump hφ
  have hκ0 : 0 < κ := by linarith
  have ha0 : 0 < a := by rw [ha]; exact div_pos hb.A_pos hL
  have hwa : fixedStepWidth φ L₀ κ = (κ - 1) * a := by rw [fixedStepWidth, ha, mul_div_assoc]
  have hw0 : 0 < fixedStepWidth φ L₀ κ := by rw [hwa]; exact mul_pos (by linarith) ha0
  have hx0 : 0 < Y * κ ^ 4 / η := by
    have : 0 < Y := by linarith
    positivity
  have hN : (fixedStepCount η T κ : ℝ) ≤ 1 / 8 * (κ ^ 2 / η) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hT' (by positivity)
  obtain ⟨s1, s2, s3, s4, s5⟩ := sizes hη hη' ha0 hY hκ h1 h2 hwa rfl hN
  have hθ : 0 < η / κ ^ 2 := by positivity
  have hB0 : 0 ≤ (κ - 1) * fixedStepWidth φ L₀ κ := mul_nonneg (by linarith) hw0.le
  have hB : fixedStepMass φ L₀ κ / 2 = (κ - 1) * fixedStepWidth φ L₀ κ * ((∫ u, φ u) / 2) := by
    rw [fixedStepMass, mul_div_assoc]
  have hBN : fixedStepMass φ L₀ κ / 2 * (2 * fixedStepCount η T κ + 1) ≤ Y * κ ^ 4 / η := by
    refine le_trans ?_ s1
    rw [hB, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    nlinarith [hb.b_le, hb.b_nonneg, Nat.cast_nonneg (α := ℝ) (fixedStepCount η T κ)]
  obtain ⟨x, hx0', hxr, hxb, hxs⟩ := exists_centers hθ hx0 (hB ▸ mul_nonneg hB0 hb.b_nonneg) hBN (by
    have : 1 / 8 * (κ ^ 2 / η) * (η / κ ^ 2) = 1 / 8 := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right hN hθ.le)
  have hx : fixedStepCenter φ η L₀ T Y κ = x := by
    funext j
    induction j with
    | zero => rw [hx0', fixedStepCenter]
    | succ j ih => rw [hxr, fixedStepCenter, ih]; ring
  rw [← hx] at hx0' hxr hxb hxs
  have hθ1 : η / κ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hwx : 2 * fixedStepWidth φ L₀ κ ≤ 3 / 4 * (Y * κ ^ 4 / η) :=
    s2.trans (mul_le_of_le_one_left (by positivity) hθ1)
  have P := pot hb (κ := κ) (L₀ := L₀) (B := fixedStepMass φ L₀ κ / 2) (x₀ := Y * κ ^ 4 / η)
    (x := fixedStepCenter φ η L₀ T Y κ) (N := fixedStepCount η T κ) (by linarith) hw0
    (fun j hj => by linarith [(hxb j hj).2]) (fun i j hij hj => s2.trans (hxs i j hij hj))
    (by rw [fixedStepWidth, mul_div_cancel₀ _ hL.ne']) hB s1
  refine ⟨hw0, ⟨_, _, P⟩, s5, hx0, fun j hj => (hxb j hj).2,
    fun j hj => le_trans (le_of_eq ?_) (hxs j (j + 1) j.lt_succ_self hj), fun F hF n hn => ?_⟩
  · field_simp
  have h0 : Near κ (fixedStepWidth φ L₀ κ) (36 / (κ * fixedStepWidth φ L₀ κ ^ 2))
      (fixedStepCenter φ η L₀ T Y κ 0) (par (Y * κ ^ 4 / η) κ⁻¹) :=
    ⟨_, κ⁻¹, inv_pos.2 hκ0, rfl, by rw [hx0', sub_self, abs_zero]; positivity, by
      rw [mul_inv_cancel₀ hκ0.ne', sub_self, abs_zero]; positivity⟩
  obtain ⟨m, c, hc, hmc, hm, -⟩ := iterate_near (F := F) (fun j hj q hq => by
    have hj2 := hxb j hj
    have hj1 := abs_le.1 (P.grow (fixedStepCenter φ η L₀ T Y κ j))
    have := P.near_step hη hη' (by linarith) hw0 s3 le_rfl s4 hj
      (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [hxr, P.center j hj]) hq
    rcases hF with rfl | rfl
    exacts [this.1, this.2]) h0 n hn
  exact ⟨m, c, hc, hmc, by linarith [(hxb n hn).2, (abs_le.1 hm).1]⟩

/-- The choice of constants: `Y` large, then `κ` large. -/
theorem exists_large (hφ : IsFixedStepBump φ) (hη : 0 < η) (hL : 0 < L₀) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∃ a, a = (⨆ u, |deriv φ u|) / L₀ ∧ 4 * a ≤ Y ∧ 2 ≤ κ ∧ 1152 ≤ a ^ 2 * κ ∧
        12288 * Y ≤ κ * (η * a ^ 3) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (⨆ u, |deriv φ u|) / L₀ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos (bump hφ).A_pos hL
  refine ⟨4 * a, by positivity, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have k1 : 0 < 1152 / a ^ 2 := by positivity
  have k2 : 0 < 12288 * Y / (η * a ^ 3) := by positivity
  exact ⟨2 + 1152 / a ^ 2 + 12288 * Y / (η * a ^ 3), by linarith, fun κ hκ =>
    ⟨a, ha, hY, by linarith, (div_le_iff₀' (by positivity)).1 (by linarith),
      (div_le_iff₀ (by positivity)).1 (by linarith)⟩⟩

end FixedStepExampleAux

open FixedStepExampleAux FixedStepSharpAux

/-- `V_κ` satisfies (B.10): it is smooth, `V_κ(0) = V_κ'(0) = 0`, and `V_κ''` is the sum of bumps. -/
theorem fixedStepV_spec {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) (η L₀ T Y κ : ℝ) :
    ContDiff ℝ ∞ (fixedStepV φ η L₀ T Y κ) ∧ fixedStepV φ η L₀ T Y κ 0 = 0 ∧
      deriv (fixedStepV φ η L₀ T Y κ) 0 = 0 ∧
      ∀ x, iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ) x =
        1 + (κ - 1) * ∑ j ∈ Finset.range (fixedStepCount η T κ + 1),
          (φ ((x - fixedStepCenter φ η L₀ T Y κ j) / fixedStepWidth φ L₀ κ) +
            φ ((x + fixedStepCenter φ η L₀ T Y κ j) / fixedStepWidth φ L₀ κ)) := by
  have hc : ContDiff ℝ ∞ (fixedStepCurv φ η L₀ T Y κ) :=
    contDiff_const.add (contDiff_const.mul (S_contDiff hφ.smooth))
  have h2 := hasDerivAt_prim hc.continuous
  have hc' := contDiff_prim hc h2
  have h1 := hasDerivAt_prim hc'.continuous
  have hd : deriv (fixedStepV φ η L₀ T Y κ) = _ := funext fun x => (h1 x).deriv
  refine ⟨contDiff_prim hc' h1, by simp [fixedStepV], by simp [hd], fun x => ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (h2 x).deriv, fixedStepCurv]

/-- Theorem 4.3 for the potential (B.10), with every admissible profile `φ` and choice of constants:
`T ≤ 1/8`, then `Y` large, then `κ` large; `m₀ = x₀ = Y κ⁴ / η` and `q = 9/128`. -/
theorem fixedStepV_sharp {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      FixedStepSharpness η L₀ T (9 / 128) κ (fixedStepV φ η L₀ T Y κ)
        (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η) := by
  obtain ⟨Y₀, hY₀, H⟩ := exists_large hφ hη hL
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨a, ha, hY, hκ2, h1, h2⟩ := H κ hκ
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hw, ⟨v', h, P⟩, h7, hx0, -, -, hF⟩ := main_aux hφ hη hη' hL hT hT' ha hY hκ2 h1 h2
  have hd1 : deriv (fixedStepV φ η L₀ T Y κ) = v' := funext fun y => (P.d1 y).deriv
  have hi2 : iteratedDeriv 2 (fixedStepV φ η L₀ T Y κ) = h := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact funext fun y => (P.d2 y).deriv
  have hi3 : iteratedDeriv 3 (fixedStepV φ η L₀ T Y κ) = deriv h := by rw [iteratedDeriv_succ, hi2]
  refine ⟨P.smooth_v, P.even, fun y => by rw [hi2]; exact ⟨P.lo y, P.hi y⟩,
    fun y => by rw [hi3]; exact P.third y, P.uniformCurvature hκ1, P.kappaAff_eq hκ1 hw,
    fun opt ho => P.kappaRel_eq hκ1 hw ho.posDef, ?_, fun opt ho n hn => ?_⟩
  · have : h (Y * κ ^ 4 / η) = κ :=
      P.near 0 (Nat.zero_le _) _ (by rw [fixedStepCenter, sub_self, abs_zero]; positivity)
    rw [P.hess_eq, PiLp.toLp_apply, this]
    exact Matrix.inv_eq_left_inv (by simp [smul_smul, hκ0.ne'])
  · obtain ⟨m, c, hc, he, hm⟩ := hF _ (.inl rfl) n hn
    obtain ⟨m', c', hc', he', hm'⟩ := hF _ (.inr rfl) n hn
    have g1 := gap_compare P hκ1 h7 ho hc hm hx0.le
    have g2 := gap_compare P hκ1 h7 ho hc' hm' hx0.le
    rw [← he] at g1
    rw [← he'] at g2
    exact ⟨g1, g2⟩

/-- (B.11), (B.12), and the remark after Theorem 4.3: the centers stay at scale `x₀` and are separated,
`V_κ'(x_j) = x_j + J_κ (N_κ - j + 1/2)`, `V_κ''(x_j) = κ`, and both updates with pointwise gradients
and Hessians follow the centers exactly, with covariance `κ⁻¹`. -/
theorem fixedStepV_trajectory {φ : ℝ → ℝ} (hφ : IsFixedStepBump φ) {η L₀ T : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (hL : 0 < L₀) (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∃ κ₀ : ℝ, 1 < κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ V, V = fixedStepV φ η L₀ T Y κ → ∀ N, N = fixedStepCount η T κ →
      ∀ x, x = fixedStepCenter φ η L₀ T Y κ → ∀ p : ℕ → Vec 1, (∀ j, p j = WithLp.toLp 2 fun _ => x j) →
        (∀ j ≤ N, 3 / 4 * x 0 ≤ x j ∧ deriv V (x j) = x j + fixedStepMass φ L₀ κ * (N - j + 1 / 2) ∧
          iteratedDeriv 2 V (x j) = κ) ∧
        ∀ j < N, 3 * Y / 4 * κ ^ 2 ≤ x j - x (j + 1) ∧
          riemStep (η / κ) (-gradient (pot1 V) (p j)) (hess (pot1 V) (p j)) (p j, κ⁻¹ • 1) =
            (p (j + 1), κ⁻¹ • 1) ∧
          bregStep (η / κ) (-gradient (pot1 V) (p j)) (hess (pot1 V) (p j)) (p j, κ⁻¹ • 1) =
            (p (j + 1), κ⁻¹ • 1) := by
  obtain ⟨Y₀, hY₀, H⟩ := exists_large hφ hη hL
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  obtain ⟨κ₀, hκ₀, H⟩ := H Y hY
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨a, ha, hY, hκ2, h1, h2⟩ := H κ hκ
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hw, ⟨v', h, P⟩, -, -, hx1, hx2, -⟩ := main_aux hφ hη hη' hL hT hT' ha hY hκ2 h1 h2
  rintro _ rfl _ rfl x hx p hp
  rw [← hx] at P hx1 hx2
  have hx0 : x 0 = Y * κ ^ 4 / η := by rw [hx, fixedStepCenter]
  have hd1 : deriv (fixedStepV φ η L₀ T Y κ) = v' := funext fun y => (P.d1 y).deriv
  have hh (j : ℕ) (hj : j ≤ fixedStepCount η T κ) : h (x j) = κ :=
    P.near j hj _ (by rw [sub_self, abs_zero]; positivity)
  have hc (j : ℕ) (hj : j ≤ fixedStepCount η T κ) :
      v' (x j) = x j + fixedStepMass φ L₀ κ * (fixedStepCount η T κ - j + 1 / 2) := by
    rw [P.center j hj]; ring
  refine ⟨fun j hj => ⟨hx0 ▸ hx1 j hj, by rw [hd1, hc j hj], ?_⟩, fun j hj => ⟨hx2 j hj, ?_⟩⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (P.d2 _).deriv, hh j hj]
  · have hg : -gradient (pot1 (fixedStepV φ η L₀ T Y κ)) (p j) = cst (-v' (x j)) := by
      rw [pot1_gradient P.d1, hp]; rfl
    have hH : hess (pot1 (fixedStepV φ η L₀ T Y κ)) (p j) = κ • 1 := by
      rw [P.hess_eq, hp, PiLp.toLp_apply, hh j hj.le]
    have hm : x j + η / κ * (κ⁻¹ * -v' (x j)) = x (j + 1) := by
      rw [hc j hj.le]
      conv_rhs => rw [hx, fixedStepCenter, ← hx]
      field_simp
      ring
    have hpj (i : ℕ) : (p i, κ⁻¹ • (1 : Mat 1)) = par (x i) κ⁻¹ := by rw [hp]; rfl
    rw [hg, hH, hpj, hpj, riem_par (inv_pos.2 hκ0).le,
      breg_par (inv_pos.2 hκ0) (by positivity) hκ0.le, hm, inv_mul_cancel₀ hκ0.ne']
    constructor
    · simp
    · rw [mul_one, div_self (by positivity), mul_one]

/-- Theorem 4.3 with its quantifiers: `T`, `q` (and `Y`) depend on `η`, `L₀` only, and for all large `κ`
the potential is `V_κ` of (B.10) with the fixed profile `fixedStepBump`. -/
theorem fixed_step_sharp_explicit {η L₀ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀) :
    ∃ T q Y κ₀ : ℝ, 0 < T ∧ 0 < q ∧ q < 1 ∧ 0 < Y ∧ 1 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      FixedStepSharpness η L₀ T q κ (fixedStepV fixedStepBump η L₀ T Y κ)
        (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η) := by
  obtain ⟨Y, hY, H⟩ := fixedStepV_sharp isBump (T := 1 / 8) hη hη' hL (by norm_num) le_rfl
  obtain ⟨κ₀, hκ₀, H⟩ := H Y le_rfl
  exact ⟨1 / 8, 9 / 128, Y, κ₀, by norm_num, by norm_num, by norm_num, hY, hκ₀, H⟩

/-- Theorem 4.3, closing sentence: under its conclusions, reaching a fraction `q' < q` of the initial
gap takes more than `T κ² / η` iterations of either update, that is `Ω(κ² / η)`. -/
theorem FixedStepSharpness.iterations {η L₀ T q κ : ℝ} {v : ℝ → ℝ} {m₀ : Vec 1}
    (h : FixedStepSharpness η L₀ T q κ v m₀) (hκ : 1 < κ) {opt : Param 1}
    (ho : IsOptimal (pot1 v) opt) {q' : ℝ} (hq : q' < q) (u : Update) {n : ℕ}
    (hn : gap (pot1 v) opt ((exactUpdate u (pot1 v) (η / κ))^[n] (m₀, κ⁻¹ • (1 : Mat 1))) ≤
      q' * gap (pot1 v) opt (m₀, κ⁻¹ • (1 : Mat 1))) : T * κ ^ 2 / η < n := by
  have hpos := SharpCorollariesAux.gap_pos h.smooth (fun x => (h.curv x).2) hκ h.uniform
    h.kappaAff_eq ho m₀
  by_contra hlt
  obtain ⟨hr, hB⟩ := h.gap_lower opt ho n (Nat.le_floor (not_lt.1 hlt))
  have hlow : q * gap (pot1 v) opt (m₀, κ⁻¹ • (1 : Mat 1)) ≤
      gap (pot1 v) opt ((exactUpdate u (pot1 v) (η / κ))^[n] (m₀, κ⁻¹ • (1 : Mat 1))) := by
    cases u
    · exact hr
    · exact hB
  linarith [mul_lt_mul_of_pos_right hq hpos]

/-- Theorem 4.3, closing sentence, for the potential (B.10). -/
theorem fixed_step_iterations {η L₀ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀) :
    ∃ T q Y κ₀ : ℝ, 0 < T ∧ 0 < q ∧ q < 1 ∧ 0 < Y ∧ 1 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∀ v, v = pot1 (fixedStepV fixedStepBump η L₀ T Y κ) →
      ∀ a₀ : Param 1, a₀ = (WithLp.toLp 2 fun _ => Y * κ ^ 4 / η, κ⁻¹ • 1) →
      ∀ opt, IsOptimal v opt → ∀ q' < q, ∀ (u : Update) (n : ℕ),
        gap v opt ((exactUpdate u v (η / κ))^[n] a₀) ≤ q' * gap v opt a₀ → T * κ ^ 2 / η < n := by
  obtain ⟨T, q, Y, κ₀, hT, hq, hq1, hY, hκ₀, H⟩ := fixed_step_sharp_explicit hη hη' hL
  refine ⟨T, q, Y, κ₀, hT, hq, hq1, hY, hκ₀, ?_⟩
  rintro κ hκ _ rfl _ rfl opt ho q' hq' u n hn
  exact (H κ hκ).iterations (hκ₀.trans_le hκ) ho hq' u hn

/-- Theorem 4.3, for the potential (B.10). -/
theorem fixed_step_sharp {η L₀ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hL : 0 < L₀) :
    ∃ T q κ₀ : ℝ, 0 < T ∧ 0 < q ∧ q < 1 ∧ 1 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, v (-x) = v x) ∧
        (∀ x, 1 ≤ iteratedDeriv 2 v x ∧ iteratedDeriv 2 v x ≤ κ) ∧
        (∀ x, |iteratedDeriv 3 v x| ≤ L₀) ∧
        UniformCurvature (pot1 v) ∧ kappaAff (pot1 v) = κ ∧
        ∃ opt : Param 1, IsOptimal (pot1 v) opt ∧ kappaRel (pot1 v) opt.2 = κ ∧
          ∃ m₀ : Vec 1, (hess (pot1 v) m₀)⁻¹ = κ⁻¹ • (1 : Mat 1) ∧
            ∀ n : ℕ, n ≤ ⌊T * κ ^ 2 / η⌋₊ →
              q * gap (pot1 v) opt (m₀, κ⁻¹ • (1 : Mat 1)) ≤
                gap (pot1 v) opt ((riemUpdate (pot1 v) (η / κ))^[n] (m₀, κ⁻¹ • (1 : Mat 1))) ∧
              q * gap (pot1 v) opt (m₀, κ⁻¹ • (1 : Mat 1)) ≤
                gap (pot1 v) opt ((bregUpdate (pot1 v) (η / κ))^[n] (m₀, κ⁻¹ • (1 : Mat 1))) := by
  obtain ⟨T, q, Y, κ₀, hT, hq, hq1, -, hκ₀, H⟩ := fixed_step_sharp_explicit hη hη' hL
  refine ⟨T, q, κ₀, hT, hq, hq1, hκ₀, fun κ hκ => ?_⟩
  have h := H κ hκ
  obtain ⟨α, β, hN⟩ := HessianVarianceAux.normalized h.uniform
  obtain ⟨opt, ho⟩ := exists_optimal hN
  exact ⟨_, h.smooth, h.even, h.curv, h.third, h.uniform, h.kappaAff_eq, opt, ho,
    h.kappaStar_eq opt ho, _, h.init, h.gap_lower opt ho⟩

end FisherRaoGVI
