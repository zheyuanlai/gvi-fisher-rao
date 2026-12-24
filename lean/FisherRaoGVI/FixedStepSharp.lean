module

public import FisherRaoGVI.Main
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-! # Theorem 4.3: one-dimensional potentials and the comparison of the gaps, used in `FixedStepExample` -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-- A one-dimensional potential as a function on `ℝ¹`. -/
def pot1 (v : ℝ → ℝ) : Vec 1 → ℝ := fun θ => v (θ 0)

namespace FixedStepSharpAux

open MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### The bump function and its primitive -/

theorem hasDerivAt_prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, f s) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_prim {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ x, HasDerivAt F (f x) x) :
    ContDiff ℝ ∞ F :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt,
    by rwa [show deriv F = f from funext fun x => (hF x).deriv]⟩

/-- An even smooth bump `φ` with an odd primitive `Φ`, constant outside `[-1, 1]`. -/
structure Bump (φ Φ : ℝ → ℝ) (A b : ℝ) : Prop where
  A_pos : 0 < A
  b_nonneg : 0 ≤ b
  b_le : b ≤ 1
  smooth : ContDiff ℝ ∞ φ
  even : ∀ u, φ (-u) = φ u
  nonneg : ∀ u, 0 ≤ φ u
  le_one : ∀ u, φ u ≤ 1
  one : ∀ u, |u| ≤ 1 / 2 → φ u = 1
  zero : ∀ u, 1 ≤ |u| → φ u = 0
  deriv_zero : ∀ u, 1 ≤ |u| → deriv φ u = 0
  deriv_le : ∀ u, |deriv φ u| ≤ A
  prim : ∀ u, HasDerivAt Φ (φ u) u
  odd : ∀ u, Φ (-u) = -Φ u
  right : ∀ u, 1 ≤ u → Φ u = b
  bound : ∀ u, |Φ u| ≤ 1

/-- With `2w`-separated centers, a sum of bumps takes at each point the value of a single bump. -/
theorem sum_sep {ι : Type*} [Fintype ι] {p : ι → ℝ} {w : ℝ} (hw : 0 < w)
    (hp : ∀ i k, i ≠ k → 2 * w ≤ |p i - p k|) (x : ℝ) :
    ∃ u : ℝ, ∀ f : ℝ → ℝ, (∀ u, 1 ≤ |u| → f u = 0) → ∑ i, f ((x - p i) / w) = f u := by
  classical
  by_cases h : ∃ i, |x - p i| < w
  · obtain ⟨i, hi⟩ := h
    refine ⟨(x - p i) / w, fun f hf => Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun k _ hk => hf _ ?_⟩
    rw [abs_div, abs_of_pos hw, one_le_div hw]
    have h1 := hp k i hk
    have h2 := abs_sub_abs_le_abs_sub (p k - p i) (x - p i)
    have h3 : |p k - p i - (x - p i)| = |x - p k| := by rw [← abs_neg]; congr 1; ring
    linarith
  · push Not at h
    refine ⟨1, fun f hf => ?_⟩
    rw [hf 1 (by simp)]
    refine Finset.sum_eq_zero fun i _ => hf _ ?_
    rw [abs_div, abs_of_pos hw, one_le_div hw]
    exact h i

/-- The value of the sum in `sum_sep` near one of the centers. -/
theorem sum_sep_near {ι : Type*} [Fintype ι] {p : ι → ℝ} {w : ℝ} (hw : 0 < w)
    (hp : ∀ i k, i ≠ k → 2 * w ≤ |p i - p k|) {x : ℝ} {i : ι} (hi : |x - p i| < w) {f : ℝ → ℝ}
    (hf : ∀ u, 1 ≤ |u| → f u = 0) : ∑ i, f ((x - p i) / w) = f ((x - p i) / w) := by
  classical
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => hf _ ?_
  rw [abs_div, abs_of_pos hw, one_le_div hw]
  have h1 := hp k i hk
  have h2 := abs_sub_abs_le_abs_sub (p k - p i) (x - p i)
  have h3 : |p k - p i - (x - p i)| = |x - p k| := by rw [← abs_neg]; congr 1; ring
  linarith

/-! ### The centers -/

theorem exists_centers {θ x₀ B : ℝ} {N : ℕ} (hθ : 0 < θ) (hx₀ : 0 < x₀) (hB : 0 ≤ B)
    (hBN : B * (2 * N + 1) ≤ x₀) (hN : N * θ ≤ 1 / 8) :
    ∃ x : ℕ → ℝ, x 0 = x₀ ∧ (∀ j, x (j + 1) = x j - θ * (x j + B * (2 * N + 1 - 2 * j))) ∧
      (∀ j ≤ N, x j ≤ x₀ ∧ 3 / 4 * x₀ ≤ x j) ∧
      ∀ i j, i < j → j ≤ N → θ * (3 / 4 * x₀) ≤ x i - x j := by
  let x : ℕ → ℝ := fun n => Nat.rec x₀ (fun j y => y - θ * (y + B * (2 * N + 1 - 2 * j))) n
  have hx (j : ℕ) : x (j + 1) = x j - θ * (x j + B * (2 * N + 1 - 2 * j)) := rfl
  have hinc (j : ℕ) (hj : j ≤ N) :
      0 ≤ B * (2 * N + 1 - 2 * j) ∧ B * (2 * N + 1 - 2 * j) ≤ x₀ := by
    have h1 : (j : ℝ) ≤ N := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨mul_nonneg hB (by linarith), le_trans (mul_le_mul_of_nonneg_left (by linarith) hB) hBN⟩
  have hj8 (j : ℕ) (hj : j ≤ N) : (j : ℝ) * θ ≤ 1 / 8 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hθ.le) hN
  have key (j : ℕ) (hj : j ≤ N) : x j ≤ x₀ ∧ x₀ * (1 - 2 * (j * θ)) ≤ x j := by
    induction j with
    | zero => simp [x]
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hinc j (by omega)
      have h5 := hj8 j (by omega)
      have h6 : 0 ≤ x j := le_trans (mul_nonneg hx₀.le (by linarith)) h2
      rw [hx]
      constructor
      · linarith [mul_nonneg hθ.le (add_nonneg h6 h3)]
      · have := mul_le_mul_of_nonneg_left (add_le_add h1 h4) hθ.le
        push_cast
        nlinarith
  have key' (j : ℕ) (hj : j ≤ N) : 3 / 4 * x₀ ≤ x j := by
    have := (key j hj).2
    nlinarith [hj8 j hj]
  refine ⟨x, rfl, hx, fun j hj => ⟨(key j hj).1, key' j hj⟩, fun i j hij hj => ?_⟩
  have step (j : ℕ) (hj : j + 1 ≤ N) : θ * (3 / 4 * x₀) ≤ x j - x (j + 1) := by
    rw [hx]
    have := mul_le_mul_of_nonneg_left (add_le_add (key' j (by omega)) (hinc j (by omega)).1) hθ.le
    linarith
  have hpos : 0 ≤ θ * (3 / 4 * x₀) := by positivity
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · linarith [ih h (by omega), step j hj]
    · exact step i hj

/-! ### The bump potential -/

/-- Everything the argument uses about the bump potential `v`, with `v'` and `h = v''`. -/
structure Pot (κ L₀ w B x₀ : ℝ) (N : ℕ) (x : ℕ → ℝ) (v v' h : ℝ → ℝ) : Prop where
  smooth_v : ContDiff ℝ ∞ v
  smooth_h : ContDiff ℝ ∞ h
  d1 : ∀ y, HasDerivAt v (v' y) y
  d2 : ∀ y, HasDerivAt v' (h y) y
  even : ∀ y, v (-y) = v y
  v0 : v 0 = 0
  v'0 : v' 0 = 0
  lo : ∀ y, 1 ≤ h y
  hi : ∀ y, h y ≤ κ
  third : ∀ y, |deriv h y| ≤ L₀
  h0 : h 0 = 1
  near : ∀ j ≤ N, ∀ y, |y - x j| ≤ w / 2 → h y = κ
  center : ∀ j ≤ N, v' (x j) = x j + B * (2 * N + 1 - 2 * j)
  grow : ∀ y, |v' y - y| ≤ x₀

/-- The sum of `f` over the bumps centered at `± x j`, `j ≤ N`. -/
noncomputable def S (w : ℝ) (N : ℕ) (x : ℕ → ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (f ((y - x i) / w) + f ((y + x i) / w))

/-- The centers `± x j`. -/
def ctr (N : ℕ) (x : ℕ → ℝ) : Fin (N + 1) ⊕ Fin (N + 1) → ℝ
  | .inl i => x i
  | .inr i => -x i

section S

variable {w : ℝ} {N : ℕ} {x : ℕ → ℝ}

theorem S_eq (f : ℝ → ℝ) (y : ℝ) : S w N x f y = ∑ i, f ((y - ctr N x i) / w) := by
  rw [Fintype.sum_sum_type, S, Finset.sum_add_distrib, Finset.sum_range, Finset.sum_range]
  simp [ctr]

theorem S_even {f : ℝ → ℝ} (hf : ∀ u, f (-u) = f u) (y : ℝ) : S w N x f (-y) = S w N x f y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm, ← hf ((y - x i) / w), ← hf ((y + x i) / w)]
  congr 2 <;> ring

theorem S_odd {f : ℝ → ℝ} (hf : ∀ u, f (-u) = -f u) (y : ℝ) : S w N x f (-y) = -S w N x f y := by
  rw [S, S, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm, neg_add, ← hf ((y - x i) / w), ← hf ((y + x i) / w)]
  congr 2 <;> ring

theorem S_hasDerivAt {F f : ℝ → ℝ} (hF : ∀ u, HasDerivAt F (f u) u) (y : ℝ) :
    HasDerivAt (S w N x F) (S w N x f y / w) y := by
  have h (c : ℝ) : HasDerivAt (fun y => F ((y + c) / w)) (f ((y + c) / w) / w) y := by
    exact ((hF ((y + c) / w)).comp y (((hasDerivAt_id y).add_const c).div_const w)).congr_deriv
      (by ring)
  have := HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun i _ => (h (-x i)).fun_add (h (x i))
  rw [S, Finset.sum_div]
  simp only [← sub_eq_add_neg, ← add_div] at this
  exact this

theorem S_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (S w N x f) := by
  unfold S
  fun_prop

variable (hw : 0 < w) (hxw : ∀ j ≤ N, w ≤ x j) (hsep : ∀ i j, i < j → j ≤ N → 2 * w ≤ x i - x j)
include hw hxw hsep

omit hw in
theorem S_sep (i k : Fin (N + 1) ⊕ Fin (N + 1)) (hik : i ≠ k) :
    2 * w ≤ |ctr N x i - ctr N x k| := by
  have hle (i : Fin (N + 1)) : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  have h1 (i k : Fin (N + 1)) (h : i ≠ k) : 2 * w ≤ |x i - x k| := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (hsep _ _ h (hle k)).trans (le_abs_self _)
    · rw [abs_sub_comm]; exact (hsep _ _ h (hle i)).trans (le_abs_self _)
  have h2 (i k : Fin (N + 1)) : 2 * w ≤ x i + x k := by linarith [hxw _ (hle i), hxw _ (hle k)]
  rcases i with i | i <;> rcases k with k | k <;> simp only [ctr]
  · exact h1 i k fun h => hik (by rw [h])
  · rw [sub_neg_eq_add]; exact (h2 i k).trans (le_abs_self _)
  · rw [← abs_neg, neg_sub, sub_neg_eq_add]; exact (h2 k i).trans (le_abs_self _)
  · rw [neg_sub_neg]; exact h1 k i fun h => hik (by rw [h])

theorem S_val (y : ℝ) : ∃ u, ∀ f : ℝ → ℝ, (∀ u, 1 ≤ |u| → f u = 0) → S w N x f y = f u := by
  obtain ⟨u, hu⟩ := sum_sep hw (S_sep hxw hsep) y
  exact ⟨u, fun f hf => (S_eq f y).trans (hu f hf)⟩

theorem S_near {j : ℕ} (hj : j ≤ N) {y : ℝ} (hy : |y - x j| < w) {f : ℝ → ℝ}
    (hf : ∀ u, 1 ≤ |u| → f u = 0) : S w N x f y = f ((y - x j) / w) := by
  rw [S_eq]
  exact sum_sep_near hw (S_sep hxw hsep) (i := .inl ⟨j, Nat.lt_succ_iff.2 hj⟩) hy hf

theorem S_center {φ Φ : ℝ → ℝ} {A b : ℝ} (hb : Bump φ Φ A b) {j : ℕ} (hj : j ≤ N) :
    S w N x Φ (x j) = b * (2 * N + 1 - 2 * j) := by
  have h0 : Φ 0 = 0 := by have := hb.odd 0; rw [neg_zero] at this; linarith
  have h (i : ℕ) (hi : i ∈ Finset.range (N + 1)) : Φ ((x j - x i) / w) + Φ ((x j + x i) / w) =
      2 * b - (if i < j then 2 * b else 0) - (if i = j then b else 0) := by
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hb.right ((x j + x i) / w) (by rw [one_le_div hw]; linarith [hxw _ hi', hxw _ hj])]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg h.ne, ← neg_sub (x i), neg_div, hb.odd,
        hb.right _ (by rw [one_le_div hw]; linarith [hsep _ _ h hj])]
      ring
    · simp [h0]; ring
    · rw [if_neg h.not_gt, if_neg h.ne', hb.right _ (by rw [one_le_div hw]; linarith [hsep _ _ h hi'])]
      ring
  have hc : (Finset.range (N + 1)).filter (· < j) = Finset.range j := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [S, Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
    hc, Finset.sum_ite_eq' _ _ _, if_pos (Finset.mem_range.2 (by omega))]
  simp
  ring

end S

theorem exists_pot {φ Φ : ℝ → ℝ} {A b : ℝ} (hb : Bump φ Φ A b) {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ}
    (hκ : 1 ≤ κ) (hw : 0 < w) (hxw : ∀ j ≤ N, w ≤ x j)
    (hsep : ∀ i j, i < j → j ≤ N → 2 * w ≤ x i - x j)
    (hL : (κ - 1) * A ≤ L₀ * w) (hB : B = (κ - 1) * w * b) (hx₀ : (κ - 1) * w * (2 * (N + 1)) ≤ x₀) :
    ∃ v v' h : ℝ → ℝ, Pot κ L₀ w B x₀ N x v v' h := by
  have hκ' : 0 ≤ κ - 1 := by linarith
  have hφ := S_contDiff (w := w) (N := N) (x := x) hb.smooth
  have hh : ContDiff ℝ ∞ fun y => 1 + (κ - 1) * S w N x φ y := contDiff_const.add (contDiff_const.mul hφ)
  have hd2 (y : ℝ) : HasDerivAt (fun y => y + (κ - 1) * w * S w N x Φ y) (1 + (κ - 1) * S w N x φ y) y := by
    refine ((hasDerivAt_id y).add ((S_hasDerivAt hb.prim y).const_mul ((κ - 1) * w))).congr_deriv ?_
    field_simp
  have hs' := contDiff_prim hh hd2
  have hd1 := hasDerivAt_prim hs'.continuous
  have hodd (y : ℝ) : -y + (κ - 1) * w * S w N x Φ (-y) = -(y + (κ - 1) * w * S w N x Φ y) := by
    rw [S_odd hb.odd]; ring
  have hval (y : ℝ) : 0 ≤ S w N x φ y ∧ S w N x φ y ≤ 1 := by
    obtain ⟨u, hu⟩ := S_val hw hxw hsep y
    rw [hu φ hb.zero]
    exact ⟨hb.nonneg u, hb.le_one u⟩
  refine ⟨_, _, _, ⟨contDiff_prim hs' hd1, hh, hd1, hd2, fun y => ?_, by simp, ?_, fun y => ?_,
    fun y => ?_, fun y => ?_, ?_, fun j hj y hy => ?_, fun j hj => ?_, fun y => ?_⟩⟩
  · have := intervalIntegral.integral_comp_neg (a := 0) (b := y)
      (fun y => y + (κ - 1) * w * S w N x Φ y)
    rw [neg_zero] at this
    rw [intervalIntegral.integral_symm, ← this, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun z _ => by simp only [hodd, neg_neg]
  · have := hodd 0
    rw [neg_zero] at this
    linarith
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

/-! ### Reduction to one dimension -/

/-- The point of `ℝ¹` with coordinate `m`. -/
def cst (m : ℝ) : Vec 1 := WithLp.toLp 2 fun _ => m

/-- The parameter `(m, c)` with scalar mean and variance. -/
noncomputable def par (m c : ℝ) : Param 1 := (cst m, c • 1)

theorem cst_eq (θ : Vec 1) : θ = cst (θ 0) := by
  ext i; rw [Subsingleton.elim i 0]; rfl

theorem mat_eq (M : Mat 1) : M = M 0 0 • 1 := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

theorem act_smul_one (c : ℝ) (v : Vec 1) : act (c • 1) v = c • v := by
  ext i; simp [act]

theorem smul_one_le {s t : ℝ} : s • (1 : Mat 1) ≤ t • (1 : Mat 1) ↔ s ≤ t := by
  rw [Matrix.le_iff, ← sub_smul]
  constructor
  · intro h
    simpa using h.diag_nonneg (i := (0 : Fin 1))
  · exact fun h => Matrix.PosSemidef.one.smul (sub_nonneg.2 h)

theorem posDef_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Mat 1)).PosDef := Matrix.PosDef.one.smul hc

section pot1

variable {v v' h : ℝ → ℝ}

theorem pot1_hasFDerivAt (hv : ∀ x, HasDerivAt v (v' x) x) (θ : Vec 1) :
    HasFDerivAt (pot1 v) (v' (θ 0) • (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ)) θ :=
  (hv (θ 0)).comp_hasFDerivAt θ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

theorem pot1_gradient (hv : ∀ x, HasDerivAt v (v' x) x) (θ : Vec 1) :
    gradient (pot1 v) θ = cst (v' (θ 0)) := by
  rw [cst_eq (gradient (pot1 v) θ)]
  congr 1
  have h : gradient (pot1 v) θ 0 = fderiv ℝ (pot1 v) θ (EuclideanSpace.single 0 1) := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), EuclideanSpace.inner_single_right]
    simp [gradient]
  rw [h, (pot1_hasFDerivAt hv θ).fderiv]
  simp

theorem pot1_hess (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (h x) x) (θ : Vec 1) :
    hess (pot1 v) θ = h (θ 0) • 1 := by
  have h1 : fderiv ℝ (pot1 v) = fun θ => v' (θ 0) • (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ) :=
    funext fun θ => (pot1_hasFDerivAt hv θ).fderiv
  have h2 := ((hv' (θ 0)).comp_hasFDerivAt θ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).smul_const
      (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ)
  rw [mat_eq (hess (pot1 v) θ)]
  congr 1
  rw [hess, Matrix.of_apply, h1]
  erw [h2.fderiv]
  simp

theorem integral_law {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ θ, f (θ 0) ∂law (par m c) = ∫ z, f (m + √c * z) ∂gaussianReal 0 1 := by
  have h1 : par m c = (cst m, (√c • 1 : Mat 1) * (√c • 1 : Mat 1)ᵀ) := by
    simp [par, smul_smul, Real.mul_self_sqrt hc]
  have hm : Measurable fun z : Vec 1 => cst m + act (√c • 1) z := by unfold act; fun_prop
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG 1) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  have he := measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hf' : Continuous fun z => f (m + √c * z) := by fun_prop
  rw [h1, law_factor, integral_map hm.aemeasurable (by fun_prop)]
  simp only [act_smul_one]
  have h2 := integral_map (μ := Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
    he.measurable.aemeasurable (f := fun z => f (m + √c * z)) hf'.aestronglyMeasurable
  rw [he.map_eq] at h2
  rw [h2, ← hlp.integral_comp' fun z : Vec 1 => f ((cst m + √c • z) 0)]
  rfl

theorem energy_par (hv : Continuous v) (m : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    energy (pot1 v) (par m c) = ∫ z, v (m + √c * z) ∂gaussianReal 0 1 - Real.log c / 2 := by
  rw [energy, ← integral_law hv m hc]
  simp [par, pot1]

theorem meanHess_par (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (h x) x)
    (hh : Continuous h) (m : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    meanHess (pot1 v) (par m c) = (∫ z, h (m + √c * z) ∂gaussianReal 0 1) • 1 := by
  rw [mat_eq (meanHess (pot1 v) (par m c)), ← integral_law hh m hc]
  simp [meanHess, pot1_hess hv hv']

theorem score_par (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : Continuous v') (m : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    score (pot1 v) (par m c) = cst (-∫ z, v' (m + √c * z) ∂gaussianReal 0 1) := by
  have hs (r : ℝ) : cst r = r • cst 1 := by ext i; simp [cst]
  rw [← integral_law hv' m hc, score, hs, neg_smul]
  simp only [pot1_gradient hv]
  rw [← integral_smul_const]
  simp only [← hs]

/-- The Riemannian step in the scalar variables. -/
theorem riem_par {τ m c g H : ℝ} (hc : 0 ≤ c) : riemStep τ (cst g) (H • 1) (par m c) =
    par (m + τ * (c * g)) (c * Real.exp (τ * (1 - c * H))) := by
  have hs : CFC.sqrt (c • 1 : Mat 1) = √c • 1 := by
    have := sqrt_diag (U := (1 : Mat 1)) (w := fun _ => c) (by simp) fun _ => hc
    simpa [← Matrix.smul_one_eq_diagonal] using this
  have he (r : ℝ) : NormedSpace.exp (r • 1 : Mat 1) = Real.exp r • 1 := by
    have := exp_diag (U := (1 : Mat 1)) (w := fun _ => r) (by simp)
    simpa [← Matrix.smul_one_eq_diagonal] using this
  have h1 : τ • ((1 : Mat 1) - (√c • 1 : Mat 1) * (H • 1) * (√c • 1)) = (τ * (1 - c * H)) • 1 := by
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    nth_rw 1 [← one_smul ℝ (1 : Mat 1)]
    rw [← sub_smul, smul_smul]
    congr 2
    rw [mul_left_comm, Real.mul_self_sqrt hc, mul_comm H]
  rw [riemStep]
  simp only [par, hs, h1, he, act_smul_one]
  refine Prod.ext ?_ ?_
  · ext i; simp [cst]
  · simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    congr 1
    linear_combination Real.exp (τ * (1 - c * H)) * Real.mul_self_sqrt hc

/-- The Bregman step in the scalar variables. -/
theorem breg_par {τ m c g H : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hH : 0 ≤ H) :
    bregStep τ (cst g) (H • 1) (par m c) =
      par (m + τ * (c * g)) (c * ((1 + τ) / (1 + τ * (c * H)))) := by
  have hi {r : ℝ} (hr : r ≠ 0) : (r • 1 : Mat 1)⁻¹ = r⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by simp [smul_smul, hr])
  have h0 : c⁻¹ + τ * H ≠ 0 := by positivity
  have h1 : 1 + τ * (c * H) ≠ 0 := by positivity
  rw [bregStep]
  simp only [par, hi hc.ne', act_smul_one, smul_smul, ← add_smul, hi h0]
  refine Prod.ext ?_ ?_
  · ext i; simp [cst, mul_assoc]
  · simp only
    congr 1
    field_simp

end pot1

/-! ### Gaussian averages -/

/-- The average of a function lying between two parabolas centered at the mean. -/
theorem gauss_sandwich {f : ℝ → ℝ} (hf : Continuous f) {m c a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ y, a₁ + b₁ * (y - m) + c₁ * (y - m) ^ 2 ≤ f y)
    (h₂ : ∀ y, f y ≤ a₂ + b₂ * (y - m) + c₂ * (y - m) ^ 2) :
    a₁ + c₁ * c ≤ ∫ z, f (m + √c * z) ∂gaussianReal 0 1 ∧
      ∫ z, f (m + √c * z) ∂gaussianReal 0 1 ≤ a₂ + c₂ * c := by
  have i1 : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have i2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have e2 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at this
    simpa [integral_id_gaussianReal] using this
  have hi (a b e : ℝ) : Integrable (fun z => a + b * (√c * z) + e * (√c * z) ^ 2) (gaussianReal 0 1) := by
    simp only [mul_pow, ← mul_assoc]
    exact ((integrable_const a).add (i1.const_mul _)).add (i2.const_mul _)
  have he (a b e : ℝ) : ∫ z, (a + b * (√c * z) + e * (√c * z) ^ 2) ∂gaussianReal 0 1 = a + e * c := by
    simp only [mul_pow, ← mul_assoc]
    have i3 : Integrable (fun z => a + b * √c * z) (gaussianReal 0 1) :=
      (integrable_const a).add (i1.const_mul _)
    rw [integral_add i3 (i2.const_mul _),
      integral_add (integrable_const a) (i1.const_mul _), integral_const_mul, integral_const_mul, e2,
      integral_id_gaussianReal, Real.sq_sqrt hc]
    simp
  have h₁' (z : ℝ) := h₁ (m + √c * z)
  have h₂' (z : ℝ) := h₂ (m + √c * z)
  simp only [add_sub_cancel_left] at h₁' h₂'
  have hfi : Integrable (fun z => f (m + √c * z)) (gaussianReal 0 1) := by
    refine ((hi a₁ b₁ c₁).norm.add (hi a₂ b₂ c₂).norm).mono' (by fun_prop) (.of_forall fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (a₁ + b₁ * (√c * z) + c₁ * (√c * z) ^ 2), h₁' z,
        abs_nonneg (a₂ + b₂ * (√c * z) + c₂ * (√c * z) ^ 2)]
    · linarith [le_abs_self (a₂ + b₂ * (√c * z) + c₂ * (√c * z) ^ 2), h₂' z,
        abs_nonneg (a₁ + b₁ * (√c * z) + c₁ * (√c * z) ^ 2)]
  rw [← he a₁ b₁ c₁, ← he a₂ b₂ c₂]
  exact ⟨integral_mono (hi _ _ _) hfi h₁', integral_mono hfi (hi _ _ _) h₂'⟩

namespace Pot

variable {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ} {v v' h : ℝ → ℝ} (P : Pot κ L₀ w B x₀ N x v v' h)
include P

theorem continuous_v' : Continuous v' := continuous_iff_continuousAt.2 fun y => (P.d2 y).continuousAt

theorem hess_eq (θ : Vec 1) : hess (pot1 v) θ = h (θ 0) • 1 := pot1_hess P.d1 P.d2 θ

theorem normalized (hκ : 1 ≤ κ) : Normalized (pot1 v) 1 κ := by
  refine ⟨?_, one_pos, hκ, fun θ => ?_⟩
  · have : ContDiff ℝ ∞ (pot1 v) :=
      P.smooth_v.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact_mod_cast contDiff_infty.1 this 2
  · rw [P.hess_eq, smul_one_le, smul_one_le]
    exact ⟨P.lo _, P.hi _⟩

theorem uniformCurvature (hκ : 1 ≤ κ) : UniformCurvature (pot1 v) :=
  ⟨(P.normalized hκ).contDiff, 1, κ, one_pos, hκ, fun θ => by simpa using (P.normalized hκ).bounds θ⟩

theorem kappaRel_eq (hκ : 1 ≤ κ) (hw : 0 < w) {Q : Mat 1} (hQ : Q.PosDef) :
    kappaRel (pot1 v) Q = κ := by
  have hU := P.uniformCurvature hκ
  have hq : 0 < Q 0 0 := by simpa using hQ.diag_pos (i := (0 : Fin 1))
  rw [mat_eq Q, kappaRel_smul hU Matrix.PosDef.one hq]
  have h1 : hess (pot1 v) (cst 0) = (1 : ℝ) • 1 := by rw [P.hess_eq]; exact congrArg (· • _) P.h0
  have h2 : hess (pot1 v) (cst (x 0)) = κ • 1 := by
    rw [P.hess_eq]
    exact congrArg (· • _) (P.near 0 (Nat.zero_le _) _ (by simp [cst]; positivity))
  have ha : alphaRel (pot1 v) 1 = 1 := IsGreatest.csSup_eq
    ⟨fun θ => by simpa using ((P.normalized hκ).bounds θ).1,
      fun s hs => smul_one_le.1 (by simpa only [h1, inv_one] using hs (cst 0))⟩
  have hb : betaRel (pot1 v) 1 = κ := IsLeast.csInf_eq
    ⟨fun θ => by simpa using ((P.normalized hκ).bounds θ).2,
      fun s hs => smul_one_le.1 (by simpa only [h2, inv_one] using hs (cst (x 0)))⟩
  rw [kappaRel, ha, hb, div_one]

theorem kappaAff_eq (hκ : 1 ≤ κ) (hw : 0 < w) : kappaAff (pot1 v) = κ := by
  obtain ⟨Q, hQ, h⟩ := exists_kappaAff (P.uniformCurvature hκ)
  rw [← h, P.kappaRel_eq hκ hw hQ]

theorem v_lower (hκ : 1 ≤ κ) (y : ℝ) : y ^ 2 / 2 ≤ v y := by
  have := (P.normalized hκ).taylor_lower (cst 0) (cst y)
  rw [pot1_gradient P.d1, EuclideanSpace.norm_sq_eq] at this
  simp [pot1, cst, P.v0, P.v'0, PiLp.inner_apply] at this
  linarith

theorem v_upper (y : ℝ) : v y ≤ y ^ 2 + x₀ ^ 2 / 2 := by
  have hd (z : ℝ) : HasDerivAt (fun z => v z - z ^ 2 / 2) (v' z - z) z :=
    ((P.d1 z).sub (((hasDerivAt_pow 2 z).div_const 2))).congr_deriv (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := y) (s := Set.univ)
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => P.grow z) convex_univ trivial trivial
  simp only [P.v0, Real.norm_eq_abs] at this
  have h1 := le_trans (le_abs_self _) this
  have h2 : x₀ * |y - 0| ≤ x₀ ^ 2 / 2 + y ^ 2 / 2 := by
    rw [sub_zero]; nlinarith [sq_nonneg (x₀ - |y|), sq_abs y]
  linarith

variable (hκ : 1 ≤ κ) (hw : 0 < w) {j : ℕ} (hj : j ≤ N) {m : ℝ} (hm : |m - x j| ≤ w / 8)
include hκ hw hj hm

theorem h_near (y : ℝ) : κ - 8 * κ / w ^ 2 * (y - m) ^ 2 ≤ h y := by
  by_cases hy : |y - x j| ≤ w / 2
  · rw [P.near j hj y hy, sub_le_self_iff]; positivity
  · have h1 : 3 / 8 * w ≤ |y - m| := by
      have := abs_sub_le y m (x j)
      linarith
    have h2 : (3 / 8 * w) ^ 2 ≤ (y - m) ^ 2 := by
      rw [← sq_abs (y - m)]; exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : κ ≤ 8 * κ / w ^ 2 * (y - m) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith [P.lo y]

theorem v'_near (y : ℝ) :
    |v' y - (v' (x j) + κ * (y - x j))| ≤ 4 * κ / w * (y - m) ^ 2 := by
  have hd (z : ℝ) : HasDerivAt (fun z => v' z - κ * z) (h z - κ) z :=
    ((P.d2 z).sub ((hasDerivAt_id z).const_mul κ)).congr_deriv (by simp)
  have e : v' y - (v' (x j) + κ * (y - x j)) = (v' y - κ * y) - (v' (x j) - κ * x j) := by ring
  rw [e]
  by_cases hy : |y - x j| ≤ w / 2
  · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (x := x j) (y := y)
      (s := Metric.closedBall (x j) (w / 2)) (fun z _ => (hd z).hasDerivWithinAt)
      (fun z hz => by rw [P.near j hj z (by simpa [Real.dist_eq] using hz)]; simp)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
      (by simpa [Real.dist_eq] using hy)
    rw [zero_mul, Real.norm_eq_abs] at this
    exact this.trans (by positivity)
  · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := κ) (x := x j) (y := y)
      (s := Set.univ) (fun z _ => (hd z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [P.lo z, P.hi z])
      convex_univ trivial trivial
    simp only [Real.norm_eq_abs] at this
    have h0 := abs_sub_le y m (x j)
    have h1 : 3 / 8 * w ≤ |y - m| := by linarith
    refine this.trans ?_
    rw [← sq_abs (y - m), div_mul_eq_mul_div, le_div_iff₀ hw]
    have h2 : |y - x j| ≤ 4 / 3 * |y - m| := by linarith
    have h3 : |y - x j| * w ≤ 4 * |y - m| ^ 2 := by nlinarith [abs_nonneg (y - m)]
    nlinarith

variable {c : ℝ} (hc : 0 ≤ c)
include hc

theorem mean_h : κ - 8 * κ / w ^ 2 * c ≤ ∫ z, h (m + √c * z) ∂gaussianReal 0 1 ∧
    ∫ z, h (m + √c * z) ∂gaussianReal 0 1 ≤ κ := by
  have := gauss_sandwich P.smooth_h.continuous (m := m) (a₁ := κ) (b₁ := 0) (c₁ := -(8 * κ / w ^ 2))
    (a₂ := κ) (b₂ := 0) (c₂ := 0) hc (fun y => by linarith [P.h_near hκ hw hj hm y])
    (fun y => by linarith [P.hi y])
  constructor <;> linarith [this.1, this.2]

theorem mean_v' :
    |∫ z, v' (m + √c * z) ∂gaussianReal 0 1 - (v' (x j) + κ * (m - x j))| ≤ 4 * κ / w * c := by
  have := gauss_sandwich P.continuous_v' (m := m) (a₁ := v' (x j) + κ * (m - x j)) (b₁ := κ)
    (c₁ := -(4 * κ / w)) (a₂ := v' (x j) + κ * (m - x j)) (b₂ := κ) (c₂ := 4 * κ / w) hc
    (fun y => by linarith [(abs_le.1 (P.v'_near hκ hw hj hm y)).1])
    (fun y => by linarith [(abs_le.1 (P.v'_near hκ hw hj hm y)).2])
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

omit hj hm hw in
theorem mean_v : (m ^ 2 + c) / 2 ≤ ∫ z, v (m + √c * z) ∂gaussianReal 0 1 ∧
    ∫ z, v (m + √c * z) ∂gaussianReal 0 1 ≤ m ^ 2 + c + x₀ ^ 2 / 2 := by
  have := gauss_sandwich P.smooth_v.continuous (m := m) (a₁ := m ^ 2 / 2) (b₁ := m) (c₁ := 1 / 2)
    (a₂ := m ^ 2 + x₀ ^ 2 / 2) (b₂ := 2 * m) (c₂ := 1) hc
    (fun y => by linarith [P.v_lower hκ y]) (fun y => by linarith [P.v_upper y])
  constructor <;> linarith [this.1, this.2]

end Pot

/-! ### The covariance and mean recursions stay in small intervals -/

theorem riem_cov {τ u r δ ε : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) (hu : |u - 1| ≤ ε) (hε : ε ≤ 1 / 8)
    (hr : 1 - δ ≤ r) (hr' : r ≤ 1) (hδ : 4 * δ ≤ ε) : |u * Real.exp (τ * (1 - u * r)) - 1| ≤ ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hu
  have hu0 : 0 < u := by linarith
  have hy1 : 1 - u ≤ 1 - u * r := by nlinarith
  have hy2 : 1 - u * r ≤ 1 - u + 3 / 10 * ε := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - u * r := ⟨_, rfl⟩
  rw [← hy] at hy1 hy2 ⊢
  have hy3 : |y| ≤ 13 / 10 * ε := abs_le.2 ⟨by linarith, by linarith⟩
  have hy4 : y ^ 2 ≤ (13 / 10 * ε) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy3 2
  rw [abs_le]
  constructor
  · have h3 := Real.add_one_le_exp (τ * y)
    have h4 : u * (τ * (1 - u) + 1) ≤ u * Real.exp (τ * y) :=
      mul_le_mul_of_nonneg_left (le_trans (by nlinarith) h3) hu0.le
    have h5 : (u - 1) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h6 : (u - 1) ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hτ, mul_nonneg (sub_nonneg.2 (hτ'.trans (by norm_num :
      (1 / 2 : ℝ) ≤ 1))) (by linarith : 0 ≤ u - 1 + ε)]
  · have h3 : Real.exp (τ * y) - 1 - τ * y ≤ (τ * y) ^ 2 := Scalar.exp_remainder (by
      rw [abs_mul, abs_of_nonneg hτ]; nlinarith [abs_nonneg y])
    have h4 : τ * y ^ 2 ≤ 11 / 100 * ε := by nlinarith [sq_nonneg y]
    have h5 : Real.exp (τ * y) ≤ 1 + τ * (1 - u + 41 / 100 * ε) := by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hy2 h4) hτ]
    have h6 := mul_le_mul_of_nonneg_left h5 hu0.le
    have h7 : u * τ * (1 - u + 41 / 100 * ε) ≤ 1 + ε - u := by
      rcases le_total 0 (1 - u + 41 / 100 * ε) with h | h
      · have : u * τ ≤ 9 / 16 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this h]
      · nlinarith [mul_nonneg hu0.le hτ]
    nlinarith

theorem breg_cov {τ u r δ ε : ℝ} (hτ : 0 ≤ τ) (hu : |u - 1| ≤ ε) (hε : ε ≤ 1 / 8)
    (hr : 1 - δ ≤ r) (hr' : r ≤ 1) (hδ : 4 * δ ≤ ε) :
    |u * ((1 + τ) / (1 + τ * (u * r))) - 1| ≤ ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hu
  have hu0 : 0 < u := by linarith
  have hr0 : 0 < r := by linarith
  have hd : 0 < 1 + τ * (u * r) := by positivity
  have hr3 : u * r ≤ u := by nlinarith
  rw [← mul_div_assoc, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hd]
    have h3 : (1 - ε) * (τ * (u * r)) ≤ (1 - ε) * (τ * u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr3 hτ) (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hε0 hτ) hu0.le]
  · rw [sub_le_iff_le_add, div_le_iff₀ hd]
    have h3 : 1 ≤ (1 + ε) * r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hτ hu0.le)]

theorem mean_step {θ κ u D V e G ε w : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hθκ : θ * κ ≤ 1 / 2)
    (hw : 0 < w) (hu : |u - 1| ≤ ε) (hε : ε ≤ 1 / 8) (hD : |D| ≤ w / 8) (hV : |V| ≤ G)
    (he : |e| ≤ 9 / 2 / w) (hG : ε * G + 6 / w ≤ 7 / 64 * (κ * w)) :
    |D - θ * (u * (V + κ * D + e) - V)| ≤ w / 8 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hu0 : 0 < u := by linarith
  have hθκ0 : 0 ≤ θ * κ := mul_nonneg hθ hκ
  have hθu : θ * κ * u ≤ 1 := by nlinarith
  have hw' : 0 < 1 / w := by positivity
  have e1 : D - θ * (u * (V + κ * D + e) - V) =
      D * (1 - θ * κ * u) - θ * ((u - 1) * V + u * e) := by ring
  have h3 : |D * (1 - θ * κ * u)| ≤ w / 8 * (1 - θ * κ * u) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ * κ * u)]
    exact mul_le_mul_of_nonneg_right hD (by linarith)
  have h4 : |(u - 1) * V + u * e| ≤ ε * G + 6 / w := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hu hV (abs_nonneg _) ((abs_nonneg _).trans hu)
    · rw [abs_mul, abs_of_pos hu0]
      have : u * |e| ≤ 9 / 8 * (9 / 2 / w) := mul_le_mul (by linarith) he (abs_nonneg _) (by norm_num)
      refine this.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hw.le
  have h5 : |θ * ((u - 1) * V + u * e)| ≤ θ * (7 / 64 * (κ * w)) := by
    rw [abs_mul, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (h4.trans hG) hθ
  have h6 : θ * κ * w * (7 / 8) ≤ θ * κ * w * u :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hθκ0 hw.le)
  rw [e1]
  refine (abs_sub _ _).trans ?_
  linarith

/-- The state is close to the `j`-th center and to the variance `1 / κ`. -/
def Near (κ w ε xj : ℝ) (a : Param 1) : Prop :=
  ∃ m c : ℝ, 0 < c ∧ a = par m c ∧ |m - xj| ≤ w / 8 ∧ |κ * c - 1| ≤ ε

namespace Pot

variable {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ} {v v' h : ℝ → ℝ} (P : Pot κ L₀ w B x₀ N x v v' h)
include P

theorem near_step {η ε G : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hκ : 1 ≤ κ) (hw : 0 < w)
    (hε : ε ≤ 1 / 8) (hδ : 36 / (κ * w ^ 2) ≤ ε) (hG : ε * G + 6 / w ≤ 7 / 64 * (κ * w))
    {j : ℕ} (hj : j ≤ N) (hxG : |v' (x j)| ≤ G) (hx : x (j + 1) = x j - η / κ ^ 2 * v' (x j))
    {a : Param 1} (ha : Near κ w ε (x j) a) :
    Near κ w ε (x (j + 1)) (riemUpdate (pot1 v) (η / κ) a) ∧
      Near κ w ε (x (j + 1)) (bregUpdate (pot1 v) (η / κ) a) := by
  obtain ⟨m, c, hc, rfl, hm, hu⟩ := ha
  have hκ0 : 0 < κ := by linarith
  have hτ : 0 < η / κ := by positivity
  have hτ' : η / κ ≤ 1 / 2 := (div_le_self hη.le hκ).trans hη'
  have hu' := abs_le.1 hu
  have hu2 : κ * c ≤ 9 / 8 := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ z, h (m + √c * z) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z, v' (m + √c * z) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have h1 := P.mean_h hκ hw hj hm hc.le
  have h2 := P.mean_v' hκ hw hj hm hc.le
  have hHe : meanHess (pot1 v) (par m c) = H • 1 := by
    rw [hH]; exact meanHess_par P.d1 P.d2 P.smooth_h.continuous m hc.le
  have hIe : score (pot1 v) (par m c) = cst (-I) := by
    rw [hI]; exact score_par P.d1 P.continuous_v' m hc.le
  rw [← hH] at h1
  rw [← hI] at h2
  have hr1 : 1 - 9 / (κ * w ^ 2) ≤ H / κ := by
    rw [le_div_iff₀ hκ0]
    refine le_trans ?_ h1.1
    have : 8 * κ / w ^ 2 * c ≤ 9 / w ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e : (1 - 9 / (κ * w ^ 2)) * κ = κ - 9 / w ^ 2 := by field_simp
    linarith
  have hr2 : H / κ ≤ 1 := (div_le_one hκ0).2 h1.2
  have hδ' : 4 * (9 / (κ * w ^ 2)) ≤ ε := by rw [← mul_div_assoc]; norm_num; exact hδ
  have hH0 : 0 ≤ H := by
    have h36 : 0 ≤ 9 / (κ * w ^ 2) := by positivity
    have : 0 ≤ H / κ := by linarith
    have := mul_nonneg this hκ0.le
    rwa [div_mul_cancel₀ _ hκ0.ne'] at this
  have hM : κ * c * (H / κ) = c * H := by field_simp
  have hmean : |m + η / κ * (c * -I) - x (j + 1)| ≤ w / 8 := by
    have he : |I - (v' (x j) + κ * (m - x j))| ≤ 9 / 2 / w := by
      refine h2.trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hw.le
    have := mean_step (θ := η / κ ^ 2) (by positivity) hκ0.le
      (by rw [div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hκ0.ne']; exact hτ') hw hu hε hm hxG he hG
    convert this using 2
    rw [hx]
    field_simp
    ring
  have hfin {ρ : ℝ} (hρ : |κ * c * ρ - 1| ≤ ε) :
      Near κ w ε (x (j + 1)) (par (m + η / κ * (c * -I)) (c * ρ)) := by
    refine ⟨_, _, ?_, rfl, hmean, by rwa [← mul_assoc]⟩
    have := (abs_le.1 hρ).1
    have h3 : 0 < κ * (c * ρ) := by rw [← mul_assoc]; linarith
    exact pos_of_mul_pos_right h3 hκ0.le
  constructor
  · rw [riemUpdate, hHe, hIe, riem_par hc.le]
    refine hfin ?_
    rw [← hM]
    exact riem_cov hτ.le hτ' hu hε hr1 hr2 hδ'
  · rw [bregUpdate, hHe, hIe, breg_par hc hτ.le hH0]
    refine hfin ?_
    rw [← hM]
    exact breg_cov hτ.le hu hε hr1 hr2 hδ'

end Pot

theorem iterate_near {κ w ε : ℝ} {N : ℕ} {x : ℕ → ℝ} {F : Param 1 → Param 1}
    (hF : ∀ j ≤ N, ∀ a, Near κ w ε (x j) a → Near κ w ε (x (j + 1)) (F a)) {a : Param 1}
    (h0 : Near κ w ε (x 0) a) (n : ℕ) (hn : n ≤ N) : Near κ w ε (x n) (F^[n] a) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hF n (by omega) _ (ih (by omega))

/-! ### Comparison of the gaps -/

namespace Pot

variable {κ L₀ w B x₀ : ℝ} {N : ℕ} {x : ℕ → ℝ} {v v' h : ℝ → ℝ} (P : Pot κ L₀ w B x₀ N x v v' h)
include P

theorem v_upper' (hκ : 1 ≤ κ) (y : ℝ) : v y ≤ κ / 2 * y ^ 2 := by
  have := (P.normalized hκ).taylor_upper (cst 0) (cst y)
  rw [pot1_gradient P.d1, EuclideanSpace.norm_sq_eq] at this
  simp [pot1, cst, P.v0, P.v'0, PiLp.inner_apply] at this
  linarith

theorem energy_lower (hκ : 1 ≤ κ) (m : ℝ) {c : ℝ} (hc : 0 < c) :
    m ^ 2 / 2 ≤ energy (pot1 v) (par m c) := by
  rw [energy_par P.smooth_v.continuous m hc.le]
  linarith [(P.mean_v (m := m) hκ hc.le).1, Real.log_le_sub_one_of_pos hc]

theorem energy_zero (hκ : 1 ≤ κ) : energy (pot1 v) (par 0 κ⁻¹) ≤ κ / 2 := by
  have hκ0 : 0 < κ := by linarith
  have := (gauss_sandwich P.smooth_v.continuous (m := 0) (a₁ := 0) (b₁ := 0) (c₁ := 0) (a₂ := 0)
    (b₂ := 0) (c₂ := κ / 2) (inv_pos.2 hκ0).le
    (fun y => by linarith [P.v_lower hκ y, sq_nonneg y])
    (fun y => by rw [sub_zero]; linarith [P.v_upper' hκ y])).2
  rw [energy_par P.smooth_v.continuous 0 (inv_pos.2 hκ0).le, Real.log_inv]
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hκ0.ne'] at this
  linarith [Real.log_le_sub_one_of_pos hκ0]

theorem energy_start (hκ : 1 ≤ κ) : energy (pot1 v) (par x₀ κ⁻¹) ≤ 3 / 2 * x₀ ^ 2 + κ := by
  have hκ0 : 0 < κ := by linarith
  rw [energy_par P.smooth_v.continuous x₀ (inv_pos.2 hκ0).le, Real.log_inv]
  linarith [(P.mean_v (m := x₀) hκ (inv_pos.2 hκ0).le).2, Real.log_le_sub_one_of_pos hκ0,
    inv_le_one_of_one_le₀ hκ]

theorem gap_compare (hκ : 1 ≤ κ) (hx : 7 * κ ≤ x₀ ^ 2) {opt : Param 1}
    (ho : IsOptimal (pot1 v) opt) {m c : ℝ} (hc : 0 < c) (hm : x₀ / 2 ≤ m) (hx₀ : 0 ≤ x₀) :
    1 / 32 * gap (pot1 v) opt (par x₀ κ⁻¹) ≤ gap (pot1 v) opt (par m c) := by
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

end Pot

theorem size_sep {a η κ : ℝ} (hη : 0 < η) (ha : 0 < a) (hκ : 2 ≤ κ) :
    2 * (a * κ) ≤ η / κ ^ 2 * (3 / 4 * (4 * a * κ ^ 4 / η)) := by
  have hκ0 : 0 < κ := by linarith
  have hw : 0 < a * κ := by positivity
  have : η / κ ^ 2 * (3 / 4 * (4 * a * κ ^ 4 / η)) = 3 * (a * κ) * κ := by field_simp
  rw [this]; nlinarith

theorem size_shadow {a η κ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (ha : 0 < a) (hκ : 2 ≤ κ)
    (hK : 2688 ≤ a ^ 2 * κ * η) :
    36 / (κ * (a * κ) ^ 2) * (2 * (4 * a * κ ^ 4 / η)) + 6 / (a * κ) ≤ 7 / 64 * (κ * (a * κ)) := by
  have hκ0 : 0 < κ := by linarith
  have e1 : 36 / (κ * (a * κ) ^ 2) * (2 * (4 * a * κ ^ 4 / η)) = 288 * κ / (a * η) := by
    field_simp; norm_num
  have e2 : 6 / (a * κ) ≤ 6 * κ / (a * η) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : η ≤ κ * κ := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this ha.le]
  have e3 : 288 * κ / (a * η) + 6 * κ / (a * η) ≤ 7 / 64 * (κ * (a * κ)) := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hK hκ0.le]
  linarith

theorem size_big {η κ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hκ : 2 ≤ κ) : 8 ≤ κ ^ 2 / η := by
  rw [le_div_iff₀ hη]; nlinarith

theorem size_gap {a η κ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hκ : 2 ≤ κ)
    (ha : 5376 ≤ a ^ 2 * κ) : 7 * κ ≤ (4 * a * κ ^ 4 / η) ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have hkη2 := size_big hη hη' hκ
  have e : (4 * a * κ ^ 4 / η) ^ 2 = 16 * (a ^ 2 * κ * κ ^ 3 * (κ ^ 2 / η) ^ 2) := by ring
  have h1 : κ ≤ κ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 : 1 ≤ (κ ^ 2 / η) ^ 2 := one_le_pow₀ (by linarith)
  have h3 : 5376 * κ ≤ a ^ 2 * κ * κ ^ 3 := mul_le_mul ha h1 hκ0.le (by positivity)
  have h4 : 5376 * κ * 1 ≤ a ^ 2 * κ * κ ^ 3 * (κ ^ 2 / η) ^ 2 :=
    mul_le_mul h3 h2 zero_le_one (by positivity)
  rw [e]; linarith

/-- The construction for one value of `κ`, with all size conditions collected in `hK`. -/
theorem main_aux {φ Φ : ℝ → ℝ} {A b η L₀ κ a : ℝ} (hb : Bump φ Φ A b) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (ha : 0 < a) (haA : L₀ * a = A) (hκ : 2 ≤ κ) (hK : 2688 ≤ a ^ 2 * κ * η) {N : ℕ}
    (hN : N ≤ 1 / 8 * κ ^ 2 / η) :
    ∃ (x : ℕ → ℝ) (v v' h : ℝ → ℝ), Pot κ L₀ (a * κ) ((κ - 1) * (a * κ) * b) (x 0) N x v v' h ∧
      7 * κ ≤ x 0 ^ 2 ∧ 0 ≤ x 0 ∧ ∀ F : Param 1 → Param 1,
        F = riemUpdate (pot1 v) (η / κ) ∨ F = bregUpdate (pot1 v) (η / κ) → ∀ n ≤ N,
          ∃ m c : ℝ, 0 < c ∧ F^[n] (par (x 0) κ⁻¹) = par m c ∧ x 0 / 2 ≤ m := by
  have hκ0 : 0 < κ := by linarith
  have hw : 0 < a * κ := by positivity
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = 4 * a * κ ^ 4 / η := ⟨_, rfl⟩
  have hx₀0 : 0 < x₀ := by rw [hx₀]; positivity
  have hkη2 := size_big hη hη' hκ
  have hx₀' : x₀ = 4 * a * κ ^ 2 * (κ ^ 2 / η) := by rw [hx₀]; ring
  have hN' : (N : ℝ) ≤ 1 / 8 * (κ ^ 2 / η) := by rwa [← mul_div_assoc]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbig : (κ - 1) * (a * κ) * (2 * (N + 1)) ≤ x₀ := by
    have h1 : (κ - 1) * (a * κ) ≤ a * κ ^ 2 := by nlinarith
    have h2 : 2 * ((N : ℝ) + 1) ≤ 4 * (κ ^ 2 / η) := by linarith
    calc _ ≤ a * κ ^ 2 * (4 * (κ ^ 2 / η)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = x₀ := by rw [hx₀']; ring
  have hB0 : 0 ≤ (κ - 1) * (a * κ) := mul_nonneg (by linarith) hw.le
  have hθ : 0 < η / κ ^ 2 := by positivity
  have hsep : 2 * (a * κ) ≤ η / κ ^ 2 * (3 / 4 * x₀) := by rw [hx₀]; exact size_sep hη ha hκ
  have hwx : 4 * (a * κ) ≤ 3 / 4 * x₀ := by
    have h1 : 1 ≤ κ ^ 2 := by nlinarith
    have : a * κ * 1 ≤ a * κ * κ := mul_le_mul_of_nonneg_left (by linarith) hw.le
    rw [hx₀']
    nlinarith [mul_le_mul_of_nonneg_left hkη2 (by positivity : 0 ≤ a * κ ^ 2)]
  obtain ⟨x, hx0, hxr, hxb, hxs⟩ := exists_centers (N := N) (θ := η / κ ^ 2) (x₀ := x₀)
    (B := (κ - 1) * (a * κ) * b) hθ hx₀0 (mul_nonneg hB0 hb.b_nonneg)
    (le_trans (by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      nlinarith [hb.b_le, hb.b_nonneg]) hbig)
    (by
      have : 1 / 8 * (κ ^ 2 / η) * (η / κ ^ 2) = 1 / 8 := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_right hN' hθ.le)
  have hxw (j : ℕ) (hj : j ≤ N) : a * κ ≤ x j := by linarith [(hxb j hj).2]
  obtain ⟨v, v', h, P⟩ := exists_pot hb (κ := κ) (L₀ := L₀) (w := a * κ) (x₀ := x₀) (x := x) (N := N)
    (by linarith) hw hxw (fun i j hij hj => hsep.trans (hxs i j hij hj))
    (by rw [← haA]; nlinarith [hb.A_pos]) rfl hbig
  have hG (j : ℕ) (hj : j ≤ N) : |v' (x j)| ≤ 2 * x₀ := by
    have h1 := abs_le.1 (P.grow (x j))
    have h2 := hxb j hj
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hrec (j : ℕ) (hj : j ≤ N) : x (j + 1) = x j - η / κ ^ 2 * v' (x j) := by
    rw [hxr, P.center j hj]
  have ha2κ : 5376 ≤ a ^ 2 * κ := by nlinarith [(by positivity : 0 < a ^ 2 * κ)]
  have hε : 36 / (κ * (a * κ) ^ 2) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ κ ^ 2 := by nlinarith
    nlinarith [mul_le_mul ha2κ this zero_le_one (by positivity)]
  have hcond : 36 / (κ * (a * κ) ^ 2) * (2 * x₀) + 6 / (a * κ) ≤ 7 / 64 * (κ * (a * κ)) := by
    rw [hx₀]; exact size_shadow hη hη' ha hκ hK
  have h7 : 7 * κ ≤ x₀ ^ 2 := by rw [hx₀]; exact size_gap hη hη' hκ ha2κ
  refine ⟨x, v, v', h, hx0 ▸ P, hx0 ▸ h7, hx0 ▸ hx₀0.le, fun F hF n hn => ?_⟩
  have h0 : Near κ (a * κ) (36 / (κ * (a * κ) ^ 2)) (x 0) (par (x 0) κ⁻¹) :=
    ⟨x 0, κ⁻¹, inv_pos.2 hκ0, rfl, by rw [sub_self, abs_zero]; positivity, by
      rw [mul_inv_cancel₀ hκ0.ne', sub_self, abs_zero]; positivity⟩
  obtain ⟨m, c, hc, hmc, hm, -⟩ := iterate_near (F := F) (fun j hj q hq => by
    have := P.near_step hη hη' (by linarith) hw hε le_rfl hcond hj (hG j hj) (hrec j hj) hq
    rcases hF with rfl | rfl
    exacts [this.1, this.2]) h0 n hn
  refine ⟨m, c, hc, hmc, ?_⟩
  rw [hx0]
  linarith [(hxb n hn).2, (abs_le.1 hm).1]

end FixedStepSharpAux

end FisherRaoGVI
