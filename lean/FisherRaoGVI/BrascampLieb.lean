module

public import FisherRaoGVI.Taylor
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Covariance
public import FisherRaoGVI.KL
public import FisherRaoGVI.Affine
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic

/-! # The Brascamp–Lieb inequality for uniformly convex potentials

Brascamp and Lieb, J. Funct. Anal. 22 (1976), by induction on the dimension. The weight
`⟨(∇²V)⁻¹ ∇f, ∇f⟩` enters as any bounded continuous `G` with `0 ≤ G + 2 ∇f·u + ∇²V[u, u]`
for all `u`, so no matrix is inverted. -/

@[expose] public section

open MeasureTheory

namespace FisherRaoGVI

namespace BrascampLiebAux

section classes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A `C²` potential with uniformly positive and bounded Hessian. -/
structure Pot (V : E → ℝ) (V' : E → E →L[ℝ] ℝ) (V'' : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  d1 : ∀ x, HasFDerivAt V (V' x) x
  d2 : ∀ x, HasFDerivAt V' (V'' x) x
  cont : Continuous V''
  symm : ∀ x u w, V'' x u w = V'' x w u
  lower : ∃ α, 0 < α ∧ ∀ x u, α * ‖u‖ ^ 2 ≤ V'' x u u
  upper : ∃ β, ∀ x, ‖V'' x‖ ≤ β

/-- A `C¹` function with bounded derivative. -/
structure Lip (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) : Prop where
  d : ∀ x, HasFDerivAt f (f' x) x
  cont : Continuous f'
  bdd : ∃ L, ∀ x, ‖f' x‖ ≤ L

/-- A continuous function of at most quadratic growth. -/
structure Quad (p : E → ℝ) : Prop where
  cont : Continuous p
  bdd : ∃ A, ∀ x, |p x| ≤ A * (1 + ‖x‖) ^ 2

theorem Lip.continuous {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (h : Lip f f') : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (h.d x).continuousAt

theorem Lip.growth {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (h : Lip f f') :
    ∃ A, 0 ≤ A ∧ ∀ x, |f x| ≤ A * (1 + ‖x‖) := by
  obtain ⟨L, hL⟩ := h.bdd
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨|f 0| + L, by positivity, fun x => ?_⟩
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (fun x _ => (h.d x).hasFDerivWithinAt) (fun x _ => hL x) (Set.mem_univ 0) (Set.mem_univ x)
  simp only [Real.norm_eq_abs, sub_zero] at h1
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  nlinarith [mul_nonneg (abs_nonneg (f 0)) (norm_nonneg x)]

theorem Lip.quad_mul {f g : E → ℝ} {f' g' : E → E →L[ℝ] ℝ} (hf : Lip f f') (hg : Lip g g') :
    Quad fun x => f x * g x := by
  obtain ⟨A, hA, h1⟩ := hf.growth
  obtain ⟨B, hB, h2⟩ := hg.growth
  refine ⟨hf.continuous.mul hg.continuous, A * B, fun x => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (h1 x) (h2 x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Lip.const (c : ℝ) : Lip (fun _ : E => c) fun _ => 0 :=
  ⟨fun x => hasFDerivAt_const c x, continuous_const, 0, by simp⟩

theorem Lip.quad {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (h : Lip f f') : Quad f := by
  simpa using h.quad_mul (Lip.const 1)

omit [NormedSpace ℝ E] in
theorem Quad.of_bdd {p : E → ℝ} (h : Continuous p) {M : ℝ} (hM : ∀ x, |p x| ≤ M) : Quad p := by
  refine ⟨h, M, fun x => (hM x).trans ?_⟩
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  exact le_mul_of_one_le_right h0 (one_le_pow₀ (by linarith [norm_nonneg x]))

omit [NormedSpace ℝ E] in
theorem Quad.add {p q : E → ℝ} (hp : Quad p) (hq : Quad q) : Quad fun x => p x + q x := by
  obtain ⟨A, hA⟩ := hp.bdd
  obtain ⟨B, hB⟩ := hq.bdd
  refine ⟨hp.cont.add hq.cont, A + B, fun x => (abs_add_le _ _).trans ?_⟩
  linarith [hA x, hB x]

omit [NormedSpace ℝ E] in
theorem Quad.const_mul {p : E → ℝ} (hp : Quad p) (c : ℝ) : Quad fun x => c * p x := by
  obtain ⟨A, hA⟩ := hp.bdd
  refine ⟨continuous_const.mul hp.cont, |c| * A, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg c)

theorem Pot.lip {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {V'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : Pot V V' V'') (w : E) :
    Lip (fun x => V' x w) fun x => (V'' x).flip w := by
  obtain ⟨β, hβ⟩ := h.upper
  refine ⟨fun x => ?_, ?_, β * ‖w‖, fun x => ?_⟩
  · simpa using (h.d2 x).clm_apply (hasFDerivAt_const w x)
  · exact ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp h.cont).clm_apply continuous_const
  · refine ((V'' x).flip.le_opNorm w).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right (hβ x) (norm_nonneg w)

theorem Pot.continuous {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {V'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : Pot V V' V'') : Continuous V :=
  continuous_iff_continuousAt.2 fun x => (h.d1 x).continuousAt

theorem Pot.quad_lower {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {V'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : Pot V V' V'') : ∃ α, 0 < α ∧ ∀ x, V 0 - ‖V' 0‖ * ‖x‖ + α * ‖x‖ ^ 2 ≤ V x := by
  obtain ⟨α, hα, hl⟩ := h.lower
  refine ⟨α / 2, by positivity, fun x => ?_⟩
  have hc : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s • x) x s := fun s => by
    simpa using (hasDerivAt_id s).smul_const x
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => V (s • x)) (V' (s • x) x) s := fun s =>
    (h.d1 _).comp_hasDerivAt s (hc s)
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => V' (s • x) x) (V'' (s • x) x x) s := fun s =>
    HasFDerivAt.comp_hasDerivAt (l := fun y => V' y x) (l' := (V'' (s • x)).flip x) s
      ((h.lip x).d (s • x)) (hc s)
  have h3 := TaylorAux.taylor_one h1 h2 fun s => hl _ x
  simp only [zero_smul, one_smul] at h3
  have h4 := abs_le.1 ((V' 0).le_opNorm x)
  linarith [h4.1]

/-- Restriction to an affine subspace. -/
theorem Pot.comp {V : F → ℝ} {V' : F → F →L[ℝ] ℝ} {V'' : F → F →L[ℝ] F →L[ℝ] ℝ}
    (h : Pot V V' V'') (T : E →L[ℝ] F) (c : F) {m : ℝ} (hm : 0 < m)
    (hT : ∀ u, m * ‖u‖ ≤ ‖T u‖) :
    Pot (fun x => V (T x + c)) (fun x => (V' (T x + c)).comp T)
      fun x => (ContinuousLinearMap.precomp ℝ T).comp ((V'' (T x + c)).comp T) := by
  set P : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ T
  have hd : ∀ x, HasFDerivAt (fun x => T x + c) T x := fun x => T.hasFDerivAt.add_const c
  obtain ⟨α, hα, hl⟩ := h.lower
  obtain ⟨β, hβ⟩ := h.upper
  refine ⟨fun x => (h.d1 _).comp x (hd x), fun x => ?_, ?_, fun x u w => ?_,
    ⟨α * m ^ 2, by positivity, fun x u => ?_⟩, ⟨‖P‖ * (β * ‖T‖),
      fun x => ?_⟩⟩
  · exact HasFDerivAt.comp (g := P) (f := fun x => V' (T x + c)) x
      (P).hasFDerivAt ((h.d2 _).comp x (hd x))
  · exact continuous_const.clm_comp ((h.cont.comp (by fun_prop)).clm_comp continuous_const)
  · exact h.symm _ _ _
  · refine le_trans ?_ (hl (T x + c) (T u))
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hT u) 2) hα.le
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hβ _) (norm_nonneg _))

theorem Lip.comp {f : F → ℝ} {f' : F → F →L[ℝ] ℝ} (h : Lip f f') (T : E →L[ℝ] F) (c : F) :
    Lip (fun x => f (T x + c)) fun x => (f' (T x + c)).comp T := by
  obtain ⟨L, hL⟩ := h.bdd
  refine ⟨fun x => (h.d _).comp x (T.hasFDerivAt.add_const c),
    (h.cont.comp (by fun_prop)).clm_comp continuous_const, L * ‖T‖, fun x => ?_⟩
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))

theorem Lip.sub_mul {f g : E → ℝ} {f' g' : E → E →L[ℝ] ℝ} (hf : Lip f f') (hg : Lip g g')
    (s : ℝ) : Lip (fun x => f x - s * g x) fun x => f' x - s • g' x := by
  obtain ⟨L, hL⟩ := hf.bdd
  obtain ⟨K, hK⟩ := hg.bdd
  refine ⟨fun x => (hf.d x).sub ((hg.d x).const_mul s), hf.cont.sub (hg.cont.const_smul s),
    L + |s| * K, fun x => (norm_sub_le _ _).trans (add_le_add (hL x) ?_)⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg s)

end classes

section integrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem exp_quad_bound (n : ℕ) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ n * Real.exp (A * t - c * t ^ 2) ≤ C := by
  refine ⟨n.factorial * Real.exp (1 + (A + 1) ^ 2 / (4 * c)), by positivity, fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (x := 1 + t) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_comm] at h1
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : (A + 1) * t - c * t ^ 2 ≤ (A + 1) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * t - (A + 1))]
  linarith

theorem integrable_weight {U : E → ℝ} (hU : Continuous U) {a A c : ℝ} (hc : 0 < c)
    (h : ∀ x, a - A * ‖x‖ + c * ‖x‖ ^ 2 ≤ U x) :
    Integrable (fun x => (1 + ‖x‖) ^ 2 * Real.exp (-U x)) μ := by
  set n := Module.finrank ℝ E + 1
  obtain ⟨C, hC, hb⟩ := exp_quad_bound (2 + n) A hc
  have hi := (integrable_one_add_norm (E := E) (μ := μ) (r := (n : ℝ))
    (by simp [n])).const_mul (Real.exp (-a) * C)
  refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  have hx := norm_nonneg x
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : Real.exp (-U x) ≤ Real.exp (-a) * Real.exp (A * ‖x‖ - c * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; gcongr; linarith [h x]
  calc (1 + ‖x‖) ^ 2 * Real.exp (-U x) * (1 + ‖x‖) ^ n
      = (1 + ‖x‖) ^ (2 + n) * Real.exp (-U x) := by ring
    _ ≤ (1 + ‖x‖) ^ (2 + n) * (Real.exp (-a) * Real.exp (A * ‖x‖ - c * ‖x‖ ^ 2)) := by gcongr
    _ = Real.exp (-a) * ((1 + ‖x‖) ^ (2 + n) * Real.exp (A * ‖x‖ - c * ‖x‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ hx) (Real.exp_pos _).le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
variable {μ} in
theorem Quad.integrable {U p : E → ℝ} (hp : Quad p) (hU : Continuous U)
    (h : Integrable (fun x => (1 + ‖x‖) ^ 2 * Real.exp (-U x)) μ) :
    Integrable (fun x => p x * Real.exp (-U x)) μ := by
  obtain ⟨A, hA⟩ := hp.bdd
  refine (h.const_mul A).mono' (hp.cont.mul hU.neg.rexp).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA x) (Real.exp_pos _).le

theorem Pot.integrable {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {V'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : Pot V V' V'') {p : E → ℝ} (hp : Quad p) :
    Integrable (fun x => p x * Real.exp (-V x)) μ := by
  obtain ⟨α, hα, hl⟩ := h.quad_lower
  exact hp.integrable h.continuous (integrable_weight μ h.continuous hα hl)

end integrability

section oneDim

theorem lip_of_deriv {f f' : ℝ → ℝ} (h : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') {L : ℝ}
    (hb : ∀ y, |f' y| ≤ L) : Lip f fun y => f' y • ContinuousLinearMap.id ℝ ℝ :=
  ⟨fun y => (h y).hasFDerivAt.congr_fderiv (by ext; simp), by fun_prop, L,
    fun y => by simpa [norm_smul] using hb y⟩

/-- The one-dimensional inequality: with `W' x₀ = 0` and `F = ∫_{x₀} K`, Cauchy–Schwarz gives
`(g - g x₀)² ≤ F W'`, and `∫ F W' e^{-W} = ∫ K e^{-W}`. -/
theorem one_dim {W W' W'' g g' K : ℝ → ℝ} {α β M : ℝ} (hα : 0 < α)
    (h1 : ∀ y, HasDerivAt W (W' y) y) (h2 : ∀ y, HasDerivAt W' (W'' y) y) (hc : Continuous W'')
    (hl : ∀ y, α ≤ W'' y) (hu : ∀ y, W'' y ≤ β) (hg : ∀ y, HasDerivAt g (g' y) y)
    (hK : Continuous K) (hM : ∀ y, |K y| ≤ M) (h : ∀ y s, 0 ≤ K y + 2 * s * g' y + s ^ 2 * W'' y) :
    Integrable (fun y => g y ^ 2 * Real.exp (-W y)) ∧
    (∫ y, g y ^ 2 * Real.exp (-W y)) * ∫ y, Real.exp (-W y) ≤
      (∫ y, g y * Real.exp (-W y)) ^ 2 +
        (∫ y, K y * Real.exp (-W y)) * ∫ y, Real.exp (-W y) := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt
  have hW'c : Continuous W' := continuous_iff_continuousAt.2 fun y => (h2 y).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  -- a critical point of `W`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, W' x₀ = 0 := by
    have hm : Monotone fun y => W' y - α * y := by
      have hd : ∀ y, HasDerivAt (fun y => W' y - α * y) (W'' y - α) y := fun y =>
        ((h2 y).sub ((hasDerivAt_id y).const_mul α)).congr_deriv (by rw [mul_one])
      exact monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
        rw [(hd y).deriv]; linarith [hl y]
    have h0 : 0 ≤ |W' 0| / α := by positivity
    have e : α * (|W' 0| / α) = |W' 0| := mul_div_cancel₀ _ hα.ne'
    have m1 := hm h0
    have m2 := hm (neg_nonpos.2 h0)
    simp only [mul_zero, sub_zero, mul_neg, e] at m1 m2
    exact mem_range_of_exists_le_of_exists_ge hW'c
      ⟨_, show W' (-(|W' 0| / α)) ≤ 0 by linarith [le_abs_self (W' 0)]⟩
      ⟨_, show 0 ≤ W' (|W' 0| / α) by linarith [neg_abs_le (W' 0)]⟩
  set F : ℝ → ℝ := fun y => ∫ t in x₀..y, K t
  have hF : ∀ y, HasDerivAt F (K y) y := fun y => hK.integral_hasStrictDerivAt x₀ y |>.hasDerivAt
  have hF0 : F x₀ = 0 := intervalIntegral.integral_same
  have hcs : ∀ y, (g y - g x₀) ^ 2 ≤ F y * W' y := fun y => by
    have hm : ∀ s, Monotone fun y => F y + 2 * s * g y + s ^ 2 * W' y := fun s => by
      have hd : ∀ y, HasDerivAt (fun y => F y + 2 * s * g y + s ^ 2 * W' y)
          (K y + 2 * s * g' y + s ^ 2 * W'' y) y := fun y =>
        ((hF y).add ((hg y).const_mul _)).add ((h2 y).const_mul _)
      exact monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
        rw [(hd y).deriv]; exact h y s
    rcases le_total x₀ y with hy | hy
    · have := discrim_le_zero (a := W' y) (b := 2 * (g y - g x₀)) (c := F y) fun s => by
        have := hm s hy
        simp only [hF0, hx₀] at this
        linarith
      rw [discrim] at this; linarith
    · have := discrim_le_zero (a := -W' y) (b := -2 * (g y - g x₀)) (c := -F y) fun s => by
        have := hm s hy
        simp only [hF0, hx₀] at this
        linarith
      rw [discrim] at this; linarith
  have hWi : Integrable (fun y => (1 + ‖y‖) ^ 2 * Real.exp (-W y)) := by
    refine integrable_weight volume hWc (a := W 0) (A := |W' 0|) (half_pos hα) fun y => ?_
    have hs : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s * y) y s := fun s => by
      simpa using (hasDerivAt_id s).mul_const y
    have h3 := TaylorAux.taylor_one (φ := fun s => W (s * y)) (φ' := fun s => W' (s * y) * y)
      (φ'' := fun s => W'' (s * y) * y * y) (c := α * y ^ 2)
      (fun s => (h1 _).comp s (hs s)) (fun s => ((h2 _).comp s (hs s)).mul_const y)
      fun s => by nlinarith [mul_le_mul_of_nonneg_right (hl (s * y)) (sq_nonneg y)]
    simp only [zero_mul, one_mul] at h3
    have h4 := neg_abs_le (W' 0 * y)
    rw [abs_mul] at h4
    rw [Real.norm_eq_abs, sq_abs]
    linarith
  have lF := lip_of_deriv hF hK hM
  have lW := lip_of_deriv h2 hc (L := |β|) fun y => by
    rw [abs_of_nonneg (hα.le.trans (hl y))]; exact (hu y).trans (le_abs_self β)
  have qFW := lF.quad_mul lW
  have qg : Quad fun y => g y ^ 2 := by
    obtain ⟨A, hA⟩ := qFW.bdd
    refine ⟨by fun_prop, 2 * A + 2 * g x₀ ^ 2, fun y => ?_⟩
    have h3 := (hcs y).trans ((le_abs_self _).trans (hA y))
    have h4 : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg y])
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (g y - 2 * g x₀), mul_le_mul_of_nonneg_left h4 (sq_nonneg (g x₀))]
  have qg1 : Quad g := by
    obtain ⟨A, hA⟩ := qg.bdd
    refine ⟨hgc, A + 1, fun y => ?_⟩
    have h4 : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg y])
    have h5 := hA y
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs] at h5
    nlinarith [sq_nonneg (|g y| - 1)]
  have ig2 := qg.integrable hWc hWi
  have ig := qg1.integrable hWc hWi
  have iFW := qFW.integrable hWc hWi
  have iK := (Quad.of_bdd hK hM).integrable hWc hWi
  have i1 : Integrable fun y => Real.exp (-W y) := by
    simpa using (Lip.const (E := ℝ) 1).quad.integrable hWc hWi
  have ibp : ∫ y, F y * W' y * Real.exp (-W y) = ∫ y, K y * Real.exp (-W y) := by
    have := integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun y => F y * Real.exp (-W y))
      (f' := fun y => K y * Real.exp (-W y) - F y * W' y * Real.exp (-W y))
      (fun y => ((hF y).mul (h1 y).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring))
      (iK.sub iFW) (lF.quad.integrable hWc hWi)
    rw [integral_sub iK iFW] at this
    linarith
  have key : ∫ y, (g y ^ 2 * Real.exp (-W y) - 2 * g x₀ * (g y * Real.exp (-W y)) +
      g x₀ ^ 2 * Real.exp (-W y)) ≤ ∫ y, F y * W' y * Real.exp (-W y) := by
    refine integral_mono ((ig2.sub (ig.const_mul _)).add (i1.const_mul _)) iFW fun y => ?_
    have := mul_le_mul_of_nonneg_right (hcs y) (Real.exp_pos (-W y)).le
    simp only
    linarith
  have e := integral_add (ig2.sub (ig.const_mul (2 * g x₀))) (i1.const_mul (g x₀ ^ 2))
  simp only [Pi.sub_apply] at e
  rw [e, integral_sub ig2 (ig.const_mul _), integral_const_mul, integral_const_mul, ibp] at key
  have hT : 0 ≤ ∫ y, Real.exp (-W y) := integral_nonneg fun y => (Real.exp_pos _).le
  refine ⟨ig2, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right key hT,
    sq_nonneg (g x₀ * (∫ y, Real.exp (-W y)) - ∫ y, g y * Real.exp (-W y))]

end oneDim

section step

/-- The Brascamp–Lieb inequality on `E`, without inverses and without normalization. -/
def BL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] : Prop :=
  ∀ (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) (V' : E → E →L[ℝ] ℝ)
    (V'' : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) (G : E → ℝ) (M : ℝ),
    Pot V V' V'' → Lip f f' → Continuous G → (∀ x, |G x| ≤ M) →
    (∀ x u, 0 ≤ G x + 2 * f' x u + V'' x u u) →
    (∫ x, f x ^ 2 * Real.exp (-V x) ∂μ) * ∫ x, Real.exp (-V x) ∂μ ≤
      (∫ x, f x * Real.exp (-V x) ∂μ) ^ 2 +
        (∫ x, G x * Real.exp (-V x) ∂μ) * ∫ x, Real.exp (-V x) ∂μ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {V : E × ℝ → ℝ} {V' : E × ℝ → E × ℝ →L[ℝ] ℝ} {V'' : E × ℝ → E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ}

theorem dom (h : Pot V V' V'') (R : ℝ) : ∃ b : E → ℝ, Integrable b μ ∧
    ∀ y : ℝ, |y| ≤ R → ∀ x, (1 + ‖(x, y)‖) ^ 2 * Real.exp (-V (x, y)) ≤ b x := by
  obtain ⟨α, hα, hl⟩ := h.quad_lower
  set A := ‖V' 0‖
  refine ⟨fun x => (1 + R) ^ 2 * ((1 + ‖x‖) ^ 2 *
    Real.exp (-(V 0 - A * R - A * ‖x‖ + α * ‖x‖ ^ 2))),
    (integrable_weight μ (by fun_prop) hα fun x => le_rfl).const_mul _, fun y hy x => ?_⟩
  have hR := (abs_nonneg y).trans hy
  have hx := norm_nonneg x
  have h1 : ‖x‖ ≤ ‖(x, y)‖ := le_max_left _ _
  have h2 : ‖(x, y)‖ ≤ ‖x‖ + R :=
    max_le (by change ‖x‖ ≤ _; linarith) (by change |y| ≤ _; linarith)
  beta_reduce
  rw [← mul_assoc, ← mul_pow]
  have h3 : A * ‖(x, y)‖ ≤ A * (‖x‖ + R) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h4 : α * ‖x‖ ^ 2 ≤ α * ‖(x, y)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h1 2) hα.le
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  linarith [hl (x, y)]

/-- Integral of `p e^{-V}` over the first factor. -/
noncomputable def I (V p : E × ℝ → ℝ) (y : ℝ) : ℝ := ∫ x, p (x, y) * Real.exp (-V (x, y)) ∂μ

theorem slice_integrable (h : Pot V V' V'') {p : E × ℝ → ℝ} (hp : Quad p) (y : ℝ) :
    Integrable (fun x => p (x, y) * Real.exp (-V (x, y))) μ := by
  obtain ⟨b, hb, hd⟩ := dom μ h |y|
  obtain ⟨A, hA⟩ := hp.bdd
  have hc := h.continuous
  have hpc := hp.cont
  refine (hb.const_mul |A|).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd y le_rfl x) (abs_nonneg A))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hA _).trans ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)

theorem I_comb (h : Pot V V' V'') {p q w : E × ℝ → ℝ} (hp : Quad p) (hq : Quad q) (hw : Quad w)
    (r t y : ℝ) : I μ V (fun z => p z + r * q z + t * w z) y =
      I μ V p y + r * I μ V q y + t * I μ V w y := by
  have i1 := slice_integrable μ h hp y
  have i2 := (slice_integrable μ h hq y).const_mul r
  have i3 := (slice_integrable μ h hw y).const_mul t
  simp only [I]
  have e := integral_add (i1.add i2) i3
  simp only [Pi.add_apply] at e
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← e]
  exact integral_congr_ae (.of_forall fun x => by ring)

theorem I_continuous (h : Pot V V' V'') {p : E × ℝ → ℝ} (hp : Quad p) :
    Continuous (I μ V p) := by
  obtain ⟨A, hA⟩ := hp.bdd
  have hc := h.continuous
  have hpc := hp.cont
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨b, hb, hd⟩ := dom μ h (|y₀| + 1)
  refine continuousAt_of_dominated (bound := fun x => |A| * b x)
    (.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop)) ?_ (hb.const_mul _)
    (.of_forall fun x => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
  refine .of_forall fun x => ?_
  have hy' : |y| ≤ |y₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hy
    linarith [abs_sub_abs_le_abs_sub y y₀]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd y hy' x) (abs_nonneg A))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hA _).trans ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)

theorem Lip.apply_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    {f' : F → F →L[ℝ] ℝ} (h : Lip f f') (w : F) :
    Continuous (fun x => f' x w) ∧ ∃ L, ∀ x, |f' x w| ≤ L := by
  obtain ⟨L, hL⟩ := h.bdd
  exact ⟨h.cont.clm_apply continuous_const, L * ‖w‖, fun x => (f' x).le_of_opNorm_le (hL x) w⟩

theorem I_deriv (h : Pot V V' V'') {p : E × ℝ → ℝ} {p' : E × ℝ → E × ℝ →L[ℝ] ℝ} (hp : Lip p p')
    (y : ℝ) : HasDerivAt (I μ V p)
      (I μ V (fun z => p' z (0, 1) + (-1) * (p z * V' z (0, 1))) y) y := by
  obtain ⟨hc', L, hL⟩ := hp.apply_bdd (0, 1)
  have hq : Quad fun z => p' z (0, 1) + (-1) * (p z * V' z (0, 1)) :=
    (Quad.of_bdd hc' hL).add ((hp.quad_mul (h.lip (0, 1))).const_mul (-1))
  obtain ⟨A, hA⟩ := hq.bdd
  have hc := h.continuous
  have hpc := hp.continuous
  have hqc := hq.cont
  obtain ⟨b, hb, hd⟩ := dom μ h (|y| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => |A| * b x)
    (F := fun y x => p (x, y) * Real.exp (-V (x, y)))
    (F' := fun y x => (p' (x, y) (0, 1) + (-1) * (p (x, y) * V' (x, y) (0, 1))) *
      Real.exp (-V (x, y))) (Metric.ball_mem_nhds y one_pos)
    (.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (slice_integrable μ h hp.quad y)
    (slice_integrable μ h hq y).aestronglyMeasurable
    (.of_forall fun x t ht => ?_) (hb.const_mul _) (.of_forall fun x t _ => ?_)).2
  · have ht' : |t| ≤ |y| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t y]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd t ht' x) (abs_nonneg A))
    rw [← mul_assoc |A|]
    refine mul_le_mul_of_nonneg_right ((hA (x, t)).trans ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  · have hl : HasDerivAt (fun t : ℝ => (x, t)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h1 := (hp.d (x, t)).comp_hasDerivAt t hl
    have h2 := (h.d1 (x, t)).comp_hasDerivAt t hl
    exact (h1.mul h2.neg.exp).congr_deriv (by simp only [Function.comp, Pi.neg_apply]; ring)

theorem cs (h : Pot V V' V'') {p : E × ℝ → ℝ} {p' : E × ℝ → E × ℝ →L[ℝ] ℝ} (hp : Lip p p')
    (y : ℝ) : I μ V p y ^ 2 ≤ I μ V (fun z => p z * p z) y * I μ V (fun _ => 1) y := by
  have h1 : ∀ t : ℝ, 0 ≤ I μ V (fun _ => 1) y * (t * t) + (-2 * I μ V p y) * t +
      I μ V (fun z => p z * p z) y := fun t => by
    have h2 := I_comb μ h (hp.quad_mul hp) hp.quad (Lip.const 1).quad (-2 * t) (t ^ 2) y
    have h3 : 0 ≤ I μ V (fun z => p z * p z + -2 * t * p z + t ^ 2 * 1) y :=
      integral_nonneg fun x => mul_nonneg
        (by nlinarith [sq_nonneg (p (x, y) - t)]) (Real.exp_pos _).le
    linarith
  have := discrim_le_zero h1
  rw [discrim] at this
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inequality on the slices `E × {y}`. -/
theorem cond (hB : BL E) (h : Pot V V' V'') {k : E × ℝ → ℝ} {k' : E × ℝ → E × ℝ →L[ℝ] ℝ}
    (hk : Lip k k') {H : E × ℝ → ℝ} (hH : Continuous H) {M : ℝ} (hM : ∀ z, |H z| ≤ M) (y : ℝ)
    (hp : ∀ x u, 0 ≤ H (x, y) + 2 * k' (x, y) (u, 0) + V'' (x, y) (u, 0) (u, 0)) :
    I μ V (fun z => k z * k z) y * I μ V (fun _ => 1) y ≤
      I μ V k y ^ 2 + I μ V H y * I μ V (fun _ => 1) y := by
  have e : ∀ x : E, ContinuousLinearMap.inl ℝ E ℝ x + ((0 : E), y) = (x, y) := fun x => by simp
  have h1 := h.comp (ContinuousLinearMap.inl ℝ E ℝ) (0, y) one_pos fun u => by simp
  have h2 := hk.comp (ContinuousLinearMap.inl ℝ E ℝ) (0, y)
  have := hB μ _ _ _ _ _ (fun x => H (x, y)) M h1 h2 (by fun_prop) (fun x => hM _) fun x u => by
    simpa [e] using hp x u
  simp only [e] at this
  simpa only [I, one_mul, sq] using this

end step

section induction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem fubini (μ : Measure E) [μ.IsAddHaarMeasure] {V : E × ℝ → ℝ}
    {V' : E × ℝ → E × ℝ →L[ℝ] ℝ} {V'' : E × ℝ → E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ} (h : Pot V V' V'')
    {p : E × ℝ → ℝ} (hp : Quad p) : Integrable (I μ V p) ∧
      ∫ z, p z * Real.exp (-V z) ∂μ.prod volume = ∫ y, I μ V p y := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hi := h.integrable (μ.prod volume) hp
  exact ⟨hi.integral_prod_right, integral_prod_symm _ hi⟩

/-- The induction step for the product measure. -/
theorem step_prod (hB : BL E) (μ : Measure E) [μ.IsAddHaarMeasure] {V : E × ℝ → ℝ}
    {V' : E × ℝ → E × ℝ →L[ℝ] ℝ} {V'' : E × ℝ → E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ} {f : E × ℝ → ℝ}
    {f' : E × ℝ → E × ℝ →L[ℝ] ℝ} {G : E × ℝ → ℝ} {M : ℝ} (h : Pot V V' V'') (hf : Lip f f')
    (hG : Continuous G) (hM : ∀ x, |G x| ≤ M)
    (hp : ∀ x u, 0 ≤ G x + 2 * f' x u + V'' x u u) :
    (∫ x, f x ^ 2 * Real.exp (-V x) ∂μ.prod volume) * ∫ x, Real.exp (-V x) ∂μ.prod volume ≤
      (∫ x, f x * Real.exp (-V x) ∂μ.prod volume) ^ 2 +
        (∫ x, G x * Real.exp (-V x) ∂μ.prod volume) *
          ∫ x, Real.exp (-V x) ∂μ.prod volume := by
  have ld := h.lip (0, 1)
  obtain ⟨cf, Lf, bf⟩ := hf.apply_bdd (0, 1)
  obtain ⟨cd, Ld, bd⟩ := ld.apply_bdd (0, 1)
  simp only [ContinuousLinearMap.flip_apply] at cd bd
  have q1 : Quad fun _ : E × ℝ => (1 : ℝ) := (Lip.const 1).quad
  have qG := Quad.of_bdd hG hM
  have qf := Quad.of_bdd cf bf
  have qd := Quad.of_bdd cd bd
  obtain ⟨α, hα, hl⟩ := h.lower
  -- the slice integrals
  set Z := I μ V fun _ => 1 with hZ
  set a := I μ V fun z => V' z (0, 1) with ha
  set b := I μ V f with hb
  set c := I μ V fun z => f z * f z with hc
  set r := I μ V fun z => f z * V' z (0, 1) with hr
  set e := I μ V fun z => V' z (0, 1) * V' z (0, 1) with he
  set m := I μ V fun z => f' z (0, 1) with hm
  set k := I μ V fun z => V'' z (0, 1) (0, 1) with hk
  set q := I μ V G with hq
  have cZ : Continuous Z := I_continuous μ h q1
  have ca : Continuous a := I_continuous μ h ld.quad
  have cb : Continuous b := I_continuous μ h hf.quad
  have cc : Continuous c := I_continuous μ h (hf.quad_mul hf)
  have ce : Continuous e := I_continuous μ h (ld.quad_mul ld)
  have ck : Continuous k := I_continuous μ h qd
  have cq : Continuous q := I_continuous μ h qG
  have hZ0 : ∀ y, 0 < Z y := fun y => by
    have hi := slice_integrable μ h q1 y
    simp only [one_mul] at hi
    simpa only [hZ, I, one_mul] using integral_exp_pos hi
  -- derivatives in `y`
  have dZ : ∀ y, HasDerivAt Z (-a y) y := fun y => by
    refine (I_deriv μ h (Lip.const 1) y).congr_deriv ?_
    simp only [ha, I, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by simp)
  have da : ∀ y, HasDerivAt a (k y - e y) y := fun y => by
    refine (I_deriv μ h ld y).congr_deriv ?_
    have := I_comb μ h qd (ld.quad_mul ld) q1 (-1) 0 y
    simp only [zero_mul, add_zero] at this
    exact this.trans (by ring)
  have db : ∀ y, HasDerivAt b (m y - r y) y := fun y => by
    refine (I_deriv μ h hf y).congr_deriv ?_
    have := I_comb μ h qf (hf.quad_mul ld) q1 (-1) 0 y
    simp only [zero_mul, add_zero] at this
    exact this.trans (by ring)
  -- the inductive hypothesis on slices
  have core : ∀ y s, (c y - 2 * s * r y + s ^ 2 * e y) * Z y ≤
      (b y - s * a y) ^ 2 + (q y - 2 * s * m y + s ^ 2 * k y) * Z y := fun y s => by
    have h1 := cond μ hB h (hf.sub_mul ld s) (H := fun z => G z + (-2 * s) * f' z (0, 1) +
      s ^ 2 * V'' z (0, 1) (0, 1)) (by fun_prop) (M := M + |-2 * s| * Lf + |s ^ 2| * Ld)
      (fun z => by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (hM z) ?_)) ?_) <;> rw [abs_mul]
        · exact mul_le_mul_of_nonneg_left (bf z) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (bd z) (abs_nonneg _)) y fun x u => by
        have h2 := hp (x, y) (u, -s)
        have h3 : ((u, -s) : E × ℝ) = (u, 0) - s • ((0 : E), (1 : ℝ)) := by simp
        rw [h3] at h2
        simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
          ContinuousLinearMap.flip_apply, h.symm (x, y) (0, 1) (u, 0)] at h2 ⊢
        linarith
    have h4 := I_comb μ h (hf.quad_mul hf) (hf.quad_mul ld) (ld.quad_mul ld) (-2 * s) (s ^ 2) y
    have h5 := I_comb μ h qG qf qd (-2 * s) (s ^ 2) y
    have h6 := I_comb μ h hf.quad ld.quad q1 (-s) 0 y
    have h7 : (fun z => (f z - s * V' z (0, 1)) * (f z - s * V' z (0, 1))) = fun z =>
        f z * f z + -2 * s * (f z * V' z (0, 1)) + s ^ 2 * (V' z (0, 1) * V' z (0, 1)) :=
      funext fun z => by ring
    have h8 : (fun z => f z - s * V' z (0, 1)) = fun z => f z + -s * V' z (0, 1) + 0 * 1 :=
      funext fun z => by ring
    rw [h7, h4, h5, h8, h6] at h1
    linarith
  have low : ∀ y, e y * Z y ≤ a y ^ 2 + (k y - α * Z y) * Z y := fun y => by
    have h1 := cond μ hB h ld (H := fun z => V'' z (0, 1) (0, 1) + (-α) * 1) (by fun_prop)
      (M := Ld + |-α * 1|) (fun z => (abs_add_le _ _).trans (add_le_add_left (bd z) _)) y
      fun x u => by
        have h2 := hl (x, y) (u, 1)
        have h3 : ((u, 1) : E × ℝ) = (u, 0) + ((0 : E), (1 : ℝ)) := by simp
        have h4 : 1 ≤ ‖((u, 1) : E × ℝ)‖ ^ 2 :=
          one_le_pow₀ (le_max_of_le_right (by simp))
        have h5 := h2.trans' (mul_le_mul_of_nonneg_left h4 hα.le)
        rw [h3] at h5
        simp only [map_add, _root_.add_apply, h.symm (x, y) (0, 1) (u, 0),
          ContinuousLinearMap.flip_apply] at h5 ⊢
        linarith
    have h2 := I_comb μ h qd q1 q1 (-α) 0 y
    simp only [zero_mul, add_zero] at h2
    rw [h2] at h1
    linarith
  have csa : ∀ y, a y ^ 2 ≤ e y * Z y := cs μ h ld
  have csb : ∀ y, b y ^ 2 ≤ c y * Z y := cs μ h hf
  have mono : ∀ {p : E × ℝ → ℝ} {B : ℝ}, Quad p → (∀ z, p z ≤ B) → ∀ y, I μ V p y ≤ B * Z y :=
    fun {p B} hq hB y => by
      rw [hZ, I, I, ← integral_const_mul]
      refine integral_mono (slice_integrable μ h hq y)
        ((slice_integrable μ h q1 y).const_mul B) fun x => ?_
      simp only [one_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  have uk := mono qd fun z => (le_abs_self _).trans (bd z)
  have uq := mono qG fun z => (le_abs_self _).trans (hM z)
  -- the marginal potential `W = -log Z` and the conditional mean `g = b / Z`
  have quo : ∀ y s, (q y * Z y - c y * Z y + b y ^ 2) / Z y ^ 2 +
      2 * s * (((m y - r y) * Z y + b y * a y) / Z y ^ 2) +
      s ^ 2 * (((k y - e y) * Z y + a y ^ 2) / Z y ^ 2) =
      (q y * Z y - c y * Z y + b y ^ 2 + 2 * s * ((m y - r y) * Z y + b y * a y) +
        s ^ 2 * ((k y - e y) * Z y + a y ^ 2)) / Z y ^ 2 := fun y s => by ring
  obtain ⟨i1, h1⟩ := one_dim (W := fun y => -Real.log (Z y)) (W' := fun y => a y / Z y)
    (W'' := fun y => ((k y - e y) * Z y + a y ^ 2) / Z y ^ 2) (g := fun y => b y / Z y)
    (g' := fun y => ((m y - r y) * Z y + b y * a y) / Z y ^ 2)
    (K := fun y => (q y * Z y - c y * Z y + b y ^ 2) / Z y ^ 2) (β := Ld) (M := M) hα
    (fun y => ((dZ y).log (hZ0 y).ne').neg.congr_deriv (by ring))
    (fun y => ((da y).div (dZ y) (hZ0 y).ne').congr_deriv (by ring))
    (((ck.sub ce).mul cZ |>.add (ca.pow 2)).div (cZ.pow 2) fun y => (pow_pos (hZ0 y) 2).ne')
    (fun y => by rw [le_div_iff₀ (pow_pos (hZ0 y) 2)]; linarith [low y])
    (fun y => by
      rw [div_le_iff₀ (pow_pos (hZ0 y) 2)]
      linarith [csa y, mul_le_mul_of_nonneg_right (uk y) (hZ0 y).le])
    (fun y => ((db y).div (dZ y) (hZ0 y).ne').congr_deriv (by ring))
    (((cq.mul cZ).sub (cc.mul cZ) |>.add (cb.pow 2)).div (cZ.pow 2)
      fun y => (pow_pos (hZ0 y) 2).ne')
    (fun y => by
      rw [abs_of_nonneg (div_nonneg (by linarith [core y 0]) (sq_nonneg _)),
        div_le_iff₀ (pow_pos (hZ0 y) 2)]
      linarith [csb y, mul_le_mul_of_nonneg_right (uq y) (hZ0 y).le])
    (fun y s => by
      rw [quo]
      exact div_nonneg (by linarith [core y (-s)]) (sq_nonneg _))
  have ez : ∀ y, Real.exp (- -Real.log (Z y)) = Z y := fun y => by
    rw [neg_neg, Real.exp_log (hZ0 y)]
  simp only [ez] at i1 h1
  have e1 : ∀ y, b y / Z y * Z y = b y := fun y => div_mul_cancel₀ _ (hZ0 y).ne'
  have e2 : ∀ y, (q y * Z y - c y * Z y + b y ^ 2) / Z y ^ 2 * Z y =
      q y - c y + (b y / Z y) ^ 2 * Z y := fun y => by
    have := (hZ0 y).ne'
    field_simp
  obtain ⟨iq, fq⟩ := fubini μ h qG
  obtain ⟨ic, fc⟩ := fubini μ h (hf.quad_mul hf)
  have fb := (fubini μ h hf.quad).2
  have fZ := (fubini μ h q1).2
  simp only [e1, e2] at h1
  have e3 := integral_add (iq.sub ic) i1
  simp only [Pi.sub_apply] at e3
  rw [e3, integral_sub iq ic, ← fq, ← fc, ← fb, ← fZ] at h1
  simp only [one_mul, ← sq] at h1
  linarith

/-- The induction step. -/
theorem step (hB : BL E) : BL (E × ℝ) := by
  intro ν _ V V' V'' f f' G M h hf hG hM hp
  have : ProperSpace E := FiniteDimensional.proper_real E
  have := step_prod hB (Measure.addHaar : Measure E) h hf hG hM hp
  rw [Measure.isAddLeftInvariant_eq_smul ν ((Measure.addHaar : Measure E).prod volume)]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  generalize ((ν.addHaarScalarFactor ((Measure.addHaar : Measure E).prod volume) : NNReal) : ℝ) = s
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg s)]

omit [FiniteDimensional ℝ E] in
/-- Invariance under linear changes of coordinates. -/
theorem BL.equiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] (hB : BL E) (e : E ≃L[ℝ] F) : BL F := by
  intro ν _ V V' V'' f f' G M h hf hG hM hp
  have hi : ∀ φ : F → ℝ, ∫ x, φ x ∂ν = ∫ x, φ (e x) ∂ν.map e.symm := fun φ => by
    have := e.symm.toHomeomorph.measurableEmbedding.integral_map (μ := ν) fun x => φ (e x)
    simpa using this.symm
  have hm : ∀ u, (‖(e.symm : F →L[ℝ] E)‖ + 1)⁻¹ * ‖u‖ ≤ ‖(e : E →L[ℝ] F) u‖ := fun u => by
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 := (e.symm : F →L[ℝ] E).le_opNorm (e u)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1 ⊢
    linarith [norm_nonneg (e u)]
  have := hB (ν.map e.symm) _ _ _ _ _ (fun x => G (e x)) M
    (h.comp (e : E →L[ℝ] F) 0 (by positivity) hm) (hf.comp (e : E →L[ℝ] F) 0) (by fun_prop)
    (fun x => hM _) fun x u => by simpa using hp (e x) (e u)
  simp only [ContinuousLinearEquiv.coe_coe, add_zero] at this
  rw [hi, hi, hi, hi]
  exact this

theorem BL.pi (n : ℕ) : BL (Fin n → ℝ) := by
  induction n with
  | zero =>
    intro μ _ V V' V'' f f' G M h hf hG hM hp
    have hG0 : 0 ≤ G 0 := by simpa only [map_zero, mul_zero, add_zero] using hp 0 0
    have e : ∀ φ : (Fin 0 → ℝ) → ℝ, ∫ x, φ x ∂μ = μ.real Set.univ * φ 0 := fun φ => by
      rw [show φ = fun _ => φ 0 from funext fun x => congrArg φ (Subsingleton.elim x 0)]
      simp
    simp only [e]
    linarith [mul_nonneg (mul_nonneg hG0 (sq_nonneg (μ.real Set.univ)))
      (sq_nonneg (Real.exp (-V 0)))]
  | succ n ih =>
    exact (step ih).equiv (ContinuousLinearEquiv.ofFinrankEq (by simp))

end induction

section euclidean

open scoped Matrix MatrixOrder

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

theorem BL.vec (d : ℕ) : BL (Vec d) :=
  (BL.pi d).equiv (EuclideanSpace.equiv (Fin d) ℝ).symm

theorem pot_of (h : Normalized V α β) : Pot V (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V)) := by
  have h1 := TaylorAux.contDiff_fderiv h
  exact ⟨fun x => (h.contDiff.differentiable two_ne_zero x).hasFDerivAt,
    fun x => (h1.differentiable one_ne_zero x).hasFDerivAt, h1.continuous_fderiv one_ne_zero,
    TaylorAux.symm h, ⟨α, h.pos, TaylorAux.quad_lower h⟩, β, fun x =>
      ContinuousLinearMap.opNorm_le_bound₂ _ (TaylorAux.beta_nonneg h) (TaylorAux.bilin_bound h x)⟩

/-- Expectations under the target are weighted Lebesgue integrals. -/
theorem integral_target (h : Normalized V α β) (φ : Vec d → ℝ) : ∫ θ, φ θ ∂target V =
    (∫ θ, φ θ * Real.exp (-V θ)) / ∫ θ, Real.exp (-V θ) := by
  have hc := h.contDiff.continuous
  have hZ : 0 ≤ ∫ θ, Real.exp (-V θ) := integral_nonneg fun x => (Real.exp_pos _).le
  rw [target, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem integrable_target (h : Normalized V α β) {φ : Vec d → ℝ} (hφ : Quad φ) :
    Integrable φ (target V) := by
  have hc := h.contDiff.continuous
  have hZ : 0 ≤ ∫ θ, Real.exp (-V θ) := integral_nonneg fun x => (Real.exp_pos _).le
  rw [target, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (((pot_of h).integrable volume hφ).div_const (∫ θ, Real.exp (-V θ))).congr
    (.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem hess_posDef (h : Normalized V α β) (θ : Vec d) : (hess V θ).PosDef := by
  have := (CovarianceAux.smul_one_posDef h.pos).add_posSemidef (Matrix.le_iff.1 (h.bounds θ).1)
  simpa using this

theorem hess_continuous (h : Normalized V α β) : Continuous (hess V) :=
  continuous_matrix fun i j => h.hess_entry_continuous i j

theorem hess_inv_continuous (h : Normalized V α β) : Continuous fun θ => (hess V θ)⁻¹ := by
  have hc := hess_continuous h
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hc.matrix_det.inv₀ fun θ => (hess_posDef h θ).det_pos.ne').smul hc.matrix_adjugate

theorem quad_complete {H : Mat d} (hH : H.PosDef) (g u : Vec d) :
    0 ≤ inner ℝ g (act H⁻¹ g) + 2 * inner ℝ g u + inner ℝ u (act H u) := by
  have hs : Hᵀ = H := posDef_isSymm hH
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hH.isUnit
  have h1 := (SpectralAux.posSemidef_iff_inner hs).1 hH.posSemidef (u + act H⁻¹ g)
  have h2 : act H (act H⁻¹ g) = g := AffineAux.act_act_inv hd g
  have h3 : inner ℝ (act H⁻¹ g) (act H u) = inner ℝ g u := by
    rw [AffineAux.inner_act, hs, h2]
  rw [AffineAux.act_add, h2, inner_add_left, inner_add_right, inner_add_right, h3,
    real_inner_comm g u, real_inner_comm g (act H⁻¹ g)] at h1
  linarith

theorem inner_act_inv_le {H : Mat d} (hH : H.PosDef) {α : ℝ} (hα : 0 < α)
    (h : α • (1 : Mat d) ≤ H) (g : Vec d) :
    0 ≤ inner ℝ g (act H⁻¹ g) ∧ inner ℝ g (act H⁻¹ g) ≤ α⁻¹ * ‖g‖ ^ 2 := by
  have h1 : H⁻¹ ≤ α⁻¹ • (1 : Mat d) := CovarianceAux.inv_le (inv_pos.2 hα) (by rwa [inv_inv])
  have h2 := (SpectralAux.posSemidef_iff_inner (SpectralAux.transpose_eq
    (Matrix.le_iff.1 h1))).1 (Matrix.le_iff.1 h1) g
  rw [SpectralAux.inner_act_smul_sub] at h2
  exact ⟨(SpectralAux.posSemidef_iff_inner (posDef_isSymm hH.inv)).1 hH.inv.posSemidef g,
    by linarith⟩

theorem act_continuous {X : Type*} [TopologicalSpace X] {A : X → Mat d} {v : X → Vec d}
    (hA : Continuous A) (hv : Continuous v) : Continuous fun x => act (A x) (v x) := by
  have e : (fun x => act (A x) (v x)) = fun x => WithLp.toLp 2 fun i => ∑ j, A x i j * v x j := by
    ext x i; exact AffineAux.act_apply _ _ i
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (hA.matrix_elem i j).mul (by fun_prop))

/-- The Brascamp–Lieb weight is continuous and bounded. -/
theorem weight_quad (h : Normalized V α β) {g : Vec d → Vec d} (hg : Continuous g) {L : ℝ}
    (hL : ∀ θ, ‖g θ‖ ≤ L) : Continuous (fun θ => inner ℝ (g θ) (act (hess V θ)⁻¹ (g θ))) ∧
      ∀ θ, |inner ℝ (g θ) (act (hess V θ)⁻¹ (g θ))| ≤ α⁻¹ * L ^ 2 := by
  refine ⟨hg.inner (act_continuous (hess_inv_continuous h) hg), fun θ => ?_⟩
  obtain ⟨h1, h2⟩ := inner_act_inv_le (hess_posDef h θ) h.pos (h.bounds θ).1 (g θ)
  rw [abs_of_nonneg h1]
  exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL θ) 2)
    (inv_pos.2 h.pos).le)

end euclidean

end BrascampLiebAux

open BrascampLiebAux

/-- The Brascamp–Lieb inequality under Assumption 2.1, for `C¹` functions with bounded gradient:
`Var_π(f) ≤ E_π⟨∇f, (∇²V)⁻¹ ∇f⟩`. -/
theorem brascamp_lieb {d : ℕ} {V : Vec d → ℝ} (hV : UniformCurvature V) {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : ∀ θ, ‖fderiv ℝ f θ‖ ≤ L) :
    ∫ θ, (f θ - ∫ x, f x ∂target V) ^ 2 ∂target V ≤
      ∫ θ, inner ℝ (gradient f θ) (act (hess V θ)⁻¹ (gradient f θ)) ∂target V := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hP := pot_of h
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  have lf : Lip f (fderiv ℝ f) :=
    ⟨fun x => (hf.differentiable one_ne_zero x).hasFDerivAt, hf.continuous_fderiv one_ne_zero,
      L, hL⟩
  have cg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Vec d)).symm.continuous.comp lf.cont
  have bg : ∀ θ, ‖gradient f θ‖ ≤ L := fun θ => by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact hL θ
  obtain ⟨cG, bG⟩ := weight_quad h cg bg
  have key := BL.vec d volume _ _ _ _ _ _ _ hP lf cG bG fun θ u => by
    have := quad_complete (hess_posDef h θ) (gradient f θ) u
    rwa [TaylorAux.gradient_inner f θ u, show inner ℝ u (act (hess V θ) u) =
      fderiv ℝ (fderiv ℝ V) θ u u by
        rw [TaylorAux.hess_quad, act, Matrix.inner_toEuclideanCLM]] at this
  have hZ : 0 < ∫ θ, Real.exp (-V θ) := integral_exp_pos (KLAux.integrable_exp_neg h)
  have i2 := integrable_target h (lf.quad_mul lf)
  have i1 := integrable_target h lf.quad
  simp only [← sq] at i2
  have e : ∫ θ, (f θ - ∫ x, f x ∂target V) ^ 2 ∂target V =
      ∫ θ, f θ ^ 2 ∂target V - (∫ θ, f θ ∂target V) ^ 2 := by
    set m := ∫ θ, f θ ∂target V with hm
    have e1 : ∀ θ, (f θ - m) ^ 2 = f θ ^ 2 - 2 * m * f θ + m ^ 2 := fun θ => by ring
    simp only [e1]
    have e2 := integral_add (i2.sub (i1.const_mul (2 * m))) (integrable_const (m ^ 2))
    simp only [Pi.sub_apply] at e2
    rw [e2, integral_sub i2 (i1.const_mul _), integral_const_mul, ← hm]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [e, integral_target h, integral_target h f, integral_target h fun θ => inner ℝ _ _]
  rw [div_pow, sub_le_iff_le_add, div_add_div _ _ hZ.ne' (pow_pos hZ 2).ne',
    div_le_div_iff₀ hZ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg (∫ θ, Real.exp (-V θ)))]

end FisherRaoGVI
