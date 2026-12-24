module

public import FisherRaoGVI.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic

/-! # Pointwise consequences of uniform curvature -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

namespace TaylorAux

theorem gradient_inner (V : Vec d → ℝ) (x u : Vec d) :
    inner ℝ (gradient V x) u = fderiv ℝ V x u := by
  simp only [gradient, InnerProductSpace.toDual_symm_apply]

theorem gradient_entry (V : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    gradient V x i = fderiv ℝ V x (EuclideanSpace.single i 1) := by
  rw [← gradient_inner, EuclideanSpace.inner_single_right]
  simp

theorem sum_single (v : Vec d) : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

theorem hess_bilin (V : Vec d → ℝ) (θ v w : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ v w = ∑ i, v i * ∑ j, hess V θ i j * w j := by
  conv_lhs => rw [← sum_single v, ← sum_single w]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, hess, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hess_quad (V : Vec d → ℝ) (θ v : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ v v = v.ofLp ⬝ᵥ hess V θ *ᵥ v.ofLp := by
  rw [hess_bilin]; rfl

theorem dot_self (v : Vec d) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

theorem taylor_one {φ φ' φ'' : ℝ → ℝ} {c : ℝ} (h1 : ∀ s, HasDerivAt φ (φ' s) s)
    (h2 : ∀ s, HasDerivAt φ' (φ'' s) s) (hc : ∀ s, c ≤ φ'' s) :
    φ 0 + φ' 0 + c / 2 ≤ φ 1 := by
  have g1 : ∀ s, HasDerivAt (fun s => φ s - c / 2 * s ^ 2) (φ' s - c * s) s := fun s => by
    have := (h1 s).sub (((hasDerivAt_id s).pow 2).const_mul (c / 2))
    refine this.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have g2 : ∀ s, HasDerivAt (fun s => φ' s - c * s) (φ'' s - c) s := fun s => by
    exact ((h2 s).sub ((hasDerivAt_id s).const_mul c)).congr_deriv (by rw [mul_one])
  have hm : Monotone fun s => φ' s - c * s :=
    monotone_of_deriv_nonneg (fun s => (g2 s).differentiableAt)
      fun s => by rw [(g2 s).deriv]; linarith [hc s]
  have hconv : ConvexOn ℝ Set.univ fun s => φ s - c / 2 * s ^ 2 := by
    refine Monotone.convexOn_univ_of_deriv (fun s => (g1 s).differentiableAt) ?_
    rwa [show deriv (fun s => φ s - c / 2 * s ^ 2) = fun s => φ' s - c * s from
      funext fun s => (g1 s).deriv]
  have := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos (g1 0)
  simp [slope_def_field] at this
  linarith

end TaylorAux

/-- Uniform curvature in normalized coordinates, with named constants. -/
structure Normalized (V : Vec d → ℝ) (α β : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 V
  pos : 0 < α
  le : α ≤ β
  bounds : ∀ θ, α • (1 : Mat d) ≤ hess V θ ∧ hess V θ ≤ β • (1 : Mat d)

namespace TaylorAux

theorem symm (h : Normalized V α β) (θ v w : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ v w = fderiv ℝ (fderiv ℝ V) θ w v :=
  (h.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem contDiff_fderiv (h : Normalized V α β) : ContDiff ℝ 1 (fderiv ℝ V) :=
  h.contDiff.fderiv_right (by norm_num)

theorem quad_lower (h : Normalized V α β) (θ v : Vec d) :
    α * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) θ v v := by
  have := (Matrix.le_iff.1 (h.bounds θ).1).dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self, ← hess_quad] at this
  linarith

theorem quad_upper (h : Normalized V α β) (θ v : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ v v ≤ β * ‖v‖ ^ 2 := by
  have := (Matrix.le_iff.1 (h.bounds θ).2).dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self, ← hess_quad] at this
  linarith

theorem beta_nonneg (h : Normalized V α β) : 0 ≤ β := h.pos.le.trans h.le

theorem bilin_bound (h : Normalized V α β) (θ v w : Vec d) :
    |fderiv ℝ (fderiv ℝ V) θ v w| ≤ β * ‖v‖ * ‖w‖ := by
  have hβ := beta_nonneg h
  have h0 : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ V) θ v v := fun v =>
    (mul_nonneg h.pos.le (sq_nonneg _)).trans (quad_lower h θ v)
  have hd := discrim_le_zero (a := fderiv ℝ (fderiv ℝ V) θ w w)
    (b := 2 * fderiv ℝ (fderiv ℝ V) θ v w) (c := fderiv ℝ (fderiv ℝ V) θ v v) fun t => by
      have := h0 (v + t • w)
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, symm h θ w v] at this
      linarith
  rw [discrim] at hd
  have hp := mul_le_mul (quad_upper h θ v) (quad_upper h θ w) (h0 w) (by positivity)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith

theorem line_hasDerivAt (h : Normalized V α β) (x w : Vec d) (s : ℝ) :
    HasDerivAt (fun s : ℝ => V (x + s • w)) (fderiv ℝ V (x + s • w) w) s := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  exact ((h.contDiff.differentiable two_ne_zero _).hasFDerivAt).comp_hasDerivAt s hl

theorem line_hasDerivAt_two (h : Normalized V α β) (x w : Vec d) (s : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ V (x + s • w) w)
      (fderiv ℝ (fderiv ℝ V) (x + s • w) w w) s := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  have := (((contDiff_fderiv h).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hl
  simpa using this.clm_apply (hasDerivAt_const s w)

end TaylorAux

open TaylorAux

namespace Normalized

theorem hess_isSymm (h : Normalized V α β) (θ : Vec d) : (hess V θ).IsSymm := by
  ext i j
  exact symm h θ _ _

theorem hess_entry_continuous (h : Normalized V α β) (i j : Fin d) :
    Continuous fun θ => hess V θ i j := by
  have := (contDiff_fderiv h).continuous_fderiv one_ne_zero
  exact (this.clm_apply continuous_const).clm_apply continuous_const

theorem hess_entry_bound (h : Normalized V α β) (θ : Vec d) (i j : Fin d) :
    |hess V θ i j| ≤ β := by
  have := bilin_bound h θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [hess] using this

/-- Each gradient entry is `C¹` and its derivative is a row of the Hessian. -/
theorem gradient_entry_hasFDerivAt (h : Normalized V α β) (θ v : Vec d) (i : Fin d) :
    ∃ L : Vec d →L[ℝ] ℝ, HasFDerivAt (fun x => gradient V x i) L θ ∧
      L v = ∑ j, hess V θ i j * v j := by
  refine ⟨(fderiv ℝ (fderiv ℝ V) θ).flip (EuclideanSpace.single i 1), ?_, ?_⟩
  · simp only [gradient_entry]
    have := ((contDiff_fderiv h).differentiable one_ne_zero θ).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) θ)
    simpa using this
  · rw [ContinuousLinearMap.flip_apply, symm h, hess_bilin]
    simp

theorem gradient_entry_contDiff (h : Normalized V α β) (i : Fin d) :
    ContDiff ℝ 1 fun x => gradient V x i := by
  simp only [gradient_entry]
  exact (contDiff_fderiv h).clm_apply contDiff_const

theorem gradient_lipschitz (h : Normalized V α β) :
    LipschitzWith (Real.toNNReal β) (gradient V) := by
  have hL : LipschitzWith (Real.toNNReal β) (fderiv ℝ V) := by
    refine lipschitzWith_of_nnnorm_fderiv_le ((contDiff_fderiv h).differentiable one_ne_zero)
      fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (beta_nonneg h)]
    exact ContinuousLinearMap.opNorm_le_bound₂ _ (beta_nonneg h) fun v w => bilin_bound h x v w
  have := (InnerProductSpace.toDual ℝ (Vec d)).symm.lipschitz.comp hL
  rwa [one_mul] at this

theorem taylor_lower (h : Normalized V α β) (x y : Vec d) :
    V x + inner ℝ (gradient V x) (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ V y := by
  have := taylor_one (line_hasDerivAt h x (y - x)) (line_hasDerivAt_two h x (y - x))
    fun s => quad_lower h _ _
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at this
  rw [gradient_inner]
  linarith

theorem taylor_upper (h : Normalized V α β) (x y : Vec d) :
    V y ≤ V x + inner ℝ (gradient V x) (y - x) + β / 2 * ‖y - x‖ ^ 2 := by
  have := taylor_one (fun s => (line_hasDerivAt h x (y - x) s).neg)
    (fun s => (line_hasDerivAt_two h x (y - x) s).neg)
    fun s => neg_le_neg (quad_upper h _ _)
  simp only [Pi.neg_apply, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  rw [gradient_inner]
  linarith

end Normalized

end FisherRaoGVI
