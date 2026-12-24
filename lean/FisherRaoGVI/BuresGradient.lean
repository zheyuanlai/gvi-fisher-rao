module

public import FisherRaoGVI.Objective
public import FisherRaoGVI.BuresWasserstein
public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.RemarkSupplement
public import FisherRaoGVI.RetractionGeometry
public import FisherRaoGVI.Sampling
public import Mathlib.Tactic

/-! # Remark 6.2: the Bures–Wasserstein metric and its gradient flow

The metric on `ℝᵈ × Sym(d)` induced by the 2-Wasserstein distance on Gaussians, the gradient of the
objective in this metric, and the comparison of the two linearized gradient flows. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Topology

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- The symmetric solution `S` of the Lyapunov equation `S C + C S = U`
(see `lyapunov_existsUnique`). -/
noncomputable def lyap (C U : Mat d) : Mat d := Function.invFun (fun S : Mat d => S * C + C * S) U

/-- The Bures–Wasserstein metric at `a = (m, C)`:
`⟨(u, U), (v, W)⟩ = uᵀv + tr(S_U C S_W)` with `S_U C + C S_U = U`. -/
noncomputable def bwInner (a : Param d) (ξ η : Vec d × Mat d) : ℝ :=
  inner ℝ ξ.1 η.1 + (lyap a.2 ξ.2 * a.2 * lyap a.2 η.2).trace

/-- `(-g, H C + C H - 2 I)`. -/
def bwGradOf (a : Param d) (g : Vec d) (H : Mat d) : Vec d × Mat d :=
  (-g, H * a.2 + a.2 * H - (2 : ℝ) • 1)

/-- `ζ` is the gradient of `ℰ` at `a` in the Bures–Wasserstein metric: it represents the Fréchet
derivative of `ℰ` on `ℝᵈ × Sym(d)`. -/
def IsBWGradient (V : Vec d → ℝ) (a : Param d) (ζ : Tan d) : Prop :=
  ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ => objective V (a.shift ξ)) L 0 ∧
    ∀ ξ, L ξ = bwInner a (ζ.vec, ζ.mat) (ξ.vec, ξ.mat)

/-- `ȧ_t = -grad_BW ℰ(a_t)` on `[0, ∞)`. -/
structure IsBWGradientFlow (V : Vec d → ℝ) (a : ℝ → Param d) : Prop where
  posDef : ∀ t, 0 ≤ t → (a t).2.PosDef
  vel : ∀ t, 0 ≤ t → ∃ ζ, IsBWGradient V (a t) ζ ∧
    HasDerivWithinAt (fun s => (a s).1) (-ζ.vec) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s => (a s).2) (-ζ.mat) (Set.Ici 0) t

namespace BuresGradientAux

theorem trace_quad {C : Mat d} (hC : C.PosDef) (S : Mat d) :
    (Sᵀ * C * S).trace = frobSq (CFC.sqrt C * S) := by
  conv_lhs => rw [← sqrt_mul_sqrt hC]
  rw [frobSq_eq_trace, Matrix.transpose_mul, OptimumAux.sqrt_transpose hC]
  simp only [Matrix.mul_assoc]

theorem eq_zero_of_quad {C : Mat d} (hC : C.PosDef) {S : Mat d} (h : (Sᵀ * C * S).trace ≤ 0) :
    S = 0 := by
  rw [trace_quad hC] at h
  have h1 := OptimumAux.eq_zero_of_frobSq (le_antisymm h (frobSq_nonneg _))
  have h2 := congrArg ((CFC.sqrt C)⁻¹ * ·) h1
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (sqrt_posDef hC).det_pos.ne'.isUnit] using h2

/-- The Lyapunov operator. -/
def lyapL (C : Mat d) : Mat d →ₗ[ℝ] Mat d := LinearMap.mulRight ℝ C + LinearMap.mulLeft ℝ C

theorem lyapL_bijective {C : Mat d} (hC : C.PosDef) : Function.Bijective (lyapL C) := by
  have hi : Function.Injective (lyapL C) := by
    refine (injective_iff_map_eq_zero _).2 fun S hS => ?_
    change S * C + C * S = 0 at hS
    have h1 := congrArg (fun M => (Sᵀ * M).trace) hS
    simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_zero, Matrix.trace_zero] at h1
    have h2 : (Sᵀ * (S * C)).trace = (Sᵀᵀ * C * Sᵀ).trace := by
      rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
    refine eq_zero_of_quad hC ?_
    rw [Matrix.mul_assoc]
    have h3 := frobSq_nonneg (CFC.sqrt C * Sᵀ)
    rw [← trace_quad hC, ← h2] at h3
    linarith
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

theorem lyap_eq {C : Mat d} (hC : C.PosDef) (U : Mat d) : lyap C U * C + C * lyap C U = U :=
  Function.invFun_eq ((lyapL_bijective hC).2 U)

theorem lyap_unique {C : Mat d} (hC : C.PosDef) {S U : Mat d} (h : S * C + C * S = U) :
    lyap C U = S :=
  (lyapL_bijective hC).1 ((lyap_eq hC U).trans h.symm)

theorem lyap_symm {C : Mat d} (hC : C.PosDef) {U : Mat d} (hU : Uᵀ = U) :
    (lyap C U)ᵀ = lyap C U := by
  refine (lyap_unique hC ?_).symm
  have h := congrArg Matrix.transpose (lyap_eq hC U)
  rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, posDef_isSymm hC, hU,
    add_comm] at h

/-- `tr(S_U C S_W) = ½ tr(S_U W)`. -/
theorem trace_lyap {C : Mat d} (hC : C.PosDef) {S W : Mat d} (hS : Sᵀ = S) (hW : Wᵀ = W) :
    (S * C * lyap C W).trace = (S * W).trace / 2 := by
  have h1 : (S * (lyap C W * C)).trace = (S * C * lyap C W).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, hS, lyap_symm hC hW, (posDef_isSymm hC).eq]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  conv_rhs => rw [← lyap_eq hC W, Matrix.mul_add, Matrix.trace_add, h1, ← Matrix.mul_assoc]
  ring

theorem uniformCurvature_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) : UniformCurvature (pullV V S b) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hQ : (Sᵀ * S).PosDef := by
    have := OptimumAux.factor_posDef (S := Sᵀ) (by rw [Matrix.det_transpose]; exact hS.ne_zero)
    rwa [Matrix.transpose_transpose] at this
  obtain ⟨c, C, hc, hC, h1, h2⟩ := KappaAux.exists_bounds hQ
  have h3 := KappaAux.smul_mono (inv_pos.2 hc).le h1
  have h4 := KappaAux.smul_mono (inv_pos.2 hC).le h2
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h3
  rw [smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at h4
  refine ⟨h.contDiff.comp (contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff),
    α * C⁻¹, max (α * C⁻¹) (β * c⁻¹), mul_pos h.pos (inv_pos.2 hC), le_max_left _ _, fun z => ?_⟩
  have e (r : ℝ) : Sᵀ * (r • (1 : Mat d)) * S = r • (Sᵀ * S) := by simp
  have h5 := conj_le S (h.bounds (b + act S z)).1
  have h6 := conj_le S (h.bounds (b + act S z)).2
  rw [e] at h5 h6
  rw [hess_pullV h.contDiff, inv_one]
  constructor
  · refine le_trans ?_ h5
    rw [mul_smul]
    exact KappaAux.smul_mono h.pos.le h4
  · refine h6.trans ((KappaAux.smul_mono (h.pos.le.trans h.le) h3).trans ?_)
    rw [smul_smul]
    exact NormalAux.smul_one_mono (le_max_right _ _)

theorem hess_symm (hV : UniformCurvature V) (a : Param d) : (meanHess V a)ᵀ = meanHess V a := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  exact meanHess_isSymm h a

theorem grad_symm (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    (bwGradOf a (score V a) (meanHess V a)).2ᵀ = (bwGradOf a (score V a) (meanHess V a)).2 := by
  simp only [bwGradOf, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_smul, Matrix.transpose_one, hess_symm hV, (posDef_isSymm ha).eq]
  rw [add_comm]

theorem bwInner_sub_left {a : Param d} (ha : a.2.PosDef) (ξ ζ : Tan d) (η : Vec d × Mat d) :
    bwInner a ((ξ - ζ).vec, (ξ - ζ).mat) η =
      bwInner a (ξ.vec, ξ.mat) η - bwInner a (ζ.vec, ζ.mat) η := by
  change bwInner a (ξ.vec - ζ.vec, ξ.mat - ζ.mat) η = _
  have h : lyap a.2 (ξ.mat - ζ.mat) = lyap a.2 ξ.mat - lyap a.2 ζ.mat :=
    lyap_unique ha (by
      conv_rhs => rw [← lyap_eq ha ξ.mat, ← lyap_eq ha ζ.mat]
      noncomm_ring)
  simp only [bwInner, inner_sub_left, h, Matrix.sub_mul, Matrix.trace_sub]
  ring

end BuresGradientAux

open BuresGradientAux

/-- The Lyapunov equation `S C + C S = U` has exactly one symmetric solution. -/
theorem lyapunov_existsUnique {C U : Mat d} (hC : C.PosDef) (hU : Uᵀ = U) :
    ∃! S : Mat d, Sᵀ = S ∧ S * C + C * S = U :=
  ⟨lyap C U, ⟨lyap_symm hC hU, lyap_eq hC U⟩, fun _ h => (lyap_unique hC h.2).symm⟩

/-- The Bures–Wasserstein metric is an inner product on `ℝᵈ × Sym(d)`. -/
@[instance_reducible]
noncomputable def bwCore (a : Param d) (ha : a.2.PosDef) : InnerProductSpace.Core ℝ (Tan d) where
  inner ξ η := bwInner a (ξ.vec, ξ.mat) (η.vec, η.mat)
  conj_inner_symm ξ η := by
    simp only [bwInner, conj_trivial]
    rw [real_inner_comm, trace_lyap ha (lyap_symm ha η.mat_transpose) ξ.mat_transpose,
      ← Matrix.trace_transpose (lyap a.2 ξ.mat * a.2 * lyap a.2 η.mat)]
    simp only [Matrix.transpose_mul, lyap_symm ha ξ.mat_transpose, lyap_symm ha η.mat_transpose,
      (posDef_isSymm ha).eq]
    rw [← Matrix.mul_assoc, trace_lyap ha (lyap_symm ha η.mat_transpose) ξ.mat_transpose]
  re_inner_nonneg ξ := by
    have := frobSq_nonneg (CFC.sqrt a.2 * lyap a.2 ξ.mat)
    rw [← trace_quad ha, lyap_symm ha ξ.mat_transpose] at this
    exact add_nonneg real_inner_self_nonneg this
  add_left ξ η ζ := by
    have h : lyap a.2 (ξ.mat + η.mat) = lyap a.2 ξ.mat + lyap a.2 η.mat :=
      lyap_unique ha (by
        conv_rhs => rw [← lyap_eq ha ξ.mat, ← lyap_eq ha η.mat]
        noncomm_ring)
    simp only [bwInner, Tan.vec_add, Tan.mat_add, inner_add_left, h, Matrix.add_mul,
      Matrix.trace_add]
    ring
  smul_left ξ η c := by
    have h : lyap a.2 (c • ξ.mat) = c • lyap a.2 ξ.mat :=
      lyap_unique ha (by
        conv_rhs => rw [← lyap_eq ha ξ.mat]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add])
    simp only [bwInner, Tan.vec_smul, Tan.mat_smul, inner_smul_left, h, Matrix.smul_mul,
      Matrix.trace_smul, conj_trivial, smul_eq_mul]
    ring
  definite ξ h := by
    have h1 := frobSq_nonneg (CFC.sqrt a.2 * lyap a.2 ξ.mat)
    rw [← trace_quad ha, lyap_symm ha ξ.mat_transpose] at h1
    have h2 : 0 ≤ inner ℝ ξ.vec ξ.vec := real_inner_self_nonneg
    change inner ℝ ξ.vec ξ.vec + (lyap a.2 ξ.mat * a.2 * lyap a.2 ξ.mat).trace = 0 at h
    refine Tan.ext (inner_self_eq_zero.1 (by linarith : inner ℝ ξ.vec ξ.vec = 0)) ?_
    have h3 := eq_zero_of_quad ha (S := lyap a.2 ξ.mat) (by
      rw [lyap_symm ha ξ.mat_transpose]; linarith)
    rw [← lyap_eq ha ξ.mat, h3]
    simp

/-- Appendix D.1, proof of Remark 6.2: `‖(u, X)‖²_BW = ‖u‖² + ¼ ‖X‖_F²` at `(0, I)`. -/
theorem bwInner_zero_one (ξ η : Tan d) :
    bwInner (0, 1) (ξ.vec, ξ.mat) (η.vec, η.mat) = inner ℝ ξ.vec η.vec +
      (ξ.mat * η.mat).trace / 4 := by
  have h (U : Mat d) : lyap 1 U = (2⁻¹ : ℝ) • U := lyap_unique Matrix.PosDef.one (by
    rw [Matrix.mul_one, Matrix.one_mul, ← add_smul]; norm_num)
  simp only [bwInner, h, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- `‖ξ‖²_BW ≤ ‖ξ‖²_⋆ ≤ 2 ‖ξ‖²_BW` at the optimizer `(0, I)`. -/
theorem bw_norm_comparison (ξ : Tan d) :
    bwInner (0, 1) (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) = ‖ξ.vec‖ ^ 2 + frobSq ξ.mat / 4 ∧
      bwInner (0, 1) (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) ≤ ‖ξ‖ ^ 2 ∧
      ‖ξ‖ ^ 2 ≤ 2 * bwInner (0, 1) (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) := by
  have h := frobSq_nonneg ξ.mat
  have h' := sq_nonneg ‖ξ.vec‖
  rw [bwInner_zero_one, Tan.trace_mul_self, Tan.norm_sq, real_inner_self_eq_norm_sq]
  exact ⟨rfl, by linarith, by linarith⟩

/-! ## Link with the 2-Wasserstein geometry -/

namespace BuresGradientAux

theorem law_map_affine {a : Param d} (ha : a.2.PosDef) (u : Vec d) (T : Mat d) :
    (law a).map (fun x => u + act T (x - a.1)) = law (u, T * a.2 * Tᵀ) := by
  have h := law_factor a.1 (CFC.sqrt a.2)
  rw [OptimumAux.sqrt_mul_transpose ha] at h
  have h1 := law_factor u (T * CFC.sqrt a.2)
  have e : T * CFC.sqrt a.2 * (T * CFC.sqrt a.2)ᵀ = T * a.2 * Tᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Tᵀ,
      OptimumAux.sqrt_mul_transpose ha, Matrix.mul_assoc]
  rw [e] at h1
  rw [h1, show a = (a.1, a.2) from rfl, h, Measure.map_map (by unfold act; fun_prop)
    (by unfold act; fun_prop)]
  congr 1
  funext z
  simp [HessianVariationAux.act_mul]

theorem integral_law {a : Param d} (ha : a.2.PosDef) {f : Vec d → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂law a = ∫ z, f (a.1 + act (CFC.sqrt a.2) z) ∂stdG d := by
  have h := law_factor a.1 (CFC.sqrt a.2)
  rw [OptimumAux.sqrt_mul_transpose ha] at h
  rw [show a = (a.1, a.2) from rfl, h]
  exact integral_map (by unfold act; fun_prop) hf.aestronglyMeasurable

open scoped Matrix.Norms.L2Operator in
theorem exp_comm (S : Mat d) (t : ℝ) :
    NormedSpace.exp (t • S) * S = S * NormedSpace.exp (t • S) :=
  ((Commute.refl S).smul_left t).exp_left.eq

theorem act_deriv {B : ℝ → Mat d} {B' : Mat d} {t : ℝ} (h : HasDerivWithinAt B B' Set.univ t)
    (w : Vec d) : HasDerivAt (fun s => act (B s) w) (act B' w) t := by
  have h1 (i : Fin d) : HasDerivAt (fun s => ∑ j, B s i j * w j) (∑ j, B' i j * w j) t :=
    HasDerivAt.fun_sum fun j _ =>
      (hasDerivWithinAt_univ.1 (FlowAux.mat_iff.1 h i j)).mul_const (w j)
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm : (Fin d → ℝ) →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.2 h1)

theorem memLp_affine (a : Param d) (u : Vec d) (S : Mat d) :
    MemLp (fun x : Vec d => x - a.1) 2 (law a) ∧
      MemLp (fun x : Vec d => u + act S (x - a.1)) 2 (law a) := by
  have hG : IsGaussian (law a) := by unfold law; infer_instance
  have hx : MemLp (fun x : Vec d => x - a.1) 2 (law a) :=
    (IsGaussian.memLp_two_id (μ := law a)).sub (memLp_const _)
  exact ⟨hx, (memLp_const u).add ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).comp_memLp' hx)⟩

theorem memLp_coord {μ : Measure (Vec d)} {v : Vec d → Vec d} (hv : MemLp v 2 μ) (i : Fin d) :
    MemLp (fun x => v x i) 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hv

theorem integrable_inner {μ : Measure (Vec d)} {v w : Vec d → Vec d} (hv : MemLp v 2 μ)
    (hw : MemLp w 2 μ) : Integrable (fun x => inner ℝ (v x) (w x)) μ := by
  simp only [HessianVariationAux.inner_eq_sum]
  exact integrable_finsetSum _ fun i _ => (memLp_coord hv i).integrable_mul (memLp_coord hw i)

end BuresGradientAux

/-- The kinetic energy of the velocity field `x ↦ u + S (x - m)`, `S C + C S = U`, is the squared
Bures–Wasserstein norm of `(u, U)`. -/
theorem bw_kinetic_energy {a : Param d} (ha : a.2.PosDef) (ξ : Tan d) :
    ∫ x, ‖ξ.vec + act (lyap a.2 ξ.mat) (x - a.1)‖ ^ 2 ∂law a =
        ‖ξ.vec‖ ^ 2 + (lyap a.2 ξ.mat * a.2 * lyap a.2 ξ.mat).trace ∧
      ‖ξ.vec‖ ^ 2 + (lyap a.2 ξ.mat * a.2 * lyap a.2 ξ.mat).trace =
        bwInner a (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) := by
  refine ⟨?_, by rw [bwInner, real_inner_self_eq_norm_sq]⟩
  rw [integral_law ha (by unfold act; fun_prop)]
  have h := integral_norm_sq_affine ξ.vec (lyap a.2 ξ.mat * CFC.sqrt a.2)
  simp only [HessianVariationAux.act_mul] at h
  simp only [add_sub_cancel_left, h]
  rw [frobSq_eq_trace, Matrix.transpose_mul, OptimumAux.sqrt_transpose ha,
    lyap_symm ha ξ.mat_transpose, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt a.2), sqrt_mul_sqrt ha, Matrix.mul_assoc]

/-- The flow of `ẋ = u + S (x - m_t)` transports `ρ_a` through Gaussians `N(m_t, C_t)` with
`ṁ = u`, `Ċ = S C + C S`; at time zero the velocity is `(u, U)`. -/
theorem bw_velocity {a : Param d} (ha : a.2.PosDef) (ξ : Tan d) {S : Mat d}
    (hS : S = lyap a.2 ξ.mat) {m : ℝ → Vec d} (hm : m = fun t => a.1 + t • ξ.vec)
    {C : ℝ → Mat d}
    (hC : C = fun t => NormedSpace.exp (t • S) * a.2 * NormedSpace.exp (t • S))
    {x : ℝ → Vec d → Vec d}
    (hx : x = fun t θ => m t + act (NormedSpace.exp (t • S)) (θ - a.1)) :
    (∀ θ, x 0 θ = θ ∧ ∀ t, HasDerivAt (fun s => x s θ) (ξ.vec + act S (x t θ - m t)) t) ∧
      (∀ t, (law a).map (x t) = law (m t, C t)) ∧
      (∀ t, HasDerivAt m ξ.vec t ∧ HasDerivAt C (S * C t + C t * S) t) ∧
      m 0 = a.1 ∧ C 0 = a.2 ∧ S * C 0 + C 0 * S = ξ.mat := by
  have h0 : C 0 = a.2 := by simp [hC]
  have hm' (t : ℝ) : HasDerivAt m ξ.vec t := by
    rw [hm]
    simpa using ((hasDerivAt_id t).smul_const ξ.vec).const_add a.1
  have hE (t : ℝ) := RetractionGeometryAux.mat_exp S t
  have hEs (t : ℝ) : (NormedSpace.exp (t • S))ᵀ = NormedSpace.exp (t • S) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hS, lyap_symm ha ξ.mat_transpose]
  refine ⟨fun θ => ⟨by simp [hx, hm, act], fun t => ?_⟩, fun t => ?_, fun t => ⟨hm' t, ?_⟩,
    by simp [hm], h0, by rw [h0, hS, lyap_eq ha]⟩
  · have := (hm' t).add (act_deriv (hE t) (θ - a.1))
    rw [hx]
    refine this.congr_deriv ?_
    rw [exp_comm, HessianVariationAux.act_mul, add_sub_cancel_left]
  · rw [hx, hC]
    have := law_map_affine ha (m t) (NormedSpace.exp (t • S))
    rwa [hEs] at this
  · rw [hC]
    have := FlowAux.mat_mul (FlowAux.mat_mul_const a.2 (hE t)) (hE t)
    convert RetractionGeometryAux.mat_univ.1 this using 1
    rw [exp_comm]
    simp only [Matrix.mul_assoc, exp_comm]

/-- The Bures–Wasserstein norm is the smallest kinetic energy: every square integrable velocity
field `v` that moves the mean and covariance of `ρ_a` with velocity `(u, U)` satisfies
`‖(u, U)‖²_BW ≤ ∫ ‖v‖² dρ_a`, with equality for `v(x) = u + S (x - m)` by `bw_kinetic_energy`. -/
theorem bw_minimal_energy {a : Param d} (ha : a.2.PosDef) (ξ : Tan d) {v : Vec d → Vec d}
    (hv : MemLp v 2 (law a)) (h1 : ∫ x, v x ∂law a = ξ.vec)
    (h2 : ∀ i j, ∫ x, (v x i * (x - a.1) j + (x - a.1) i * v x j) ∂law a = ξ.mat i j) :
    bwInner a (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) ≤ ∫ x, ‖v x‖ ^ 2 ∂law a := by
  obtain ⟨k1, k2⟩ := bw_kinetic_energy ha ξ
  have hSs : (lyap a.2 ξ.mat)ᵀ = lyap a.2 ξ.mat := lyap_symm ha ξ.mat_transpose
  have k3 := trace_lyap ha hSs ξ.mat_transpose
  generalize lyap a.2 ξ.mat = S at *
  obtain ⟨hx, hw⟩ := memLp_affine a ξ.vec S
  have hw0 := (memLp_affine a 0 S).2
  simp only [zero_add] at hw0
  have hI (i j : Fin d) : Integrable (fun x => v x i * (x - a.1) j) (law a) :=
    (memLp_coord hv i).integrable_mul (memLp_coord hx j)
  -- `∫ ⟨v, u + S (x - m)⟩ = ‖u‖² + tr (S C S)`
  have e1 : ∫ x, inner ℝ (v x) (act S (x - a.1)) ∂law a = (S * ξ.mat).trace / 2 := by
    have e2 (x : Vec d) : inner ℝ (v x) (act S (x - a.1)) =
        2⁻¹ * ∑ i, ∑ j, S i j * (v x i * (x - a.1) j + (x - a.1) i * v x j) := by
      have hsym (i j : Fin d) : S i j = S j i := congrFun (congrFun hSs j) i
      have e3 : ∑ i, ∑ j, S i j * ((x - a.1) i * v x j) = ∑ i, ∑ j, S i j * (v x i * (x - a.1) j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hsym j i]; ring
      simp only [mul_add, Finset.sum_add_distrib, e3]
      rw [HessianVariationAux.inner_act_sum, ← two_mul, mul_inv_cancel_left₀ (two_ne_zero' ℝ)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hJ (i j : Fin d) : Integrable
        (fun x => S i j * (v x i * (x - a.1) j + (x - a.1) i * v x j)) (law a) :=
      ((hI i j).add ((hI j i).congr (.of_forall fun x => mul_comm _ _))).const_mul _
    simp_rw [e2]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hJ i j,
      HessianVariationAux.trace_mul_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hJ i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h2, show ξ.mat j i = ξ.mat i j from congrFun (congrFun ξ.mat_transpose i) j]
  have iv : Integrable v (law a) := hv.integrable one_le_two
  have i1 : Integrable (fun x => inner ℝ (v x) ξ.vec) (law a) := iv.inner_const _
  have i2 : Integrable (fun x => inner ℝ (v x) (act S (x - a.1))) (law a) :=
    integrable_inner hv hw0
  have e4 : ∫ x, inner ℝ (v x) (ξ.vec + act S (x - a.1)) ∂law a =
      bwInner a (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) := by
    simp only [inner_add_right]
    rw [integral_add i1 i2, e1, ← k2, k3]
    simp_rw [real_inner_comm ξ.vec]
    rw [integral_inner iv, h1, real_inner_self_eq_norm_sq]
  have h3 : 0 ≤ ∫ x, ‖v x - (ξ.vec + act S (x - a.1))‖ ^ 2 ∂law a :=
    integral_nonneg fun x => sq_nonneg _
  simp_rw [norm_sub_sq_real] at h3
  have j1 : Integrable (fun x => ‖v x‖ ^ 2) (law a) := hv.integrable_norm_pow'
  have j2 : Integrable (fun x => ‖ξ.vec + act S (x - a.1)‖ ^ 2) (law a) := hw.integrable_norm_pow'
  have j3 := (integrable_inner hv hw).const_mul 2
  have j4 : Integrable (fun x => ‖v x‖ ^ 2 - 2 * inner ℝ (v x) (ξ.vec + act S (x - a.1)))
    (law a) := j1.sub j3
  rw [integral_add j4 j2, integral_sub j1 j3, integral_const_mul, e4, k1, k2] at h3
  linarith

/-! ## The gradient -/

/-- `(-g, H C + C H - 2 I)` represents the differential of the objective in the
Bures–Wasserstein metric. -/
theorem bwGradient_represents (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (ξ : Tan d) : bwInner a (bwGradOf a (score V a) (meanHess V a)) (ξ.vec, ξ.mat) =
      -inner ℝ (score V a) ξ.vec + ((meanHess V a - a.2⁻¹) * ξ.mat).trace / 2 := by
  have hs : (meanHess V a - a.2⁻¹)ᵀ = meanHess V a - a.2⁻¹ := by
    rw [Matrix.transpose_sub, hess_symm hV, (posDef_isSymm ha.inv).eq]
  have h : lyap a.2 (bwGradOf a (score V a) (meanHess V a)).2 = meanHess V a - a.2⁻¹ := by
    refine lyap_unique ha ?_
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.nonsing_inv_mul _ ha.det_pos.ne'.isUnit,
      Matrix.mul_nonsing_inv _ ha.det_pos.ne'.isUnit, bwGradOf, two_smul]
    simp only
    abel
  rw [bwInner, h, trace_lyap ha hs ξ.mat_transpose, bwGradOf, inner_neg_left]

/-- The gradient of `ℰ` in the Bures–Wasserstein metric is `(-g, H C + C H - 2 I)`. -/
theorem isBWGradient_iff (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (ζ : Tan d) :
    IsBWGradient V a ζ ↔ (ζ.vec, ζ.mat) = bwGradOf a (score V a) (meanHess V a) := by
  obtain ⟨L, h1, h2⟩ := objective_differential hV ha
  constructor
  · rintro ⟨L', h3, h4⟩
    obtain rfl := h3.unique h1
    let G := Tan.mk (bwGradOf a (score V a) (meanHess V a)).1
      (bwGradOf a (score V a) (meanHess V a)).2
    have hG : (G.vec, G.mat) = bwGradOf a (score V a) (meanHess V a) :=
      Prod.ext rfl (Tan.mat_mk (u := (bwGradOf a (score V a) (meanHess V a)).1) (grad_symm hV ha))
    have h5 : ζ = G := by
      rw [← sub_eq_zero]
      refine (bwCore a ha).definite _ ?_
      have h6 := (h4 (ζ - G)).symm.trans (h2 (ζ - G))
      rw [← bwGradient_represents hV ha, ← hG] at h6
      change bwInner a _ _ = 0
      rw [bwInner_sub_left ha, h6, sub_self]
    rw [h5, hG]
  · intro h
    exact ⟨L, h1, fun ξ => by rw [h2, h, bwGradient_represents hV ha]⟩

/-! ## The gradient flow -/

/-- Remark 6.2: `ṁ = g`, `Ċ = 2 I - H C - C H` is the Bures–Wasserstein gradient flow of `ℰ`. -/
theorem isBWFlow_one_iff (hV : UniformCurvature V) {a : ℝ → Param d} :
    IsBWFlow V 1 a ↔ IsBWGradientFlow V a := by
  have e (t : ℝ) : -(bwGradOf (a t) (score V (a t)) (meanHess V (a t))).2 =
      (2 : ℝ) • (1 : Mat d) - 1 * meanHess V (a t) * (a t).2 - (a t).2 * meanHess V (a t) * 1 := by
    rw [bwGradOf, Matrix.one_mul, Matrix.mul_one]
    module
  have e' (t : ℝ) : -(bwGradOf (a t) (score V (a t)) (meanHess V (a t))).1 =
      act 1 (score V (a t)) := by simp [bwGradOf, act]
  constructor
  · refine fun h => ⟨h.posDef, fun t ht => ?_⟩
    have hs := Tan.mat_mk (u := (bwGradOf (a t) (score V (a t)) (meanHess V (a t))).1)
      (grad_symm hV (h.posDef t ht))
    refine ⟨Tan.mk _ _, (isBWGradient_iff hV (h.posDef t ht) _).2 (Prod.ext rfl hs), ?_, ?_⟩
    · exact (h.mean t ht).congr_deriv (e' t).symm
    · convert h.cov t ht using 1
      exact (congrArg Neg.neg hs).trans (e t)
  · refine fun h => ⟨h.posDef, fun t ht => ?_, fun t ht => ?_⟩ <;>
    obtain ⟨ζ, h1, h2, h3⟩ := h.vel t ht <;>
    have h4 := (isBWGradient_iff hV (h.posDef t ht) ζ).1 h1
    · rwa [← e', ← h4]
    · rwa [← e, ← h4]

/-- Remark 6.2: the flow with fixed preconditioner `C⋆` is the Bures–Wasserstein gradient flow of
the objective in `C⋆`-normalized coordinates. -/
theorem isBWFlow_preconditioned_iff (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) {a : ℝ → Param d} :
    IsBWFlow V opt.2 a ↔ IsBWGradientFlow (pullV V (CFC.sqrt opt.2) opt.1)
      (fun t => pullA (CFC.sqrt opt.2) opt.1 (a t)) := by
  rw [isBWFlow_pull hV ho, isBWFlow_one_iff
    (uniformCurvature_pull hV (sqrt_posDef ho.posDef).det_pos.ne'.isUnit _)]

/-- The field `fieldBW`, whose linearization is `LBW`, is minus the Bures–Wasserstein gradient. -/
theorem fieldBW_isBWGradient (hV : UniformCurvature V) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    IsBWGradient V ξ.param (-fieldBW V ξ) := by
  have hs : ((2 : ℝ) • (1 : Mat d) - meanHess V ξ.param * ξ.param.2 -
      ξ.param.2 * meanHess V ξ.param)ᵀ = (2 : ℝ) • (1 : Mat d) - meanHess V ξ.param * ξ.param.2 -
      ξ.param.2 * meanHess V ξ.param := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_one, hess_symm hV, (posDef_isSymm hξ).eq]
    abel
  refine (isBWGradient_iff hV hξ _).2 (Prod.ext rfl ?_)
  change -(fieldBW V ξ).mat = _
  rw [fieldBW, Tan.mat_mk hs, bwGradOf]
  module

/-! ## No affine invariance -/

/-- Section 1: the standard Bures–Wasserstein flow is not affine invariant. For the standard
Gaussian target and every invertible `S` with `S Sᵀ ≠ I`, some solution `a_t` is mapped by
`(m, C) ↦ (S⁻¹(m - b), S⁻¹ C S⁻ᵀ)` to a curve that is not a solution for the transformed target.
Compare `isFlow_pull` for the Fisher–Rao flow. -/
theorem bwFlow_not_affine_invariant {S : Mat d} (hS : IsUnit S.det) (hSS : S * Sᵀ ≠ 1)
    (b : Vec d) : UniformCurvature (stdV d) ∧ ∃ a : ℝ → Param d, IsBWFlow (stdV d) 1 a ∧
      ¬ IsBWFlow (pullV (stdV d) S b) 1 (fun t => pullA S b (a t)) := by
  have hV : UniformCurvature (stdV d) := ⟨stdV_normalized.contDiff, 1, 1, one_pos, le_rfl,
    fun θ => by simpa only [inv_one] using stdV_normalized.bounds θ⟩
  obtain ⟨m, hm⟩ : ∃ m : Vec d, act (S * Sᵀ) m ≠ m := by
    by_contra! h
    refine hSS (Matrix.ext fun i j => ?_)
    have := congrArg (· i) (h (EuclideanSpace.single j 1))
    simpa [HessianVariationAux.act_single, Matrix.one_apply, Pi.single_apply] using this
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t) • m) (-(Real.exp (-t) • m)) t := by
    simpa using ((hasDerivAt_neg t).exp).smul_const m
  have hp (t : ℝ) : ((Real.exp (-t) • m, 1) : Param d).2.PosDef := Matrix.PosDef.one
  refine ⟨hV, fun t => (Real.exp (-t) • m, 1), ⟨fun t _ => hp t, fun t _ => ?_, fun t _ => ?_⟩,
    fun h => hm ?_⟩
  · rw [(stdV_score_meanHess _).1, HessianVariationAux.act_one]
    exact (hd t).hasDerivWithinAt
  · rw [(stdV_score_meanHess _).2]
    convert FlowAux.mat_const (S := Set.Ici 0) (t := t) (1 : Mat d) using 1
    simp only [Matrix.one_mul]
    module
  · have h1 := h.mean 0 le_rfl
    rw [score_pull hS hV (hp 0), (stdV_score_meanHess _).1, HessianVariationAux.act_one] at h1
    have h2 := (((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ : Vec d →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ((hd 0).sub_const b))).hasDerivWithinAt (s := Set.Ici 0)
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2
    change act Sᵀ (-(Real.exp (-0) • m)) = act S⁻¹ (-(Real.exp (-0) • m)) at h3
    rw [neg_zero, Real.exp_zero, one_smul, HessianVariationAux.act_neg,
      HessianVariationAux.act_neg, neg_inj] at h3
    rw [HessianVariationAux.act_mul, h3, AffineAux.act_act_inv hS]

/-- In particular the flow is not affine invariant in any dimension `d ≥ 1`. -/
theorem bwFlow_not_affine_invariant_exists (d : ℕ) [NeZero d] :
    ∃ (V : Vec d → ℝ) (S : Mat d) (b : Vec d) (a : ℝ → Param d), UniformCurvature V ∧
      IsUnit S.det ∧ IsBWFlow V 1 a ∧ ¬ IsBWFlow (pullV V S b) 1 (fun t => pullA S b (a t)) := by
  have hS : IsUnit ((2 : ℝ) • (1 : Mat d)).det := by simp
  obtain ⟨hV, a, h1, h2⟩ := bwFlow_not_affine_invariant hS (fun h => by
    have := congrFun (congrFun h 0) 0
    norm_num [Matrix.transpose_smul] at this) 0
  exact ⟨_, _, 0, a, hV, hS, h1, h2⟩

/-! ## The linearized flows -/

/-- The two linearized gradient flows have the same objective Hessian and differ only in the
metric: `⟨ℒ_BW ξ, η⟩_BW = D²ℰ(a⋆)[ξ, η] = ⟨ℒ_⋆ ξ, η⟩_⋆`. -/
theorem LBW_represents (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ η : Tan d) :
    bwInner (0, 1) ((LBW V ξ).vec, (LBW V ξ).mat) (η.vec, η.mat) =
        inner ℝ (fderiv ℝ (gradient (objT V)) 0 ξ) η ∧
      inner ℝ (Lstar V ξ) η = inner ℝ (fderiv ℝ (gradient (objT V)) 0 ξ) η := by
  obtain ⟨h1, h2⟩ := BuresWassersteinAux.LBW_apply hV ho ξ
  rw [objT_hessian_zero hV ho, bwInner_zero_one, h1, h2, Tan.inner_def, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  exact ⟨by ring, rfl⟩

/-- The smallest eigenvalue of `ℒ_BW`. -/
noncomputable def gammaBW (V : Vec d → ℝ) : ℝ :=
  sInf {c | Module.End.HasEigenvalue (LBW V : Tan d →ₗ[ℝ] Tan d) c}

/-- The largest eigenvalue of `ℒ_BW`. -/
noncomputable def lambdaBW (V : Vec d → ℝ) : ℝ :=
  sSup {c | Module.End.HasEigenvalue (LBW V : Tan d →ₗ[ℝ] Tan d) c}

namespace BuresGradientAux

theorem hasEigenvalue_LBW (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (c : ℝ) :
    Module.End.HasEigenvalue (LBW V : Tan d →ₗ[ℝ] Tan d) c ↔
      Module.End.HasEigenvalue (BuresWassersteinAux.symBW V) c := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    BuresWassersteinAux.LBW_eq_conj hV ho, LinearEquiv.charpoly_conj]

theorem inner_symBW (V : Vec d → ℝ) (ξ : Tan d) : inner ℝ (BuresWassersteinAux.symBW V ξ) ξ =
    inner ℝ (Lstar V (BuresWassersteinAux.scale d ξ)) (BuresWassersteinAux.scale d ξ) :=
  BuresWassersteinAux.inner_scale _ _

theorem norm_scale_symm (ξ : Tan d) : ‖(BuresWassersteinAux.scale d).symm ξ‖ ^ 2 =
    bwInner (0, 1) (ξ.vec, ξ.mat) (ξ.vec, ξ.mat) := by
  have h1 : ((BuresWassersteinAux.scale d).symm ξ).vec = ξ.vec := rfl
  have h2 : ((BuresWassersteinAux.scale d).symm ξ).mat = (√2)⁻¹ • ξ.mat := rfl
  have h3 : frobSq ((√2)⁻¹ • ξ.mat) = 2⁻¹ * frobSq ξ.mat := by
    simp [frobSq, mul_pow, Finset.mul_sum]
  rw [Tan.norm_sq, h1, h2, h3, (bw_norm_comparison ξ).1]
  ring

end BuresGradientAux

/-! ### The original coordinates -/

/-- The Fisher–Rao field `(C g, C - C H C)` in the original coordinates, at `a = a⋆ + ξ`. -/
noncomputable def fieldAt (V : Vec d → ℝ) (opt : Param d) (ξ : Tan d) : Tan d :=
  Tan.mk (act (opt.shift ξ).2 (score V (opt.shift ξ)))
    ((opt.shift ξ).2 - (opt.shift ξ).2 * meanHess V (opt.shift ξ) * (opt.shift ξ).2)

/-- The Bures–Wasserstein field `(C⋆ g, 2 C⋆ - C⋆ H C - C H C⋆)` with preconditioner `C⋆` in the
original coordinates, at `a = a⋆ + ξ`. -/
noncomputable def fieldBWAt (V : Vec d → ℝ) (opt : Param d) (ξ : Tan d) : Tan d :=
  Tan.mk (act opt.2 (score V (opt.shift ξ)))
    ((2 : ℝ) • opt.2 - opt.2 * meanHess V (opt.shift ξ) * (opt.shift ξ).2 -
      (opt.shift ξ).2 * meanHess V (opt.shift ξ) * opt.2)

namespace BuresGradientAux

/-- `(u, X) ↦ (S u, S X S)`. -/
noncomputable def congT {S : Mat d} (hs : Sᵀ = S) (hS : IsUnit S.det) : Tan d ≃ₗ[ℝ] Tan d where
  toFun ξ := Tan.mk (act S ξ.vec) (S * ξ.mat * S)
  invFun ξ := Tan.mk (act S⁻¹ ξ.vec) (S⁻¹ * ξ.mat * S⁻¹)
  map_add' ξ η := by
    refine Tan.ext (by simp [act]) ?_
    change (2⁻¹ : ℝ) • _ = (2⁻¹ : ℝ) • _ + (2⁻¹ : ℝ) • _
    simp only [Tan.mat_add, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add]
    module
  map_smul' c ξ := by
    refine Tan.ext (by simp [act]) ?_
    change (2⁻¹ : ℝ) • _ = c • (2⁻¹ : ℝ) • _
    simp only [Tan.mat_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul]
    module
  left_inv ξ := by
    refine Tan.ext (AffineAux.act_inv_act hS _) ?_
    have h1 : (S * ξ.mat * S)ᵀ = S * ξ.mat * S := by
      simp only [Matrix.transpose_mul, hs, ξ.mat_transpose, Matrix.mul_assoc]
    have h2 : S⁻¹ * (S * ξ.mat * S) * S⁻¹ = ξ.mat := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hS,
        Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]
    change (Tan.mk _ (S⁻¹ * (Tan.mk _ (S * ξ.mat * S)).mat * S⁻¹)).mat = _
    rw [Tan.mat_mk h1, Tan.mat_mk (by rw [h2, ξ.mat_transpose]), h2]
  right_inv ξ := by
    refine Tan.ext (AffineAux.act_act_inv hS _) ?_
    have h1 : (S⁻¹ * ξ.mat * S⁻¹)ᵀ = S⁻¹ * ξ.mat * S⁻¹ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hs, ξ.mat_transpose,
        Matrix.mul_assoc]
    have h2 : S * (S⁻¹ * ξ.mat * S⁻¹) * S = ξ.mat := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hS,
        Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
    change (Tan.mk _ (S * (Tan.mk _ (S⁻¹ * ξ.mat * S⁻¹)).mat * S)).mat = _
    rw [Tan.mat_mk h1, Tan.mat_mk (by rw [h2, ξ.mat_transpose]), h2]

theorem congT_mk {S : Mat d} (hs : Sᵀ = S) (hS : IsUnit S.det) (u : Vec d) (M : Mat d) :
    congT hs hS (Tan.mk u M) = Tan.mk (act S u) (S * M * S) := by
  refine Tan.ext rfl ?_
  change (2⁻¹ : ℝ) • (S * ((2⁻¹ : ℝ) • (M + Mᵀ)) * S + (S * ((2⁻¹ : ℝ) • (M + Mᵀ)) * S)ᵀ) =
    (2⁻¹ : ℝ) • (S * M * S + (S * M * S)ᵀ)
  simp only [Matrix.transpose_mul, hs, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc]
  module

/-- Both fields are conjugate to those in normalized coordinates. -/
theorem field_conj (hV : UniformCurvature V) {opt : Param d} (ho : opt.2.PosDef)
    {S : Mat d} (hs : Sᵀ = S) (hS : IsUnit S.det) (hq : S * S = opt.2) :
    ∀ᶠ ξ in 𝓝 (0 : Tan d),
      fieldAt V opt ξ =
        congT hs hS (field (pullV V S opt.1) ((congT hs hS).symm ξ)) ∧
      fieldBWAt V opt ξ =
        congT hs hS (fieldBW (pullV V S opt.1) ((congT hs hS).symm ξ)) := by
  have h0 : ∀ᶠ ξ in 𝓝 (0 : Tan d), (opt.shift ξ).2.PosDef := by
    have e : (Tan.ofParam opt).param = opt := by
      simpa [Param.shift] using (ObjectiveAux.shift_eq ho 0).symm
    have h1 := HessianVariationAux.posDef_eventually (ξ := Tan.ofParam opt) (by rwa [e])
    have h2 : Filter.Tendsto (fun ξ : Tan d => Tan.ofParam opt + ξ) (𝓝 0)
        (𝓝 (Tan.ofParam opt)) := by
      have : Continuous fun ξ : Tan d => Tan.ofParam opt + ξ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h2.eventually h1] with ξ hξ
    rwa [ObjectiveAux.shift_eq ho]
  filter_upwards [h0] with ξ hξ
  have hp : ((congT hs hS).symm ξ).param = pullA S opt.1 (opt.shift ξ) := by
    have h1 : ((congT hs hS).symm ξ).mat = S⁻¹ * ξ.mat * S⁻¹ := Tan.mat_mk (by
      simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hs, ξ.mat_transpose,
        Matrix.mul_assoc])
    refine Prod.ext ?_ ?_
    · change act S⁻¹ ξ.vec = act S⁻¹ (opt.1 + ξ.vec - opt.1)
      rw [add_sub_cancel_left]
    · change 1 + ((congT hs hS).symm ξ).mat = S⁻¹ * (opt.2 + ξ.mat) * S⁻¹ᵀ
      rw [h1, Matrix.transpose_nonsing_inv, hs, Matrix.mul_add, Matrix.add_mul, ← hq]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hS,
        Matrix.mul_nonsing_inv _ hS]
  have hC : S * (pullA S opt.1 (opt.shift ξ)).2 * S = (opt.shift ξ).2 := by
    simp only [pullA, Matrix.transpose_nonsing_inv, hs, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hS, Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
  rw [field, fieldBW, congT_mk, congT_mk, hp, score_pull hS hV hξ, meanHess_pull hS hV hξ, hs,
    fieldAt, fieldBWAt]
  generalize (pullA S opt.1 (opt.shift ξ)).2 = D at hC
  generalize meanHess V (opt.shift ξ) = H
  constructor
  · congr 1
    · rw [← AffineAux.act_mul, ← AffineAux.act_mul, hC]
    · rw [Matrix.mul_sub, Matrix.sub_mul, hC, ← hC]
      simp only [Matrix.mul_assoc]
  · congr 1
    · rw [← AffineAux.act_mul, hq]
    · rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, ← hC, ← hq]
      simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]

theorem conj_hasFDerivAt {F G : Tan d → Tan d} {L : Tan d →L[ℝ] Tan d} (T : Tan d ≃ₗ[ℝ] Tan d)
    (hG : HasFDerivAt G (-L) 0) (h : ∀ᶠ ξ in 𝓝 (0 : Tan d), F ξ = T (G (T.symm ξ))) :
    HasFDerivAt F (-LinearMap.toContinuousLinearMap (T.conj (L : Tan d →ₗ[ℝ] Tan d))) 0 := by
  have h1 := T.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt (x := (0 : Tan d))
  have h2 : HasFDerivAt G (-L) (T.symm.toLinearMap.toContinuousLinearMap 0) := by
    rwa [map_zero]
  refine ((T.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp 0
    (h2.comp 0 h1)).congr_of_eventuallyEq h).congr_fderiv ?_
  ext1 v
  exact map_neg T _

end BuresGradientAux

/-- Remark 6.2 in the original coordinates: the generators of the linearized Fisher–Rao flow and of
the linearized Bures–Wasserstein flow with preconditioner `C⋆` have ordered eigenvalues, counted
with multiplicity, with `λ_j^FR ≤ λ_j^{BW, C⋆} ≤ 2 λ_j^FR`, `j = 1, …, d + d (d + 1) / 2`. -/
theorem eigenvalue_comparison_original (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) :
    ∃ LFR LBWC : Tan d →L[ℝ] Tan d, HasFDerivAt (fieldAt V opt) (-LFR) 0 ∧
      HasFDerivAt (fieldBWAt V opt) (-LBWC) 0 ∧
      ∃ lFR lBW : Fin (d + d * (d + 1) / 2) → ℝ, Monotone lFR ∧ Monotone lBW ∧
        (LinearMap.charpoly (LFR : Tan d →ₗ[ℝ] Tan d)).roots =
          Multiset.map lFR Finset.univ.val ∧
        (LinearMap.charpoly (LBWC : Tan d →ₗ[ℝ] Tan d)).roots =
          Multiset.map lBW Finset.univ.val ∧
        ∀ j, lFR j ≤ lBW j ∧ lBW j ≤ 2 * lFR j := by
  have hs := OptimumAux.sqrt_transpose ho.posDef
  have hS := (sqrt_posDef ho.posDef).det_pos.ne'.isUnit
  have hU := uniformCurvature_pull hV hS opt.1
  have ho' := isOptimal_pull (b := opt.1) hS hV.contDiff ho
  rw [SamplingAux.pullA_self ho.posDef] at ho'
  have h := field_conj hV ho.posDef hs hS (sqrt_mul_sqrt ho.posDef)
  refine ⟨_, _, conj_hasFDerivAt (congT hs hS) (field_hasFDerivAt hU) (h.mono fun _ h => h.1),
    conj_hasFDerivAt (congT hs hS) (fieldBW_hasFDerivAt hU) (h.mono fun _ h => h.2), ?_⟩
  simp only [LinearMap.coe_toContinuousLinearMap, LinearEquiv.charpoly_conj]
  exact eigenvalue_comparison hU ho'

/-! ### Rates -/

variable [NeZero d]

/-- Remark 6.2: the smallest and largest eigenvalues, hence the local rates, of the two linearized
flows agree up to a factor of two. -/
theorem bw_extreme_eigenvalues (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    gammaStar V ≤ gammaBW V ∧ gammaBW V ≤ 2 * gammaStar V ∧
      lambdaStar V ≤ lambdaBW V ∧ lambdaBW V ≤ 2 * lambdaStar V := by
  have hs := BuresWassersteinAux.symBW_symmetric hV ho
  have e : {c | Module.End.HasEigenvalue (LBW V : Tan d →ₗ[ℝ] Tan d) c} =
      {c | Module.End.HasEigenvalue (BuresWassersteinAux.symBW V) c} :=
    Set.ext (hasEigenvalue_LBW hV ho)
  obtain ⟨h1, h2⟩ := LocalSpectralAux.extreme_eigenvalues hs
  have h3 := LocalSpectralAux.rayleigh hs
  rw [← e] at h1 h2 h3
  change IsLeast _ (gammaBW V) at h1
  change IsGreatest _ (lambdaBW V) at h2
  change ∀ v, gammaBW V * ‖v‖ ^ 2 ≤ _ ∧ _ ≤ lambdaBW V * ‖v‖ ^ 2 at h3
  have h4 (ξ : Tan d) := Lstar_rayleigh hV ho ξ
  obtain ⟨g0, -, l1⟩ := gammaStar_le_one hV ho
  -- eigenvectors of the symmetrized generator
  have h5 {c : ℝ} (hc : Module.End.HasEigenvalue (LBW V : Tan d →ₗ[ℝ] Tan d) c) :
      gammaStar V ≤ c ∧ c ≤ 2 * lambdaStar V := by
    obtain ⟨v, hv, hv0⟩ := ((hasEigenvalue_LBW hV ho c).1 hc).exists_hasEigenvector
    have hv1 := Module.End.mem_eigenspace_iff.1 hv
    have hn : 0 < ‖v‖ ^ 2 := by positivity
    have h6 := inner_symBW V v
    rw [hv1, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial] at h6
    obtain ⟨h7, h8⟩ := h4 (BuresWassersteinAux.scale d v)
    obtain ⟨h9, h10⟩ := BuresWassersteinAux.scale_norm v
    rw [← h6] at h7 h8
    constructor
    · refine le_of_mul_le_mul_right ?_ hn
      nlinarith
    · refine le_of_mul_le_mul_right ?_ hn
      nlinarith
  -- eigenvectors of `ℒ_⋆`
  have h6 {c : ℝ} (hc : Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c) :
      ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ gammaBW V ≤ c * r ∧ c * r ≤ lambdaBW V := by
    obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
    have hv1 : Lstar V v = c • v := Module.End.mem_eigenspace_iff.1 hv
    set w := (BuresWassersteinAux.scale d).symm v with hw
    have hvw : BuresWassersteinAux.scale d w = v := (BuresWassersteinAux.scale d).apply_symm_apply v
    have hw0 : w ≠ 0 := fun h => hv0 (by rw [← hvw, h, map_zero])
    have hn : 0 < ‖w‖ ^ 2 := by positivity
    have h7 := inner_symBW V w
    rw [hvw, hv1, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial] at h7
    obtain ⟨h8, h9⟩ := h3 w
    obtain ⟨h10, h11⟩ := BuresWassersteinAux.scale_norm w
    rw [hvw] at h10 h11
    refine ⟨‖v‖ ^ 2 / ‖w‖ ^ 2, (one_le_div hn).2 h10, (div_le_iff₀ hn).2 h11, ?_, ?_⟩
    · rw [mul_div_assoc', le_div_iff₀ hn, ← h7]
      exact h8
    · rw [mul_div_assoc', div_le_iff₀ hn, ← h7]
      exact h9
  obtain ⟨r, r1, r2, r3, -⟩ := h6 (gammaStar_isLeast hV ho).1
  obtain ⟨s, s1, s2, -, s4⟩ := h6 (lambdaStar_isGreatest hV ho).1
  exact ⟨(h5 h1.1).1, by nlinarith, by nlinarith, (h5 h2.1).2⟩

/-- Remark 6.2: `ξ̇ = -ℒ_BW ξ` decays at rate `γ_BW ≥ γ_⋆` in the Bures–Wasserstein norm. -/
theorem bw_linear_flow_decay (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : ℝ → Tan d}
    (hξ : ∀ t, 0 ≤ t → HasDerivWithinAt ξ (-LBW V (ξ t)) (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    bwInner (0, 1) ((ξ t).vec, (ξ t).mat) ((ξ t).vec, (ξ t).mat) ≤
      Real.exp (-2 * gammaBW V * t) *
        bwInner (0, 1) ((ξ 0).vec, (ξ 0).mat) ((ξ 0).vec, (ξ 0).mat) := by
  have hs := BuresWassersteinAux.symBW_symmetric hV ho
  let K : Tan d →L[ℝ] Tan d := (BuresWassersteinAux.scale d).symm.toLinearMap.toContinuousLinearMap
  let T : Tan d →L[ℝ] Tan d := (BuresWassersteinAux.symBW V).toContinuousLinearMap
  have hK (v : Tan d) : K (LBW V v) = T (K v) := by
    have h : LBW V v = BuresWassersteinAux.scale d (BuresWassersteinAux.symBW V
      ((BuresWassersteinAux.scale d).symm v)) :=
      LinearMap.congr_fun (BuresWassersteinAux.LBW_eq_conj hV ho) v
    rw [h]
    exact (BuresWassersteinAux.scale d).symm_apply_apply _
  have hγ : 0 < gammaBW V := (gammaStar_le_one hV ho).1.trans_le (bw_extreme_eigenvalues hV ho).1
  have h1 := LocalSpectralAux.rayleigh hs
  have e : {c | Module.End.HasEigenvalue (LBW V : Tan d →ₗ[ℝ] Tan d) c} =
      {c | Module.End.HasEigenvalue (BuresWassersteinAux.symBW V) c} :=
    Set.ext (hasEigenvalue_LBW hV ho)
  rw [← e] at h1
  have h2 := (LocalSpectralAux.decay (T := T) hs hγ (fun v => (h1 v).1) (x := fun t => K (ξ t))
    (fun t ht => by
      have := K.hasFDerivAt.comp_hasDerivWithinAt t (hξ t ht)
      rwa [map_neg, hK] at this) ht).1
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, ← Real.exp_nat_mul] at h3
  rw [← norm_scale_symm, ← norm_scale_symm]
  refine h3.trans (le_of_eq ?_)
  congr 2
  push_cast; ring

end FisherRaoGVI
