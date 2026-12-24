module

public import FisherRaoGVI.KLExpansion
public import FisherRaoGVI.RetractionGeometry
public import Mathlib.Analysis.Convex.StrictConvexSpace

/-! # Section 2.3: the mirror map (2.10), the proximal problem and the Bregman update (2.11)

Functions on `𝒜` are differentiated along `ℝᵈ × Sym(d)`. -/

@[expose] public section

open Asymptotics Filter Topology InformationTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- `Dψ(b)`, a linear functional on `ℝᵈ × Sym(d)`. -/
noncomputable def paramDeriv (ψ : Param d → ℝ) (b : Param d) : Tan d →L[ℝ] ℝ :=
  fderiv ℝ (fun ξ : Tan d => ψ (b.shift ξ)) 0

/-- The Bregman divergence `D_ψ(x, y) = ψ(x) - ψ(y) - Dψ(y)[x - y]`. -/
noncomputable def bregmanDiv (ψ : Param d → ℝ) (x y : Param d) : ℝ :=
  ψ x - ψ y - paramDeriv ψ y (Tan.mk (x.1 - y.1) (x.2 - y.2))

/-- The mirror map (2.10). -/
noncomputable def mirror (a b : Param d) : ℝ :=
  inner ℝ b.1 (act a.2⁻¹ b.1) / 2 - Real.log b.2.det / 2

/-- The proximal objective: the linearized expected potential, the exact entropy, and the
divergence `KL(N(m', C') ‖ N(m, C)) / Δt`. -/
noncomputable def proxObj (V : Vec d → ℝ) (τ : ℝ) (a b : Param d) : ℝ :=
  -inner ℝ (score V a) (b.1 - a.1) + (meanHess V a * (b.2 - a.2)).trace / 2
    - Real.log (b.2 * a.2⁻¹).det / 2 + 1 / τ * (klDiv (law b) (law a)).toReal

namespace MirrorMapAux

theorem act_symm {M : Mat d} (hM : Mᵀ = M) (u v : Vec d) :
    inner ℝ u (act M v) = inner ℝ v (act M u) := by
  rw [AffineAux.inner_act, hM, real_inner_comm]

/-- A function on `𝒜` that is differentiable in displacement coordinates is differentiable along
`ℝᵈ × Sym(d)`. -/
theorem shift_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Param d → E}
    {b : Param d} (hb : b.2.PosDef) {L : Tan d →L[ℝ] E}
    (h : HasFDerivAt (fun ξ : Tan d => F ξ.param) L (Tan.ofParam b)) :
    HasFDerivAt (fun ξ : Tan d => F (b.shift ξ)) L 0 := by
  have h2 : HasFDerivAt (fun ξ : Tan d => Tan.ofParam b + ξ) (ContinuousLinearMap.id ℝ (Tan d)) 0 :=
    (hasFDerivAt_id _).const_add _
  have h3 := HasFDerivAt.comp (0 : Tan d) (by simpa using h) h2
  rw [ContinuousLinearMap.comp_id] at h3
  exact h3.congr_of_eventuallyEq (.of_forall fun ξ => by simp [ObjectiveAux.shift_eq hb])

theorem ofParam_param {b : Param d} (hb : b.2.PosDef) : (Tan.ofParam b).param = b := by
  simpa [Param.shift] using (ObjectiveAux.shift_eq hb 0).symm

theorem logDet_shift {b : Param d} (hb : b.2.PosDef) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ : Tan d => Real.log (b.shift ξ).2.det) L 0 ∧
      ∀ η, L η = (b.2⁻¹ * η.mat).trace := by
  obtain ⟨L, h1, h2⟩ := HessianVariationAux.logDet_hasFDerivAt (ξ := Tan.ofParam b)
    (by rwa [ofParam_param hb])
  refine ⟨L, shift_hasFDerivAt (F := fun b => Real.log b.2.det) hb h1, fun η => ?_⟩
  rw [h2, HessianVariationAux.prec, ofParam_param hb]

/-- The mean component and the trace pairing as continuous linear maps. -/
noncomputable def vecL (d : ℕ) : Tan d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
  { toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul }

noncomputable def traceL (M : Mat d) : Tan d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun η => (M * η.mat).trace
    map_add' := fun a b => by rw [Tan.mat_add, Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c a => by
      rw [Tan.mat_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

/-- The derivative of a quadratic form in the mean. -/
theorem quad_shift {M : Mat d} (hM : Mᵀ = M) (b : Param d) (c : Vec d) :
    HasFDerivAt (fun ξ : Tan d => inner ℝ ((b.shift ξ).1 - c) (act M ((b.shift ξ).1 - c)))
      ((2 : ℝ) • (innerSL ℝ (act M (b.1 - c))).comp (vecL d)) 0 := by
  have h1 : HasFDerivAt (fun ξ : Tan d => (b.shift ξ).1 - c) (vecL d) 0 :=
    ((vecL d).hasFDerivAt.const_add b.1).sub_const c
  have h2 := h1.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) M : Vec d →L[ℝ] Vec d).hasFDerivAt.comp _ h1)
  refine h2.congr_fderiv ?_
  ext ξ
  have e : (b.shift (0 : Tan d)).1 - c = b.1 - c := by simp [Param.shift]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  change inner ℝ ((b.shift 0).1 - c) (act M (vecL d ξ)) + inner ℝ (vecL d ξ) (act M ((b.shift 0).1 - c))
    = _
  rw [e, act_symm hM, real_inner_comm (vecL d ξ)]
  ring

/-- The Bregman divergence of `-log det` is positive off the diagonal. -/
theorem logDet_strict {S T : Mat d} (hS : S.PosDef) (hT : T.PosDef) (hne : T ≠ S) :
    0 < Real.log S.det - Real.log T.det + (S⁻¹ * (T - S)).trace := by
  obtain ⟨s, h1, h2⟩ := OptimumAux.exists_bound (posDef_isSymm hS)
  obtain ⟨t, h3, h4⟩ := OptimumAux.exists_bound (posDef_isSymm hT)
  have h5 := logDet_strong_convex hS hT (lt_max_of_lt_left h1 : 0 < max s t)
    (h2 _ (le_max_left _ _)) (h4 _ (le_max_right _ _))
  have h6 : 0 < frobSq (T - S) := (frobSq_nonneg _).lt_of_ne fun h =>
    hne (sub_eq_zero.1 (OptimumAux.eq_zero_of_frobSq h.symm))
  have h7 : 0 < frobSq (T - S) / (2 * max s t ^ 2) := by positivity
  linarith

theorem quad_pos {P : Mat d} (hP : P.PosDef) {u : Vec d} (hu : u ≠ 0) : 0 < inner ℝ u (act P u) := by
  obtain ⟨c, C, -, hC, -, h3⟩ := KappaAux.exists_bounds hP
  have h4 := (smul_one_le_iff (posDef_isSymm (hP.smul hC))).1 (by rwa [one_smul]) u
  rw [HessianVariationAux.smul_act, inner_smul_right, one_mul] at h4
  exact pos_of_mul_pos_right ((by positivity : 0 < ‖u‖ ^ 2).trans_le h4) hC.le

theorem quad_nonneg {P : Mat d} (hP : P.PosDef) (u : Vec d) : 0 ≤ inner ℝ u (act P u) := by
  by_cases h : u = 0
  · simp [h]
  · exact (quad_pos hP h).le

/-- The common strictly convex part. -/
theorem remainder_pos {P : Mat d} (hP : P.PosDef) {x y : Param d} (hx : x.2.PosDef)
    (hy : y.2.PosDef) (hne : y ≠ x) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < p * inner ℝ (y.1 - x.1) (act P (y.1 - x.1)) +
      q * (Real.log x.2.det - Real.log y.2.det + (x.2⁻¹ * (y.2 - x.2)).trace) := by
  by_cases h : y.2 = x.2
  · have h1 : y.1 - x.1 ≠ 0 := fun h1 => hne (Prod.ext (sub_eq_zero.1 h1) h)
    have := quad_pos hP h1
    rw [h]
    simp only [sub_self, mul_zero, Matrix.trace_zero, add_zero]
    positivity
  · have h1 := logDet_strict hx hy h
    have h2 := quad_nonneg hP (y.1 - x.1)
    positivity

theorem convex_params : Convex ℝ {b : Param d | b.2.PosDef} := by
  intro x hx y hy s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst; subst hst; simpa using hy
  · exact (Matrix.PosDef.smul hx hs).add_posSemidef (Matrix.PosSemidef.smul hy.posSemidef ht)

/-- Strict convexity from strict supporting affine functions. -/
theorem strictConvexOn_of_support {f : Param d → ℝ} {S : Set (Param d)} (hS : Convex ℝ S)
    (L : Param d → Param d →ₗ[ℝ] ℝ) (h : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → f x + L x (y - x) < f y) :
    StrictConvexOn ℝ S f := by
  refine ⟨hS, fun x hx y hy hxy s t hs ht hst => ?_⟩
  set z := s • x + t • y with hz
  have hzS := hS hx hy hs.le ht.le hst
  have e1 : x - z = t • (x - y) := by
    rw [hz, show s = 1 - t by linarith]; module
  have e2 : y - z = -(s • (x - y)) := by
    rw [hz, show t = 1 - s by linarith]; module
  have h1 := h z hzS x hx (fun h' => by
    rw [← sub_eq_zero, e1, smul_eq_zero, sub_eq_zero] at h'; exact h'.elim ht.ne' hxy)
  have h2 := h z hzS y hy (fun h' => by
    rw [← sub_eq_zero, e2, neg_eq_zero, smul_eq_zero, sub_eq_zero] at h'; exact h'.elim hs.ne' hxy)
  rw [e1, map_smul, smul_eq_mul] at h1
  rw [e2, map_neg, map_smul, smul_eq_mul] at h2
  simp only [smul_eq_mul]
  have h3 : f z = s * f z + t * f z := by rw [← add_mul, hst, one_mul]
  rw [h3]
  nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_lt_mul_of_pos_left h2 ht]

/-- The linear functional `(v, X) ↦ wᵀ v + ½ tr(G X)`. -/
noncomputable def lin (w : Vec d) (G : Mat d) : Param d →ₗ[ℝ] ℝ where
  toFun v := inner ℝ w v.1 + (G * v.2).trace / 2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Matrix.mul_add, Matrix.trace_add]; ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- An affine function plus a quadratic in the mean and a multiple of `-log det`. Both the mirror
map and the proximal objective have this form. -/
noncomputable def gen (k : ℝ) (w c : Vec d) (G P : Mat d) (p q : ℝ) (b : Param d) : ℝ :=
  k + inner ℝ w b.1 + (G * b.2).trace / 2 + p * inner ℝ (b.1 - c) (act P (b.1 - c))
    - q * Real.log b.2.det

variable {k p q : ℝ} {w c : Vec d} {G P : Mat d}

theorem gen_expand (hP : P.PosDef) (x y : Param d) :
    gen k w c G P p q y = gen k w c G P p q x +
      lin (w + (2 * p) • act P (x.1 - c)) (G - (2 * q) • x.2⁻¹) (y - x) +
      (p * inner ℝ (y.1 - x.1) (act P (y.1 - x.1)) +
        q * (Real.log x.2.det - Real.log y.2.det + (x.2⁻¹ * (y.2 - x.2)).trace)) := by
  have e : y.1 - c = (x.1 - c) + (y.1 - x.1) := by abel
  have h := act_symm (SpectralAux.transpose_eq hP.posSemidef) (y.1 - x.1) (x.1 - c)
  simp only [gen, lin, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub]
  rw [e, AffineAux.act_add, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
    inner_smul_left, real_inner_comm (y.1 - x.1) (act P (x.1 - c)), h, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sub G, Matrix.trace_sub,
    inner_sub_right w]
  simp only [conj_trivial, smul_eq_mul]
  ring

theorem gen_support (hP : P.PosDef) (hp : 0 < p) (hq : 0 < q) {x y : Param d} (hx : x.2.PosDef)
    (hy : y.2.PosDef) (hne : y ≠ x) : gen k w c G P p q x +
      lin (w + (2 * p) • act P (x.1 - c)) (G - (2 * q) • x.2⁻¹) (y - x) < gen k w c G P p q y := by
  rw [gen_expand hP x y]
  linarith [remainder_pos hP hx hy hne hp hq]

theorem gen_strictConvexOn (hP : P.PosDef) (hp : 0 < p) (hq : 0 < q) :
    StrictConvexOn ℝ {b : Param d | b.2.PosDef} (gen k w c G P p q) :=
  strictConvexOn_of_support convex_params _ fun _ hx _ hy h => gen_support hP hp hq hx hy h

theorem shift_posDef {b : Param d} (hb : b.2.PosDef) :
    ∀ᶠ ξ : Tan d in 𝓝 0, (b.shift ξ).2.PosDef := by
  have h := HessianVariationAux.posDef_eventually (ξ := Tan.ofParam b) (by rwa [ofParam_param hb])
  have h2 : Tendsto (fun ξ : Tan d => Tan.ofParam b + ξ) (𝓝 0) (𝓝 (Tan.ofParam b)) := by
    simpa using (continuous_const.add continuous_id).tendsto (0 : Tan d) (f := fun ξ : Tan d =>
      Tan.ofParam b + ξ)
  filter_upwards [h2.eventually h] with ξ hξ
  rwa [ObjectiveAux.shift_eq hb]

theorem gen_deriv (hP : P.PosDef) {ψ : Param d → ℝ} {b : Param d} (hb : b.2.PosDef)
    (hψ : ∀ b : Param d, b.2.PosDef → ψ b = gen k w c G P p q b) :
    DifferentiableAt ℝ (fun ξ : Tan d => ψ (b.shift ξ)) 0 ∧ ∀ ξ : Tan d, paramDeriv ψ b ξ =
      lin (w + (2 * p) • act P (b.1 - c)) (G - (2 * q) • b.2⁻¹) (ξ.vec, ξ.mat) := by
  obtain ⟨L, h1, h2⟩ := logDet_shift hb
  have h3 := (quad_shift (SpectralAux.transpose_eq hP.posSemidef) b c).const_mul p
  have h4 : HasFDerivAt (fun ξ : Tan d => inner ℝ w (b.shift ξ).1) ((innerSL ℝ w).comp (vecL d)) 0 :=
    (innerSL ℝ w).hasFDerivAt.comp (0 : Tan d) ((vecL d).hasFDerivAt.const_add b.1)
  have h5 : HasFDerivAt (fun ξ : Tan d => (G * (b.shift ξ).2).trace / 2) ((2⁻¹ : ℝ) • traceL G) 0 := by
    have := (((traceL G).hasFDerivAt (x := (0 : Tan d))).const_add (G * b.2).trace).const_mul (2⁻¹ : ℝ)
    refine this.congr_of_eventuallyEq (.of_forall fun ξ => ?_)
    change (G * (b.2 + ξ.mat)).trace / 2 = 2⁻¹ * ((G * b.2).trace + (G * ξ.mat).trace)
    rw [Matrix.mul_add, Matrix.trace_add]; ring
  have h6 : HasFDerivAt (fun ξ : Tan d => ψ (b.shift ξ)) _ 0 :=
    ((((h4.const_add k).add h5).add h3).sub (h1.const_mul q)).congr_of_eventuallyEq (by
      filter_upwards [shift_posDef hb] with ξ hξ
      exact hψ _ hξ)
  refine ⟨h6.differentiableAt, fun ξ => ?_⟩
  rw [paramDeriv, h6.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, h2, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, lin, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_left, inner_smul_left, conj_trivial, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.smul_mul, Matrix.trace_smul]
  change inner ℝ w ξ.vec + 2⁻¹ * (G * ξ.mat).trace + p * (2 * inner ℝ _ ξ.vec) - _ = _
  ring

theorem mirror_eq_gen (a b : Param d) :
    mirror a b = gen 0 0 0 0 a.2⁻¹ (1 / 2) (1 / 2) b := by
  simp only [mirror, gen, inner_zero_left, Matrix.zero_mul, Matrix.trace_zero, sub_zero]
  ring

theorem prox_eq_gen {τ : ℝ} {a b : Param d} (ha : a.2.PosDef) (hb : b.2.PosDef) :
    proxObj V τ a b = gen (inner ℝ (score V a) a.1 - (meanHess V a * a.2).trace / 2
        - 1 / τ * d / 2 + (1 + 1 / τ) / 2 * Real.log a.2.det) (-score V a) a.1
      (meanHess V a + (1 / τ) • a.2⁻¹) a.2⁻¹ (1 / τ / 2) ((1 + 1 / τ) / 2) b := by
  have h1 : Real.log (b.2 * a.2⁻¹).det = Real.log b.2.det - Real.log a.2.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.log_mul hb.det_pos.ne' (inv_pos.2 ha.det_pos).ne', Real.log_inv, sub_eq_add_neg]
  rw [proxObj, h1, klDiv_law ha hb, Real.log_div hb.det_pos.ne' ha.det_pos.ne', gen]
  simp only [inner_sub_right (score V a), Matrix.mul_sub, Matrix.trace_sub, inner_neg_left,
    Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

end MirrorMapAux

open MirrorMapAux

/-- `Dψ_a(b)[(v, X)] = (C⁻¹ μ)ᵀ v - ½ tr(Σ⁻¹ X)` at `b = (μ, Σ)`. -/
theorem paramDeriv_mirror {a b : Param d} (ha : a.2.PosDef) (hb : b.2.PosDef) :
    DifferentiableAt ℝ (fun ξ : Tan d => mirror a (b.shift ξ)) 0 ∧ ∀ ξ : Tan d,
      paramDeriv (mirror a) b ξ = inner ℝ (act a.2⁻¹ b.1) ξ.vec - (b.2⁻¹ * ξ.mat).trace / 2 := by
  obtain ⟨h1, h2⟩ := gen_deriv ha.inv hb fun b _ => mirror_eq_gen a b
  refine ⟨h1, fun ξ => ?_⟩
  rw [h2]
  simp [lin]
  ring

/-- `D_{ψ_a}(b, a) = KL(ρ_b ‖ ρ_a)`. -/
theorem bregmanDiv_mirror {a b : Param d} (ha : a.2.PosDef) (hb : b.2.PosDef) :
    bregmanDiv (mirror a) b a = (klDiv (law b) (law a)).toReal := by
  have hs : (b.2 - a.2)ᵀ = b.2 - a.2 := by
    rw [Matrix.transpose_sub, SpectralAux.transpose_eq ha.posSemidef,
      SpectralAux.transpose_eq hb.posSemidef]
  have e : b.1 = a.1 + (b.1 - a.1) := by abel
  have h := act_symm (SpectralAux.transpose_eq ha.inv.posSemidef) (b.1 - a.1) a.1
  rw [bregmanDiv, (paramDeriv_mirror ha ha).2, Tan.vec_mk, Tan.mat_mk hs, klDiv_law ha hb,
    Real.log_div hb.det_pos.ne' ha.det_pos.ne', mirror, mirror, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.nonsing_inv_mul _ ha.det_pos.ne'.isUnit, Matrix.trace_one, Fintype.card_fin]
  conv_lhs => rw [e]
  rw [AffineAux.act_add, inner_add_left, inner_add_right, inner_add_right, h, add_sub_cancel_left,
    real_inner_comm (b.1 - a.1) (act a.2⁻¹ a.1)]
  linear_combination -h

/-- The Hessian of `ψ_a` at `a` is the Fisher–Rao metric (2.4). -/
theorem mirror_hessian {a : Param d} (ha : a.2.PosDef) (η : Tan d) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ζ : Tan d => paramDeriv (mirror a) (a.shift ζ) η) L 0 ∧
      ∀ ξ : Tan d, L ξ = metricInner a (ξ.vec, ξ.mat) (η.vec, η.mat) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨-, L, h1, h2⟩ := HessianVariationAux.prec_hasFDerivAt (ξ := Tan.ofParam a)
    (by rwa [ofParam_param ha])
  have h3 := shift_hasFDerivAt (F := fun b => b.2⁻¹) ha h1
  let T : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * η.mat).trace / 2
      map_add' := fun x y => by rw [Matrix.add_mul, Matrix.trace_add, add_div]
      map_smul' := fun c x => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]; rfl }
  let S : Tan d →L[ℝ] ℝ := (innerSL ℝ (act a.2⁻¹ η.vec)).comp (vecL d)
  have hs := act_symm (SpectralAux.transpose_eq ha.inv.posSemidef)
  have h4 := (S.hasFDerivAt.const_add (inner ℝ (act a.2⁻¹ a.1) η.vec)).sub
    (T.hasFDerivAt.comp (0 : Tan d) h3)
  refine ⟨_, h4.congr_of_eventuallyEq ?_, fun ξ => ?_⟩
  · filter_upwards [shift_posDef ha] with ζ hζ
    rw [(paramDeriv_mirror ha hζ).2]
    change inner ℝ (act a.2⁻¹ (a.1 + ζ.vec)) η.vec - _ =
      inner ℝ (act a.2⁻¹ a.1) η.vec + inner ℝ (act a.2⁻¹ η.vec) ζ.vec - _
    have e : inner ℝ (act a.2⁻¹ ζ.vec) η.vec = inner ℝ (act a.2⁻¹ η.vec) ζ.vec := by
      rw [real_inner_comm, hs, real_inner_comm]
    rw [AffineAux.act_add, inner_add_left, e]
    rfl
  · change inner ℝ (act a.2⁻¹ η.vec) ξ.vec - (L ξ * η.mat).trace / 2 = _
    rw [h2, HessianVariationAux.prec, ofParam_param ha, metricInner, real_inner_comm,
      Matrix.neg_mul, Matrix.trace_neg]
    simp only [Matrix.mul_assoc]
    ring

/-- The mirror map is strictly convex on `𝒜`. -/
theorem mirror_strictConvexOn {a : Param d} (ha : a.2.PosDef) :
    StrictConvexOn ℝ {b : Param d | b.2.PosDef} (mirror a) := by
  rw [show mirror a = _ from funext (mirror_eq_gen a)]
  exact gen_strictConvexOn ha.inv (by norm_num) (by norm_num)

/-- The proximal objective is strictly convex on `𝒜`. -/
theorem proxObj_strictConvexOn {τ : ℝ} (hτ : 0 < τ) {a : Param d} (ha : a.2.PosDef) :
    StrictConvexOn ℝ {b : Param d | b.2.PosDef} (proxObj V τ a) :=
  (gen_strictConvexOn ha.inv (by positivity) (by positivity)).congr
    fun _ hb => (prox_eq_gen ha hb).symm

/-- The first-order conditions of the proximal problem. -/
theorem proxObj_stationary_iff {τ : ℝ} (hτ : 0 < τ) {a b : Param d} (ha : a.2.PosDef)
    (hb : b.2.PosDef) (hV : UniformCurvature V) :
    DifferentiableAt ℝ (fun ξ : Tan d => proxObj V τ a (b.shift ξ)) 0 ∧
    (paramDeriv (proxObj V τ a) b = 0 ↔ act a.2⁻¹ (b.1 - a.1) = τ • score V a ∧
      (1 + τ) • b.2⁻¹ = a.2⁻¹ + τ • meanHess V a) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  obtain ⟨h1, h2⟩ := gen_deriv ha.inv hb fun b hb => prox_eq_gen (V := V) (τ := τ) ha hb
  set w := -score V a + (2 * (1 / τ / 2)) • act a.2⁻¹ (b.1 - a.1) with hw
  set G := meanHess V a + (1 / τ) • a.2⁻¹ - (2 * ((1 + 1 / τ) / 2)) • b.2⁻¹ with hG
  have hGs : Gᵀ = G := by
    rw [hG, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      SpectralAux.transpose_eq ha.inv.posSemidef, SpectralAux.transpose_eq hb.inv.posSemidef,
      (meanHess_isSymm h a).eq]
  have h3 (ξ : Tan d) : paramDeriv (proxObj V τ a) b ξ = inner ℝ (Tan.mk w G) ξ := by
    rw [h2, Tan.inner_def, Tan.vec_mk, Tan.mat_mk hGs]; rfl
  have e1 : w = τ⁻¹ • (act a.2⁻¹ (b.1 - a.1) - τ • score V a) := by
    rw [hw, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rw [show 2 * (1 / τ / 2) = τ⁻¹ by ring]; abel
  have e2 : G = τ⁻¹ • (a.2⁻¹ + τ • meanHess V a - (1 + τ) • b.2⁻¹) := by
    rw [hG, smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, one_div,
      show τ⁻¹ * (1 + τ) = 2 * ((1 + τ⁻¹) / 2) by field_simp; ring]
    abel
  have hτ' := inv_ne_zero hτ.ne'
  refine ⟨h1, ?_, ?_⟩
  · intro h0
    have h4 : Tan.mk w G = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← h3, h0]; rfl
    have h5 : w = 0 := congrArg Tan.vec h4
    have h6 : G = 0 := by rw [← Tan.mat_mk (u := w) hGs, h4]; rfl
    rw [e1, smul_eq_zero, sub_eq_zero] at h5
    rw [e2, smul_eq_zero, sub_eq_zero] at h6
    exact ⟨h5.resolve_left hτ', (h6.resolve_left hτ').symm⟩
  · rintro ⟨h4, h5⟩
    have h6 : w = 0 := by rw [e1, h4, sub_self, smul_zero]
    have h7 : G = 0 := by rw [e2, h5, sub_self, smul_zero]
    ext ξ
    rw [h3, h6, h7, show Tan.mk (0 : Vec d) 0 = 0 from Tan.ext rfl (Tan.mat_mk Matrix.transpose_zero),
      inner_zero_left]
    rfl

/-- The Bregman update (2.11) solves the first-order conditions, and nothing else does. -/
theorem eq_bregUpdate_iff {τ : ℝ} (hτ : 0 < τ) {a b : Param d} (ha : a.2.PosDef)
    (hb : b.2.PosDef) :
    b = bregUpdate V τ a ↔ act a.2⁻¹ (b.1 - a.1) = τ • score V a ∧
      (1 + τ) • b.2⁻¹ = a.2⁻¹ + τ • meanHess V a := by
  have hd := ha.det_pos.ne'.isUnit
  have hd' := hb.det_pos.ne'.isUnit
  have h1 : (1 + τ) ≠ 0 := by positivity
  constructor
  · intro h
    have e1 : b.1 = a.1 + τ • act a.2 (score V a) := congrArg Prod.fst h
    have e2 : b.2 = (1 + τ) • (a.2⁻¹ + τ • meanHess V a)⁻¹ := congrArg Prod.snd h
    refine ⟨?_, ?_⟩
    · rw [e1, add_sub_cancel_left, AffineAux.act_smul, ← AffineAux.act_mul,
        Matrix.nonsing_inv_mul _ hd, AffineAux.act_one]
    · have h2 : IsUnit (a.2⁻¹ + τ • meanHess V a).det := by
        rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_nonsing_inv_iff,
          Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        have h3 := hb.det_pos.ne'
        rw [e2, Matrix.det_smul] at h3
        exact right_ne_zero_of_mul h3
      have h3 : b.2 * ((1 + τ)⁻¹ • (a.2⁻¹ + τ • meanHess V a)) = 1 := by
        rw [e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1, one_smul,
          Matrix.nonsing_inv_mul _ h2]
      rw [Matrix.inv_eq_right_inv h3, smul_smul, mul_inv_cancel₀ h1, one_smul]
  · rintro ⟨h2, h3⟩
    refine Prod.ext ?_ ?_
    · change b.1 = a.1 + τ • act a.2 (score V a)
      rw [← AffineAux.act_smul, ← h2, ← AffineAux.act_mul, Matrix.mul_nonsing_inv _ hd,
        AffineAux.act_one]
      abel
    · change b.2 = (1 + τ) • (a.2⁻¹ + τ • meanHess V a)⁻¹
      rw [← h3, KappaAux.smul_inv hb.inv (by positivity), NormalAux.inv_inv' hb, smul_smul,
        mul_inv_cancel₀ h1, one_smul]

/-- The Bregman update (2.11) is the unique minimizer of the proximal objective over `𝒜`. -/
theorem bregUpdate_minimizes {τ : ℝ} (hτ : 0 < τ) {a : Param d} (ha : a.2.PosDef)
    (hV : UniformCurvature V) : (bregUpdate V τ a).2.PosDef ∧
      ∀ b : Param d, b.2.PosDef → b ≠ bregUpdate V τ a →
        proxObj V τ a (bregUpdate V τ a) < proxObj V τ a b := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have h0 : (bregUpdate V τ a).2.PosDef := (bregStep_inv ha (NormalAux.meanHess_nonneg h a) hτ).1
  refine ⟨h0, fun b hb hne => ?_⟩
  obtain ⟨h1, h2⟩ := (eq_bregUpdate_iff hτ ha h0).1 rfl
  have h3 := gen_support (k := inner ℝ (score V a) a.1 - (meanHess V a * a.2).trace / 2
      - 1 / τ * d / 2 + (1 + 1 / τ) / 2 * Real.log a.2.det) (w := -score V a) (c := a.1)
    (G := meanHess V a + (1 / τ) • a.2⁻¹) ha.inv (by positivity : 0 < 1 / τ / 2)
    (by positivity : 0 < (1 + 1 / τ) / 2) h0 hb hne
  rw [← prox_eq_gen ha h0, ← prox_eq_gen ha hb, h1, smul_smul,
    show 2 * (1 / τ / 2) * τ = 1 by field_simp, one_smul, neg_add_cancel,
    show 2 * ((1 + 1 / τ) / 2) = 1 / τ * (1 + τ) by field_simp; ring, ← smul_smul, h2, smul_add,
    smul_smul, one_div_mul_cancel hτ.ne', one_smul, add_comm (meanHess V a), sub_self] at h3
  simpa [lin] using h3

/-! ## Comparison of the two updates -/

/-- The covariance factors `f_R(λ) = e^{Δt(1-λ)}` and `f_KL(λ) = (1 + Δt) / (1 + Δt λ)`. -/
noncomputable def covFactor (u : Update) (τ l : ℝ) : ℝ :=
  match u with
  | .riemannian => Real.exp (τ * (1 - l))
  | .bregman => (1 + τ) / (1 + τ * l)

/-- Both covariance steps have the form `C₊ = C^{1/2} f_s(M) C^{1/2}` with
`M = C^{1/2} H C^{1/2}`, where `f_s` acts on the eigenvalues of `M`. -/
theorem exactUpdate_cov (hV : UniformCurvature V) (u : Update) {τ : ℝ} (hτ : 0 < τ) {a : Param d}
    (ha : a.2.PosDef) {Q : Mat d} {w : Fin d → ℝ} (h₁ : Q * Qᵀ = 1) (h₂ : Qᵀ * Q = 1)
    (hM : CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 = Q * Matrix.diagonal w * Qᵀ) :
    (exactUpdate u V τ a).2 =
      CFC.sqrt a.2 * (Q * Matrix.diagonal (fun i => covFactor u τ (w i)) * Qᵀ) * CFC.sqrt a.2 := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hd := (sqrt_posDef ha).det_pos.ne'.isUnit
  cases u
  · change CFC.sqrt a.2 * NormedSpace.exp (τ • (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)) *
      CFC.sqrt a.2 = _
    have e := exp_diag (w := fun i => τ * (1 - w i)) h₁
    rw [hM, ← RetractionAux.dg_one h₁, RetractionAux.dg_sub, RetractionAux.dg_smul]
    exact congrArg (fun X => CFC.sqrt a.2 * X * CFC.sqrt a.2) e
  · have hw (i) : 0 < 1 + τ * w i := by
      have h1 := SpectralAux.conj_posSemidef' (Matrix.nonneg_iff_posSemidef.1 (NormalAux.meanHess_nonneg h a))
        (CFC.sqrt a.2)
      rw [OptimumAux.sqrt_transpose ha, hM, SpectralAux.diag_posSemidef_iff h₂] at h1
      have := h1 i
      positivity
    have h2 : 1 + τ • (Q * Matrix.diagonal w * Qᵀ) = RetractionAux.dg Q fun i => 1 + τ * w i := by
      rw [RetractionAux.dg_smul, ← RetractionAux.dg_one h₁, eq_comm, ← sub_eq_iff_eq_add',
        RetractionAux.dg_sub]
      simp
    have h3 : (a.2⁻¹ + τ • meanHess V a) * CFC.sqrt a.2 =
        (CFC.sqrt a.2)⁻¹ * (1 + τ • (Q * Matrix.diagonal w * Qᵀ)) := by
      have h4 : a.2⁻¹ * CFC.sqrt a.2 = (CFC.sqrt a.2)⁻¹ := by
        nth_rw 1 [← sqrt_mul_sqrt ha]
        rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      rw [← hM, Matrix.add_mul, h4, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
        Matrix.mul_assoc (CFC.sqrt a.2), Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.smul_mul]
    have h5 : (a.2⁻¹ + τ • meanHess V a)⁻¹ =
        CFC.sqrt a.2 * RetractionAux.dg Q (fun i => (1 + τ * w i)⁻¹) * CFC.sqrt a.2 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, h2, Matrix.mul_assoc (CFC.sqrt a.2)⁻¹,
        RetractionAux.dg_mul h₂]
      simp only [mul_inv_cancel₀ (hw _).ne']
      rw [RetractionAux.dg_one h₁, Matrix.mul_one, Matrix.nonsing_inv_mul _ hd]
    change (1 + τ) • (a.2⁻¹ + τ • meanHess V a)⁻¹ = _
    rw [h5, ← Matrix.smul_mul, ← Matrix.mul_smul, RetractionAux.dg_smul]
    rfl

/-- For `λ > 0` both factors are positive for every step size. -/
theorem covFactor_pos (u : Update) {τ l : ℝ} (hτ : 0 < τ) (hl : 0 < l) : 0 < covFactor u τ l := by
  cases u
  · exact Real.exp_pos _
  · exact div_pos (by positivity) (by positivity)

/-- Both factors agree to first order with the explicit Euler factor `1 + Δt (1 - λ)`. -/
theorem covFactor_first_order (u : Update) (l : ℝ) :
    (fun τ => covFactor u τ l - (1 + τ * (1 - l))) =o[𝓝 0] fun τ => τ := by
  have key : HasDerivAt (fun τ => covFactor u τ l) (1 - l) 0 := by
    cases u
    · simpa [covFactor] using ((hasDerivAt_id (0 : ℝ)).mul_const (1 - l)).exp
    · have := ((hasDerivAt_id (0 : ℝ)).const_add 1).div
        (((hasDerivAt_id (0 : ℝ)).mul_const l).const_add 1) (by simp)
      exact (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun x => rfl)
  have h0 : covFactor u 0 l = 1 := by cases u <;> simp [covFactor]
  have := hasDerivAt_iff_isLittleO_nhds_zero.1 key
  simpa [h0, sub_sub] using this

/-- The Bregman update averages curvature in precision coordinates. -/
theorem bregUpdate_precision (hV : UniformCurvature V) {τ : ℝ} (hτ : 0 < τ) {a : Param d}
    (ha : a.2.PosDef) :
    (bregUpdate V τ a).2⁻¹ = (1 + τ)⁻¹ • (a.2⁻¹ + τ • meanHess V a) := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  exact (bregStep_inv ha (NormalAux.meanHess_nonneg h a) hτ).2

/-- For every `C²` potential, convex or not, the Riemannian covariance step is positive definite for
every step size. -/
theorem riemUpdate_posDef (hV : ContDiff ℝ 2 V) (τ : ℝ) {a : Param d} (ha : a.2.PosDef) :
    (riemUpdate V τ a).2.PosDef := by
  refine riemStep_posDef (m := a.1) ha ?_
  ext i j
  exact MeasureTheory.integral_congr_ae (.of_forall fun θ => (hV.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _)

/-- For any symmetric `H`, as for nonconvex potentials, the Bregman covariance step is positive
definite exactly when `C⁻¹ + Δt H ≻ 0`. The Riemannian step always is, by `riemUpdate_posDef`. -/
theorem bregStep_posDef_iff {τ : ℝ} (hτ : 0 < τ) (g : Vec d) (H : Mat d) (a : Param d) :
    (bregStep τ g H a).2.PosDef ↔ (a.2⁻¹ + τ • H).PosDef := by
  have h1 : 0 < 1 + τ := by positivity
  constructor
  · intro h
    have h2 := (h.smul (inv_pos.2 h1))
    simp only [bregStep, smul_smul, inv_mul_cancel₀ h1.ne', one_smul] at h2
    exact Matrix.posDef_inv_iff.1 h2
  · exact fun h => h.inv.smul h1

end FisherRaoGVI
