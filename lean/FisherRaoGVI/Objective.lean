module

public import FisherRaoGVI.Complements

/-! # Section 2.1 and 2.2: the differential of the objective, its Fisher–Rao gradient, the
stationarity conditions and compact sublevel sets -/

@[expose] public section

open Filter Topology
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- The point `a + (u, U)` for a tangent vector `(u, U) ∈ ℝᵈ × Sym(d)`. -/
def Param.shift (a : Param d) (ξ : Tan d) : Param d := (a.1 + ξ.vec, a.2 + ξ.mat)

namespace ObjectiveAux

theorem shift_eq {a : Param d} (ha : a.2.PosDef) (ξ : Tan d) :
    a.shift ξ = (Tan.ofParam a + ξ).param := by
  have : (a.2 - 1)ᵀ = a.2 - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, SpectralAux.transpose_eq ha.posSemidef]
  refine Prod.ext rfl ?_
  simp only [Param.shift, Tan.param, Tan.ofParam, Tan.mat_add, Tan.mat_mk this]
  abel

theorem trace_act (C : Mat d) (hC : C.PosDef) (g u : Vec d) :
    inner ℝ (act C g) (act C⁻¹ u) = inner ℝ g u := by
  rw [AffineAux.inner_act, SpectralAux.transpose_eq hC.inv.posSemidef, ← AffineAux.act_mul,
    Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit, AffineAux.act_one]

theorem metricSq_eq_zero {a : Param d} (ha : a.2.PosDef) {u : Vec d} {U : Mat d}
    (h : metricSq a u U = 0) : u = 0 ∧ U = 0 := by
  have h1 : 0 ≤ inner ℝ u (act a.2⁻¹ u) :=
    (SpectralAux.posSemidef_iff_inner (SpectralAux.transpose_eq ha.inv.posSemidef)).1
      ha.inv.posSemidef u
  have h2 := frobSq_nonneg ((CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹)
  rw [metricSq] at h
  constructor
  · obtain ⟨c, C, -, hC, -, h3⟩ := KappaAux.exists_bounds ha.inv
    have h4 := (smul_one_le_iff (posDef_isSymm (ha.inv.smul hC))).1 (by rwa [one_smul]) u
    rw [HessianVariationAux.smul_act, inner_smul_right, show inner ℝ u (act a.2⁻¹ u) = 0 by linarith]
      at h4
    simpa using h4
  · have h3 := OptimumAux.eq_zero_of_frobSq (le_antisymm (by linarith) h2)
    have hR := (sqrt_posDef ha).det_pos.ne'.isUnit
    have h4 := congrArg (fun M => CFC.sqrt a.2 * M * CFC.sqrt a.2) h3
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul] at h4
    rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one] at h4

end ObjectiveAux

open ObjectiveAux

/-- Bonnet and Price: `Dℰ(a)[(u, U)] = -gᵀu + ½ tr((H - C⁻¹) U)`, as a Fréchet derivative on
`ℝᵈ × Sym(d)`. -/
theorem objective_differential (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (fun ξ => objective V (a.shift ξ)) L 0 ∧
      ∀ ξ, L ξ = -inner ℝ (score V a) ξ.vec + ((meanHess V a - a.2⁻¹) * ξ.mat).trace / 2 := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have e : (Tan.ofParam a).param = a := by simpa [Param.shift] using (shift_eq ha 0).symm
  have h1 := HessianVariationAux.objT_hasGradientAt h (ξ := Tan.ofParam a) (by rwa [e])
  have h2 : HasFDerivAt (fun ξ : Tan d => Tan.ofParam a + ξ) (ContinuousLinearMap.id ℝ (Tan d)) 0 :=
    (hasFDerivAt_id _).const_add _
  have h3 := HasFDerivAt.comp (0 : Tan d) (by simpa using h1.hasFDerivAt) h2
  refine ⟨_, h3.congr_of_eventuallyEq (.of_forall fun ξ => by simp [shift_eq ha,
    objT]), fun ξ => ?_⟩
  have h4 := HessianVariationAux.JJ_mat h (Tan.ofParam a)
  rw [HessianVariationAux.prec, e] at h4
  have h5 : (HessianVariationAux.JJ V (Tan.ofParam a)).vec = -score V a := by
    simp [HessianVariationAux.JJ, e]
  simp [Tan.inner_def, h4, h5]

/-- `grad ℰ(a) = (-C g, C H C - C)` represents the differential in the metric (2.4). -/
theorem gradient_represents {a : Param d} (ha : a.2.PosDef) (ξ : Tan d) :
    metricInner a (gradOf a (score V a) (meanHess V a)) (ξ.vec, ξ.mat) =
      -inner ℝ (score V a) ξ.vec + ((meanHess V a - a.2⁻¹) * ξ.mat).trace / 2 := by
  have h1 := Matrix.nonsing_inv_mul _ ha.det_pos.ne'.isUnit
  have h2 := Matrix.mul_nonsing_inv _ ha.det_pos.ne'.isUnit
  have h3 : a.2⁻¹ * (a.2 * meanHess V a * a.2 - a.2) * (a.2⁻¹ * ξ.mat) =
      (meanHess V a - a.2⁻¹) * ξ.mat := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc _ a.2, h2, Matrix.mul_one]
  simp only [metricInner, gradOf, h3, inner_neg_left, trace_act _ ha]

/-- The metric is nondegenerate, so the gradient is the only representative. -/
theorem gradient_unique {a : Param d} (ha : a.2.PosDef) {ζ : Tan d}
    (h : ∀ ξ : Tan d, metricInner a (ζ.vec, ζ.mat) (ξ.vec, ξ.mat) =
      -inner ℝ (score V a) ξ.vec + ((meanHess V a - a.2⁻¹) * ξ.mat).trace / 2)
    (hV : UniformCurvature V) : (ζ.vec, ζ.mat) = gradOf a (score V a) (meanHess V a) := by
  obtain ⟨α, β, hN⟩ := AffineAux.normalized hV
  set G := gradOf a (score V a) (meanHess V a) with hG
  have hs : (ζ.mat - G.2)ᵀ = ζ.mat - G.2 := by
    simp only [hG, gradOf, Matrix.transpose_sub, Matrix.transpose_mul, ζ.mat_transpose,
      SpectralAux.transpose_eq ha.posSemidef, (meanHess_isSymm hN a).eq, Matrix.mul_assoc]
  have h1 := h (Tan.mk (ζ.vec - G.1) (ζ.mat - G.2))
  rw [← gradient_represents ha, Tan.vec_mk, Tan.mat_mk hs, ← sub_eq_zero, ← hG] at h1
  have h2 : metricInner a (ζ.vec - G.1, ζ.mat - G.2) (ζ.vec - G.1, ζ.mat - G.2) = 0 := by
    rw [← h1]
    simp only [metricInner, inner_sub_left, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    ring
  rw [metricInner_self ha _ hs] at h2
  obtain ⟨h3, h4⟩ := metricSq_eq_zero ha h2
  exact Prod.ext (sub_eq_zero.1 h3) (sub_eq_zero.1 h4)

/-- The conditions (2.7) characterize the optimizer. -/
theorem isOptimal_iff_stationary (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    IsOptimal V a ↔ score V a = 0 ∧ a.2⁻¹ = meanHess V a := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  refine ⟨optimal_stationary h, fun ⟨h1, h2⟩ => ⟨ha, fun b hb => ?_⟩⟩
  obtain ⟨opt, ho⟩ := exists_optimal h
  obtain ⟨u, hu, hu'⟩ := KappaAux.exists_upper (posDef_isSymm ha)
  obtain ⟨c, C, hc, hC, -, h3⟩ := KappaAux.exists_bounds ha
  have h4 : C⁻¹ • (1 : Mat d) ≤ a.2 := by
    have := KappaAux.smul_mono (inv_pos.2 hC).le h3
    rwa [smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at this
  have h5 := gradient_domination h ho (inv_pos.2 hC) (le_max_left α⁻¹ u) h4
    (hu'.trans (NormalAux.smul_one_mono (le_max_right _ _)))
  have h6 : gradNormSq V a = 0 := by
    have hR := (sqrt_posDef ha).det_pos.ne'.isUnit
    have h7 : CFC.sqrt a.2 * a.2⁻¹ * CFC.sqrt a.2 = 1 := by
      conv_lhs => rw [← sqrt_mul_sqrt ha]
      rw [sqrt_mul_sqrt ha, ← sqrt_mul_sqrt ha, Matrix.mul_inv_rev, sqrt_mul_sqrt ha,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.one_mul, Matrix.nonsing_inv_mul _ hR]
    rw [gradNormSq, h1, ← h2, h7]
    simp [OptimumAux.frobSq_zero]
  rw [h6] at h5
  have h7 : gap V opt a ≤ 0 := by
    refine nonpos_of_mul_nonpos_right h5 ?_
    have := h.pos
    positivity
  have := ho.le b hb
  rw [gap] at h7
  linarith

/-- The sublevel sets of the objective in `𝒜` are compact. -/
theorem isCompact_sublevel (hV : UniformCurvature V) (c : ℝ) :
    IsCompact {a : Param d | a.2.PosDef ∧ objective V a ≤ c} := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hα := h.pos
  obtain ⟨c₀, hc₀⟩ := OptimumAux.pot_lower h
  obtain ⟨K, hK⟩ := OptimumAux.logdet_upper (d := d) (c := α / 2) (by positivity)
  obtain ⟨k, hk⟩ := objective_eq_energy h
  have hdet {ε : ℝ} (hε : 0 < ε) {S : Mat d} (hS : ε ≤ (S * Sᵀ).det) : S.det ≠ 0 := by
    intro h0
    simp [h0] at hS
    linarith
  let 𝒦 := {p : Vec d × Mat d | ‖p.1‖ ^ 2 + frobSq p.2 ≤ 4 / α * (c - k - c₀ + K / 2) ∧
    Real.exp (2 * (c₀ - (c - k))) ≤ (p.2 * p.2ᵀ).det}
  have hbox : IsCompact 𝒦 := OptimumAux.isCompact_box _ _
  have hcont : ContinuousOn (fun p : Vec d × Mat d =>
      OptimumAux.pot V p - Real.log (p.2 * p.2ᵀ).det / 2) 𝒦 := by
    refine (OptimumAux.continuous_pot h).continuousOn.sub (ContinuousOn.div_const ?_ 2)
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    exact ((Real.exp_pos _).trans_le hp.2).ne'
  have himg := (hcont.preimage_isClosed_of_isClosed hbox.isClosed (isClosed_Iic (a := c - k)))
  have hc : IsCompact _ := hbox.of_isClosed_subset himg Set.inter_subset_left
  convert hc.image (f := fun p : Vec d × Mat d => ((p.1, p.2 * p.2ᵀ) : Param d)) (by fun_prop)
    using 1
  ext a
  constructor
  · rintro ⟨ha, hle⟩
    have hd := (sqrt_posDef ha).det_pos.ne'
    have e := OptimumAux.sqrt_mul_transpose ha
    refine ⟨(a.1, CFC.sqrt a.2), ⟨⟨?_, ?_⟩, ?_⟩, by simp only [e]⟩
    all_goals
      have h1 := hc₀ (a.1, CFC.sqrt a.2)
      have h2 := hK _ hd
      have h3 : 0 ≤ α / 4 * ‖a.1‖ ^ 2 := by positivity
      have h4 : 0 ≤ α / 2 * frobSq (CFC.sqrt a.2) := mul_nonneg (by positivity) (frobSq_nonneg _)
      have h5 : OptimumAux.pot V (a.1, CFC.sqrt a.2)
          - Real.log (CFC.sqrt a.2 * (CFC.sqrt a.2)ᵀ).det / 2 ≤ c - k := by
        rw [hk a ha, energy] at hle
        rw [OptimumAux.pot, e]
        linarith
      simp only at h1 h2 h5
    · have h6 : α / 4 * (‖a.1‖ ^ 2 + frobSq (CFC.sqrt a.2)) ≤ c - k - c₀ + K / 2 := by linarith
      calc ‖a.1‖ ^ 2 + frobSq (CFC.sqrt a.2)
          = 4 / α * (α / 4 * (‖a.1‖ ^ 2 + frobSq (CFC.sqrt a.2))) := by field_simp
        _ ≤ _ := by gcongr
    · rw [← Real.le_log_iff_exp_le (OptimumAux.factor_posDef hd).det_pos]
      linarith
    · exact h5
  · rintro ⟨p, ⟨⟨-, hp⟩, hp'⟩, rfl⟩
    have hpos := OptimumAux.factor_posDef (hdet (Real.exp_pos _) hp)
    refine ⟨hpos, ?_⟩
    rw [hk _ hpos, energy]
    have : OptimumAux.pot V p - Real.log (p.2 * p.2ᵀ).det / 2 ≤ c - k := hp'
    rw [OptimumAux.pot] at this
    linarith

end FisherRaoGVI
