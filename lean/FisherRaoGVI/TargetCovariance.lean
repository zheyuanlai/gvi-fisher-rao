module

public import FisherRaoGVI.BrascampLieb
public import FisherRaoGVI.ConditionNumbers
public import FisherRaoGVI.Main
public import FisherRaoGVI.LocalSpectral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Tactic

/-! # The target covariance as a reference: end of Section 2.5

The chain `β_P⁻¹ P ≼ (E_π ∇²V)⁻¹ ≼ Σ_π ≼ E_π[(∇²V)⁻¹] ≼ α_P⁻¹ P` for `Σ_π = Cov_π(θ)`, and the
comparisons of `κ_π = κ_{Σ_π}` with `κ_P`, `κ_⋆` and `κ_aff`. -/

@[expose] public section

open MeasureTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

/-- The mean `E_π θ` of the target. -/
noncomputable def targetMean (V : Vec d → ℝ) : Vec d := ∫ θ, θ ∂target V

/-- The target covariance `Σ_π = Cov_π(θ)`, entry by entry. -/
noncomputable def targetCovariance (V : Vec d → ℝ) : Mat d :=
  Matrix.of fun i j => ∫ θ, (θ - targetMean V) i * (θ - targetMean V) j ∂target V

/-- `E_π[∇²V]`, entry by entry. -/
noncomputable def targetMeanHess (V : Vec d → ℝ) : Mat d :=
  Matrix.of fun i j => ∫ θ, hess V θ i j ∂target V

/-- `E_π[(∇²V)⁻¹]`, entry by entry. -/
noncomputable def targetMeanInvHess (V : Vec d → ℝ) : Mat d :=
  Matrix.of fun i j => ∫ θ, (hess V θ)⁻¹ i j ∂target V

namespace TargetCovarianceAux

open BrascampLiebAux

/-- Quadratic form of an entrywise mean. -/
theorem inner_mean {μ : Measure (Vec d)} {A : Vec d → Mat d}
    (hA : ∀ i j, Integrable (fun θ => A θ i j) μ) (v : Vec d) :
    Integrable (fun θ => inner ℝ v (act (A θ) v)) μ ∧
      inner ℝ v (act (Matrix.of fun i j => ∫ θ, A θ i j ∂μ) v) =
        ∫ θ, inner ℝ v (act (A θ) v) ∂μ := by
  have e : ∀ M : Mat d, inner ℝ v (act M v) = ∑ i, ∑ j, v i * v j * M i j := fun M => by
    simp only [PiLp.inner_apply, AffineAux.act_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j, Integrable (fun θ => v i * v j * A θ i j) μ := fun i j => (hA i j).const_mul _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

theorem le_iff_inner {A B : Mat d} (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ v : Vec d, inner ℝ v (act A v) ≤ inner ℝ v (act B v) := by
  rw [Matrix.le_iff, SpectralAux.posSemidef_iff_inner (hB.sub hA)]
  refine forall_congr' fun v => ?_
  rw [show act (B - A) v = act B v - act A v by simp [act], inner_sub_right, sub_nonneg]

/-- Loewner bounds pass to entrywise means. -/
theorem mean_bounds {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {A : Vec d → Mat d}
    (hA : ∀ i j, Integrable (fun θ => A θ i j) μ) (hs : ∀ θ, (A θ).IsSymm) {L U : Mat d}
    (hL : L.IsSymm) (hU : U.IsSymm) (h : ∀ θ, L ≤ A θ ∧ A θ ≤ U) :
    L ≤ Matrix.of (fun i j => ∫ θ, A θ i j ∂μ) ∧ Matrix.of (fun i j => ∫ θ, A θ i j ∂μ) ≤ U := by
  have hm : (Matrix.of fun i j => ∫ θ, A θ i j ∂μ).IsSymm := by
    ext i j; exact integral_congr_ae (.of_forall fun θ => (hs θ).apply i j)
  rw [le_iff_inner hL hm, le_iff_inner hm hU]
  constructor <;> intro v <;> obtain ⟨h1, h2⟩ := inner_mean hA v <;> rw [h2]
  · simpa using integral_mono (integrable_const _) h1 fun θ =>
      (le_iff_inner hL (hs θ)).1 (h θ).1 v
  · simpa using integral_mono h1 (integrable_const _) fun θ =>
      (le_iff_inner (hs θ) hU).1 (h θ).2 v

/-- Integration by parts under the target. -/
theorem ibp (h : Normalized V α β) {p : Vec d → ℝ} {p' : Vec d → Vec d →L[ℝ] ℝ} (hp : Lip p p')
    (w : Vec d) : ∫ θ, p θ * fderiv ℝ V θ w ∂target V = ∫ θ, p' θ w ∂target V := by
  have hP := pot_of h
  obtain ⟨hc, L, hL⟩ := hp.apply_bdd w
  have i1 := hP.integrable volume (hp.quad_mul (hP.lip w))
  have i2 := hP.integrable volume (Quad.of_bdd hc hL)
  have hd : ∀ θ, HasFDerivAt (fun θ => Real.exp (-V θ)) (Real.exp (-V θ) • -fderiv ℝ V θ) θ :=
    fun θ => (hP.d1 θ).neg.exp
  have e1 : ∀ θ, fderiv ℝ p θ = p' θ := fun θ => (hp.d θ).fderiv
  have e2 : ∀ θ, fderiv ℝ (fun θ => Real.exp (-V θ)) θ w =
      -(fderiv ℝ V θ w * Real.exp (-V θ)) := fun θ => by
    rw [(hd θ).fderiv]; simp [mul_comm]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Vec d)))
    (f := p) (g := fun θ => Real.exp (-V θ)) (v := w) (by simpa only [e1] using i2)
    (by simp only [e2, mul_neg, ← mul_assoc]; exact i1.neg) (hP.integrable volume hp.quad)
    (fun θ _ => (hp.d θ).differentiableAt) fun θ _ => (hd θ).differentiableAt
  simp only [e1, e2, mul_neg, integral_neg, neg_inj, ← mul_assoc] at key
  rw [integral_target h, integral_target h, key]

theorem integrable_id (h : Normalized V α β) : Integrable (fun θ : Vec d => θ) (target V) := by
  refine (integrable_target h (φ := fun θ : Vec d => ‖θ‖) ⟨continuous_norm, 1, fun θ => ?_⟩).mono'
    continuous_id.aestronglyMeasurable (.of_forall fun θ => le_rfl)
  rw [abs_of_nonneg (norm_nonneg θ)]
  nlinarith [norm_nonneg θ]

theorem lip_centered (V : Vec d → ℝ) (v : Vec d) :
    Lip (fun θ : Vec d => inner ℝ v (θ - targetMean V)) fun _ => innerSL ℝ v :=
  ⟨fun x => (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const _), continuous_const,
    ‖innerSL ℝ v‖, fun _ => le_rfl⟩

/-- `⟨v, Σ_π v⟩ = Var_π⟨v, θ⟩`. -/
theorem inner_targetCovariance (h : Normalized V α β) (v : Vec d) :
    inner ℝ v (act (targetCovariance V) v) =
      ∫ θ, inner ℝ v (θ - targetMean V) ^ 2 ∂target V := by
  have hA : ∀ i j, Integrable (fun θ : Vec d => (Matrix.of fun i j =>
      (θ - targetMean V) i * (θ - targetMean V) j : Mat d) i j) (target V) := fun i j => by
    have := (lip_centered V (EuclideanSpace.single i 1)).quad_mul
      (lip_centered V (EuclideanSpace.single j 1))
    simpa [EuclideanSpace.inner_single_left] using integrable_target h this
  refine (inner_mean hA v).2.trans (integral_congr_ae (.of_forall fun θ => ?_))
  simp only [PiLp.inner_apply, AffineAux.act_apply, RCLike.inner_apply, conj_trivial, sq,
    Matrix.of_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem targetCovariance_isSymm (V : Vec d → ℝ) : (targetCovariance V).IsSymm := by
  ext i j; exact integral_congr_ae (.of_forall fun θ => mul_comm _ _)

theorem integrable_hess_inv (h : Normalized V α β) (i j : Fin d) :
    Integrable (fun θ => (hess V θ)⁻¹ i j) (target V) := by
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  refine Integrable.of_bound ((hess_inv_continuous h).matrix_elem i j).aestronglyMeasurable
    √(d * α⁻¹ ^ 2) (.of_forall fun θ => ?_)
  exact KappaAux.entry_bound (Matrix.nonneg_iff_posSemidef.2 (hess_posDef h θ).inv.posSemidef)
    (CovarianceAux.inv_le (inv_pos.2 h.pos) (by rw [inv_inv]; exact (h.bounds θ).1)) i j

/-- Bounds relative to `P` for the two means of the Hessian. -/
theorem mean_hess_bounds {μ : Measure (Vec d)} [IsProbabilityMeasure μ] (h : Normalized V α β)
    {P : Mat d} (hP : P.PosDef) {a b : ℝ} (hc : CurvatureBounds V P a b) :
    a • P⁻¹ ≤ Matrix.of (fun i j => ∫ θ, hess V θ i j ∂μ) ∧
      Matrix.of (fun i j => ∫ θ, hess V θ i j ∂μ) ≤ b • P⁻¹ :=
  mean_bounds (fun i j => ExpansionAux.integrable_hess h i j μ) h.hess_isSymm
    ((posDef_isSymm hP.inv).smul a) ((posDef_isSymm hP.inv).smul b) hc

/-- `c P⁻¹ ≼ M` gives `M⁻¹ ≼ c⁻¹ P`, and conversely. -/
theorem inv_smul_inv {P : Mat d} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • P⁻¹)⁻¹ = c⁻¹ • P := by
  rw [KappaAux.smul_inv hP.inv hc, CovarianceAux.inv_inv' hP]

/-- The second inequality: Cauchy–Schwarz and the two integrations by parts. -/
theorem inv_meanHess_le (h : Normalized V α β) (hM : (targetMeanHess V).PosDef) :
    (targetMeanHess V)⁻¹ ≤ targetCovariance V := by
  have hP := pot_of h
  rw [le_iff_inner (posDef_isSymm hM.inv) (targetCovariance_isSymm V)]
  intro v
  set w := act (targetMeanHess V)⁻¹ v with hw
  have l1 := lip_centered V v
  have l2 := hP.lip w
  have i1 := integrable_target h (l1.quad_mul l1)
  have i2 := integrable_target h (l1.quad_mul l2)
  have i3 := integrable_target h (l2.quad_mul l2)
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  have e1 : ∫ θ, inner ℝ v (θ - targetMean V) * fderiv ℝ V θ w ∂target V = inner ℝ v w := by
    rw [ibp h l1 w]; simp
  have e2 : ∫ θ, fderiv ℝ V θ w * fderiv ℝ V θ w ∂target V = inner ℝ v w := by
    rw [ibp h l2 w]
    have h1 := (inner_mean (fun i j => ExpansionAux.integrable_hess h i j (target V)) w).2
    have h2 : act (targetMeanHess V) w = v :=
      AffineAux.act_act_inv ((Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit) v
    change inner ℝ w (act (targetMeanHess V) w) = _ at h1
    rw [h2, real_inner_comm] at h1
    rw [h1]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [ContinuousLinearMap.flip_apply]
    rw [TaylorAux.hess_quad, act, Matrix.inner_toEuclideanCLM]
  have key : 0 ≤ ∫ θ, (inner ℝ v (θ - targetMean V) * inner ℝ v (θ - targetMean V) -
      2 * (inner ℝ v (θ - targetMean V) * fderiv ℝ V θ w) +
        fderiv ℝ V θ w * fderiv ℝ V θ w) ∂target V :=
    integral_nonneg fun θ => by
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (inner ℝ v (θ - targetMean V) - fderiv ℝ V θ w)]
  have e3 := integral_add (i1.sub (i2.const_mul 2)) i3
  simp only [Pi.sub_apply] at e3
  rw [e3, integral_sub i1 (i2.const_mul 2), integral_const_mul, e1, e2] at key
  rw [inner_targetCovariance h]
  simp only [sq]
  linarith

/-- The third inequality: Brascamp–Lieb for linear functions. -/
theorem targetCovariance_le (hV : UniformCurvature V) (h : Normalized V α β) :
    targetCovariance V ≤ targetMeanInvHess V := by
  have hs : (targetMeanInvHess V).IsSymm := by
    ext i j
    exact integral_congr_ae (.of_forall fun θ => (posDef_isSymm (hess_posDef h θ).inv).apply i j)
  rw [le_iff_inner (targetCovariance_isSymm V) hs]
  intro v
  have e1 : ∀ θ : Vec d, HasGradientAt (fun θ : Vec d => inner ℝ v θ) v θ := fun θ =>
    (innerSL ℝ v).hasFDerivAt
  have h1 := brascamp_lieb hV (f := fun θ => inner ℝ v θ) (innerSL ℝ v).contDiff
    (L := ‖innerSL ℝ v‖) fun θ => ((innerSL ℝ v).hasFDerivAt.fderiv ▸ le_rfl)
  simp only [(e1 _).gradient, integral_inner (integrable_id h) v, ← inner_sub_right] at h1
  rw [inner_targetCovariance h]
  exact h1.trans_eq (inner_mean (integrable_hess_inv h) v).2.symm

variable [NeZero d]

/-- A reference between `β_P⁻¹ P` and `α_P⁻¹ P` has condition number at most `κ_P²`. -/
theorem kappaRel_le_sq (hV : UniformCurvature V) {P Q : Mat d} (hP : P.PosDef) (hQ : Q.PosDef)
    (h1 : (betaRel V P)⁻¹ • P ≤ Q) (h2 : Q ≤ (alphaRel V P)⁻¹ • P) :
    kappaRel V Q ≤ kappaRel V P ^ 2 := by
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  obtain ⟨m1, m2, m3⟩ := KappaAux.extremes hV hQ
  have hβ := hα.trans_le hαβ
  have h1' := inv_anti (hP.smul (inv_pos.2 hβ)) h1
  have h2' := inv_anti hQ h2
  rw [KappaAux.smul_inv hP (inv_pos.2 hβ), inv_inv] at h1'
  rw [KappaAux.smul_inv hP (inv_pos.2 hα), inv_inv] at h2'
  have l1 : alphaRel V P / betaRel V P ≤ alphaRel V Q := m1.2 fun θ => by
    rw [div_eq_mul_inv, mul_smul]
    refine le_trans ?_ (hb θ).1
    refine KappaAux.smul_mono hα.le ?_
    simpa [smul_smul, hβ.ne'] using KappaAux.smul_mono (inv_pos.2 hβ).le h1'
  have l2 : betaRel V Q ≤ betaRel V P / alphaRel V P := m2.2 fun θ => by
    rw [div_eq_mul_inv, mul_smul]
    refine (hb θ).2.trans ?_
    refine KappaAux.smul_mono hβ.le ?_
    simpa [smul_smul, hα.ne'] using KappaAux.smul_mono (inv_pos.2 hα).le h2'
  calc kappaRel V Q ≤ (betaRel V P / alphaRel V P) / (alphaRel V P / betaRel V P) :=
        div_le_div₀ (by positivity) l2 (by positivity) l1
    _ = kappaRel V P ^ 2 := by rw [kappaRel]; field_simp

/-- The optimality condition gives `β_P⁻¹ P ≼ C⋆ ≼ α_P⁻¹ P`, hence `κ_⋆ ≤ κ_P²`. -/
theorem kappa_star_le (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {P : Mat d} (hP : P.PosDef) : kappaRel V opt.2 ≤ kappaRel V P ^ 2 := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  have hβ := hα.trans_le hαβ
  have hC := ho.posDef
  have hprob : IsProbabilityMeasure (law opt) := by unfold law; infer_instance
  obtain ⟨h1, h2⟩ := mean_hess_bounds (μ := law opt) h hP hb
  change _ ≤ meanHess V opt at h1
  change meanHess V opt ≤ _ at h2
  rw [← (optimal_stationary h ho).2] at h1 h2
  have h1' := inv_anti (hP.inv.smul hα) h1
  have h2' := inv_anti hC.inv h2
  rw [inv_smul_inv hP hα, CovarianceAux.inv_inv' hC] at h1'
  rw [inv_smul_inv hP hβ, CovarianceAux.inv_inv' hC] at h2'
  exact kappaRel_le_sq hV hP hC h2' h1'

end TargetCovarianceAux

open TargetCovarianceAux BrascampLiebAux

/-- The integration by parts identities `E_π[(θ - E_π θ) ∇Vᵀ] = I` and
`E_π[∇V ∇Vᵀ] = E_π[∇²V]`, entry by entry. -/
theorem target_stein (hV : UniformCurvature V) (i j : Fin d) :
    ∫ θ, (θ - targetMean V) i * gradient V θ j ∂target V = (1 : Mat d) i j ∧
      ∫ θ, gradient V θ i * gradient V θ j ∂target V = targetMeanHess V i j := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  have h1 := ibp h (lip_centered V (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  have h2 := ibp h ((pot_of h).lip (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  simp only [TaylorAux.gradient_entry]
  constructor
  · simpa [EuclideanSpace.inner_single_left, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  · exact h2.trans (integral_congr_ae (.of_forall fun θ => TaylorAux.symm h θ _ _))

namespace TargetCovarianceAux

theorem targetMeanHess_posDef (h : Normalized V α β) : (targetMeanHess V).PosDef := by
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  have h1 : α • (1 : Mat d)⁻¹ ≤ targetMeanHess V := (mean_hess_bounds h Matrix.PosDef.one
    (b := β) fun θ => by simpa using h.bounds θ).1
  rw [inv_one] at h1
  simpa using (CovarianceAux.smul_one_posDef h.pos).add_posSemidef (Matrix.le_iff.1 h1)

end TargetCovarianceAux

/-- `Σ_π ≻ 0`. -/
theorem targetCovariance_posDef (hV : UniformCurvature V) : (targetCovariance V).PosDef := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have hM := targetMeanHess_posDef h
  simpa using hM.inv.add_posSemidef (Matrix.le_iff.1 (inv_meanHess_le h hM))

variable [NeZero d]

namespace TargetCovarianceAux

/-- A Gaussian target has constant Hessian `C⁻¹`. -/
theorem hess_of_gaussian (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (e : target V = law a) (θ : Vec d) : hess V θ = a.2⁻¹ := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  obtain ⟨c, hc⟩ := KLAux.stdG_density d
  have hVc := h.contDiff.continuous
  set S := CFC.sqrt a.2 with hS
  have hu : IsUnit S.det := (KLAux.det_sqrt ha).1.ne'.isUnit
  set l := Real.log (∫ x, Real.exp (-V x))
  have hq : ∀ x, V x = -KLAux.logDens c a x - l := fun x => by
    have hl : Continuous (KLAux.logDens c a) := by
      have := ExpansionAux.act_continuous (CFC.sqrt a.2)⁻¹
      unfold KLAux.logDens
      fun_prop
    have e1 := (KLAux.target_density h).2.symm.trans (e.trans (KLAux.law_density hc ha))
    rw [withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at e1
    replace e1 := congrFun ((Continuous.ae_eq_iff_eq volume
      (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x => Real.exp (-V x - l)))
      (ENNReal.continuous_ofReal.comp
        (by fun_prop : Continuous fun x => Real.exp (KLAux.logDens c a x)))).1 e1) x
    have := Real.exp_injective
      ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 e1)
    linarith
  have hW : ∀ z, pullV V S a.1 z = (c + Real.log S.det - l) + inner ℝ (0 : Vec d) z +
      ‖z‖ ^ 2 / 2 := fun z => by
    rw [pullV, hq, hS, KLAux.logDens_affine c ha, inner_zero_left]; ring
  have h1 := LocalSpectralAux.hess_quad (normalized_pull hV ha a.1) hW (act S⁻¹ (θ - a.1))
  rw [hess_pullV h.contDiff, AffineAux.act_act_inv hu, add_sub_cancel,
    show Sᵀ = S from posDef_isSymm (sqrt_posDef ha)] at h1
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← sqrt_mul_sqrt ha, mul_assoc]
  exact mul_eq_one_comm.1 h1

end TargetCovarianceAux

/-- `β_P⁻¹ P ≼ (E_π ∇²V)⁻¹ ≼ Σ_π ≼ E_π[(∇²V)⁻¹] ≼ α_P⁻¹ P` for every `P ≻ 0`. -/
theorem target_covariance_chain (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    (betaRel V P)⁻¹ • P ≤ (targetMeanHess V)⁻¹ ∧
      (targetMeanHess V)⁻¹ ≤ targetCovariance V ∧
      targetCovariance V ≤ targetMeanInvHess V ∧
      targetMeanInvHess V ≤ (alphaRel V P)⁻¹ • P := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel hV hP
  have hp : IsProbabilityMeasure (target V) := (KLAux.target_density h).1
  have hM := targetMeanHess_posDef h
  have hs := fun θ => posDef_isSymm (hess_posDef h θ).inv
  refine ⟨?_, inv_meanHess_le h hM, targetCovariance_le hV h, ?_⟩
  · rw [← inv_smul_inv hP (hα.trans_le hαβ)]
    exact inv_anti hM (mean_hess_bounds h hP hb).2
  · refine (mean_bounds (integrable_hess_inv h) hs (L := 0) Matrix.isSymm_zero
      ((posDef_isSymm hP).smul _) fun θ =>
        ⟨Matrix.nonneg_iff_posSemidef.2 (hess_posDef h θ).inv.posSemidef, ?_⟩).2
    rw [← inv_smul_inv hP hα]
    exact inv_anti (hP.inv.smul hα) (hb θ).1

/-- `κ_π ≤ κ_P²` for every `P ≻ 0`, where `κ_π = κ_{Σ_π}`. -/
theorem kappa_target_le_sq (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    kappaRel V (targetCovariance V) ≤ kappaRel V P ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := target_covariance_chain hV hP
  exact kappaRel_le_sq hV hP (targetCovariance_posDef hV) (h1.trans h2) (h3.trans h4)

/-- `κ_π ≤ κ_I²`, `κ_π ≤ κ_⋆²` and `κ_⋆ ≤ κ_π²`. -/
theorem kappa_target_comparison (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    kappaRel V (targetCovariance V) ≤ kappaRel V 1 ^ 2 ∧
      kappaRel V (targetCovariance V) ≤ kappaRel V opt.2 ^ 2 ∧
      kappaRel V opt.2 ≤ kappaRel V (targetCovariance V) ^ 2 :=
  ⟨kappa_target_le_sq hV Matrix.PosDef.one, kappa_target_le_sq hV ho.posDef,
    kappa_star_le hV ho (targetCovariance_posDef hV)⟩

/-- `1 ≤ κ_aff ≤ κ_π ≤ κ_aff²`. -/
theorem kappa_target_aff (hV : UniformCurvature V) :
    1 ≤ kappaAff V ∧ kappaAff V ≤ kappaRel V (targetCovariance V) ∧
      kappaRel V (targetCovariance V) ≤ kappaAff V ^ 2 := by
  obtain ⟨P, hP, e⟩ := exists_kappaAff hV
  exact ⟨one_le_kappaAff hV, kappaAff_le hV (targetCovariance_posDef hV),
    e ▸ kappa_target_le_sq hV hP⟩

/-- For Gaussian targets, `κ_π = κ_⋆ = 1`. -/
theorem kappa_target_gaussian (hV : UniformCurvature V) (hG : IsGaussianTarget V) {opt : Param d}
    (ho : IsOptimal V opt) :
    kappaRel V (targetCovariance V) = 1 ∧ kappaRel V opt.2 = 1 := by
  obtain ⟨a, ha, e⟩ := hG
  have hH := hess_of_gaussian hV ha e
  have h1 : kappaRel V a.2 ≤ 1 := by
    have := KappaAux.kappaRel_le_of_feasible hV (K := 1) (p := (1, a.2⁻¹))
      ⟨⟨le_rfl, le_rfl⟩, fun θ => by simp [hH θ]⟩
    rwa [CovarianceAux.inv_inv' ha] at this
  have h2 : kappaRel V a.2 ^ 2 = 1 := by
    rw [le_antisymm h1 (KappaAux.one_le_kappaRel hV ha), one_pow]
  exact ⟨le_antisymm (h2 ▸ kappa_target_le_sq hV ha)
      (KappaAux.one_le_kappaRel hV (targetCovariance_posDef hV)),
    le_antisymm (h2 ▸ kappa_star_le hV ho ha) (KappaAux.one_le_kappaRel hV ho.posDef)⟩

omit [NeZero d] in
/-- `Σ_π` agrees with `targetCov`, the entrywise Mathlib covariance used in Section 2.4. -/
theorem targetCov_eq (hV : UniformCurvature V) : targetCov V = targetCovariance V := by
  obtain ⟨α, β, h⟩ := AffineAux.normalized hV
  have e : ∀ i, targetMean V i = ∫ θ, θ i ∂target V := fun i =>
    ((EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).integral_comp_comm
      (TargetCovarianceAux.integrable_id h)).symm
  ext i j
  simp only [targetCov, targetCovariance, Matrix.of_apply, ProbabilityTheory.covariance,
    PiLp.sub_apply, e]

end FisherRaoGVI
