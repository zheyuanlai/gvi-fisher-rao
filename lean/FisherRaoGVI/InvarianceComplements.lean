module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Complements
public import FisherRaoGVI.ConditionNumbers
public import FisherRaoGVI.ConvergenceComplements
public import FisherRaoGVI.Flow
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.LocalIdentities
public import FisherRaoGVI.Main
public import FisherRaoGVI.Optimum
public import FisherRaoGVI.RemarkSupplement
public import FisherRaoGVI.SamplingExamples
public import FisherRaoGVI.SharpRates
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Stochastic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Sequences

/-! # Complements on affine equivariance, conditioning, the Fisher information and first-order
agreement of the updates with the flow -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Matrix MatrixOrder Topology

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {S : Mat d} {b : Vec d}

/-! ## Proposition 2.3 and its proof -/

/-- Proposition 2.3: the transformed target has density `π̂(z) = |det S| π(b + S z)`, where
`π = e^{-V} / ∫ e^{-V}`. -/
theorem target_pull_density (hS : IsUnit S.det) (b : Vec d) :
    target (pullV V S b) = volume.withDensity fun z =>
      ENNReal.ofReal (|S.det| * (Real.exp (-V (b + act S z)) / ∫ x, Real.exp (-V x))) := by
  have hc : (0 : ℝ) < |S.det| := abs_pos.2 hS.ne_zero
  have hZ : ∫ x, Real.exp (-pullV V S b x) = |S.det⁻¹| * ∫ x, Real.exp (-V x) := by
    have := integral_map_equiv (μ := (volume : Measure (Vec d))) (AffineAux.phi hS b)
      (fun y => Real.exp (-V y))
    rw [AffineAux.map_phi_volume, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      smul_eq_mul] at this
    exact this.symm
  rw [target, hZ]
  congr 1; funext z; congr 1
  rw [abs_inv, pullV, div_mul_eq_div_div, div_inv_eq_mul]; ring

/-- Proof of Proposition 2.3: tangent vectors transform like the parameters, i.e. the map `a ↦ â` is
affine with differential `(u, U) ↦ (S⁻¹ u, S⁻¹ U S⁻ᵀ)`. -/
theorem pullA_tangent (a ξ : Param d) :
    pullA S b (a + ξ) - pullA S b a = (act S⁻¹ ξ.1, S⁻¹ * ξ.2 * S⁻¹ᵀ) ∧
      HasDerivAt (fun s : ℝ => pullA S b (a + s • ξ)) (act S⁻¹ ξ.1, S⁻¹ * ξ.2 * S⁻¹ᵀ) 0 := by
  have h (η : Param d) : pullA S b (a + η) = pullA S b a + (act S⁻¹ η.1, S⁻¹ * η.2 * S⁻¹ᵀ) := by
    refine Prod.ext ?_ ?_
    · simp only [pullA, Prod.fst_add, AffineAux.act_add, AffineAux.act_sub]; abel
    · simp only [pullA, Prod.snd_add, mul_add, add_mul]
  refine ⟨by rw [h, add_sub_cancel_left], ?_⟩
  open scoped Matrix.Norms.L2Operator in
  have e : (fun s : ℝ => pullA S b (a + s • ξ)) =
      fun s => pullA S b a + s • ((act S⁻¹ ξ.1, S⁻¹ * ξ.2 * S⁻¹ᵀ) : Param d) := by
    funext s
    rw [h]
    simp only [Prod.smul_fst, Prod.smul_snd, AffineAux.act_smul, mul_smul_comm, smul_mul_assoc,
      Prod.smul_mk]
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    ((act S⁻¹ ξ.1, S⁻¹ * ξ.2 * S⁻¹ᵀ) : Param d)).const_add (pullA S b a)

/-- Proof of Proposition 2.3: `C_{n+1} = exp (Δt (I - C_n H(a_n))) C_n` for the Riemannian update. -/
theorem riemUpdate_cov {a : Param d} (ha : a.2.PosDef) (τ : ℝ) :
    (riemUpdate V τ a).2 = NormedSpace.exp (τ • (1 - a.2 * meanHess V a)) * a.2 :=
  AffineAux.sqrt_exp_sqrt ha τ

/-- Proof of Proposition 2.3: `Ĉ Ĥ(â) = S⁻¹ C H(a) S` and
`exp (Δt (I - Ĉ_n Ĥ(â_n))) Ĉ_n = S⁻¹ C_{n+1} S⁻ᵀ`. -/
theorem riem_exp_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) (τ : ℝ) :
    (pullA S b a).2 * meanHess (pullV V S b) (pullA S b a) = S⁻¹ * (a.2 * meanHess V a) * S ∧
      NormedSpace.exp (τ • (1 - (pullA S b a).2 * meanHess (pullV V S b) (pullA S b a))) *
        (pullA S b a).2 = S⁻¹ * (riemUpdate V τ a).2 * S⁻¹ᵀ := by
  constructor
  · rw [meanHess_pull hS hV ha]
    simp only [pullA, mul_assoc, AffineAux.invT_mul_cancel_left hS]
  · have h := congrArg Prod.snd (riemUpdate_iterate_pull (b := b) hS hV ha τ 1).2
    rw [Function.iterate_one, Function.iterate_one] at h
    exact (AffineAux.sqrt_exp_sqrt ((pullA_posDef hS).2 ha) τ).symm.trans h

/-- Proof of Proposition 2.3: `Ĉ_n⁻¹ + Δt Ĥ(â_n) = Sᵀ (C_n⁻¹ + Δt H(a_n)) S`. -/
theorem breg_prec_pull (hS : IsUnit S.det) (hV : UniformCurvature V) {a : Param d}
    (ha : a.2.PosDef) (τ : ℝ) :
    (pullA S b a).2⁻¹ + τ • meanHess (pullV V S b) (pullA S b a) =
      Sᵀ * (a.2⁻¹ + τ • meanHess V a) * S := by
  rw [AffineAux.pullA_inv hS, meanHess_pull hS hV ha]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-! ## Reference covariances -/

/-- Proof of Proposition 2.5: a reference `P` of unit trace with `κ_P ≤ K`, such as a term of a
minimizing sequence, has `λ_max(P) / λ_min(P) ≤ κ_I K` and `λ_min(P) ≥ 1 / (d κ_I K)`. -/
theorem unit_trace_lower [NeZero d] (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef)
    (ht : P.trace = 1) {K : ℝ} (hK : kappaRel V P ≤ K) {l L : ℝ}
    (hl : IsLeast (spectrum ℝ P) l) (hL : IsGreatest (spectrum ℝ P) L) :
    L / l ≤ kappaRel V 1 * K ∧ 1 / (d * (kappaRel V 1 * K)) ≤ l := by
  have h1 := (kappaRel_lower hV hP hl hL).2.2.trans hK
  have hk : 0 < kappaRel V 1 :=
    one_pos.trans_le (KappaAux.one_le_kappaRel hV Matrix.PosDef.one)
  have hK0 : 0 < K := (one_pos.trans_le (KappaAux.one_le_kappaRel hV hP)).trans_le hK
  have hl0 : 0 < l := by
    have h := hl.1
    rw [hP.1.spectrum_real_eq_range_eigenvalues] at h
    obtain ⟨i, rfl⟩ := h
    exact hP.eigenvalues_pos i
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have h2 : L ≤ kappaRel V 1 * K * l := by
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have h3 : 1 ≤ d * L := by
    have h := hP.1.trace_eq_sum_eigenvalues
    rw [ht] at h
    have h4 : ∀ i, hP.1.eigenvalues i ≤ L := fun i => hL.2 (by
      rw [hP.1.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)
    have h5 := Finset.sum_le_card_nsmul Finset.univ _ L fun i _ => h4 i
    simp at h h5
    linarith
  refine ⟨(div_le_iff₀ hl0).2 h2, (div_le_iff₀ (by positivity)).2 ?_⟩
  nlinarith

/-- Section 2.5: `C_⋆` need not be the best fixed preconditioner: for some target, normalized so that
`C_⋆ = I`, a reference covariance `P` has `κ_P = κ_aff < κ_⋆`. -/
theorem star_not_best : ∃ (d : ℕ) (V : Vec d → ℝ) (P : Mat d), UniformCurvature V ∧
    IsOptimal V (0, 1) ∧ P.PosDef ∧ kappaRel V P = kappaAff V ∧ kappaAff V < kappaRel V 1 := by
  obtain ⟨D, c, K₀, hD, hc, hK, h⟩ := local_sharp_conditioning
  set K := max K₀ (c ^ 2 + 1)
  obtain ⟨n, hn⟩ := exists_nat_ge (D * K)
  have hKp : 1 ≤ K := hK.trans (le_max_left _ _)
  have hn0 : (0 : ℝ) < n := (by positivity : 0 < D * K).trans_le hn
  have : NeZero n := ⟨by rintro rfl; simp at hn0⟩
  obtain ⟨V, -, hV, ho, -, -, -, -, h1, h2⟩ := h K (le_max_left _ _) n hn
  obtain ⟨P, hP, hP'⟩ := exists_kappaAff hV
  refine ⟨n, V, P, hV, ho, hP, hP', ?_⟩
  have hc0 : 0 < c := by linarith
  have h3 := (div_le_iff₀ hc0).1 h1.1
  have h4 := (div_le_iff₀ hc0).1 h2.1
  have h5 : c ^ 2 + 1 ≤ K := le_max_right _ _
  have h6 := one_le_kappaAff hV
  have h7 : c < kappaRel V 1 := by nlinarith
  by_contra hle
  push Not at hle
  nlinarith

/-! ## First-order agreement of the updates with the flow -/

/-- Introduction: at `Δt = 0` each update is the identity, and its derivative in `Δt` is the right-hand
side of the flow (2.6). -/
theorem exactUpdate_hasDerivAt (V : Vec d → ℝ) (u : Update) {a : Param d} (ha : a.2.PosDef) :
    exactUpdate u V 0 a = a ∧ HasDerivAt (fun τ => exactUpdate u V τ a)
      (act a.2 (score V a), a.2 - a.2 * meanHess V a * a.2) 0 := by
  open scoped Matrix.Norms.L2Operator in
  have hm : HasDerivAt (fun τ : ℝ => a.1 + τ • act a.2 (score V a)) (act a.2 (score V a)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (act a.2 (score V a))).const_add a.1
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 ha.isUnit
  cases u
  · have e : (fun τ => exactUpdate .riemannian V τ a) = fun τ : ℝ => (a.1 + τ • act a.2 (score V a),
        NormedSpace.exp (τ • (1 - a.2 * meanHess V a)) * a.2) :=
      funext fun τ => Prod.ext rfl (riemUpdate_cov ha τ)
    constructor
    · rw [congrFun e 0]; simp
    · rw [e]
      refine hm.prodMk (((hasDerivAt_exp_smul_const (𝕂 := ℝ) (1 - a.2 * meanHess V a) 0).mul_const
        a.2).congr_deriv ?_)
      rw [zero_smul, NormedSpace.exp_zero, one_mul, sub_mul, one_mul]
  · have e : (fun τ => exactUpdate .bregman V τ a) = fun τ : ℝ => (a.1 + τ • act a.2 (score V a),
        (1 + τ) • (a.2⁻¹ + τ • meanHess V a)⁻¹) := rfl
    constructor
    · rw [congrFun e 0]; simp [Matrix.nonsing_inv_nonsing_inv _ hu]
    · rw [e]
      have h1 : HasDerivAt (fun τ : ℝ => a.2⁻¹ + τ • meanHess V a) (meanHess V a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (meanHess V a)).const_add a.2⁻¹
      have h2 := (FlowAux.mat_inv (h1.hasDerivWithinAt (s := Set.univ))
        (by simpa using ha.inv.isUnit)).hasDerivAt Filter.univ_mem
      rw [zero_smul, add_zero, Matrix.nonsing_inv_nonsing_inv _ hu] at h2
      refine hm.prodMk ((((hasDerivAt_id (0 : ℝ)).const_add 1).smul h2).congr_deriv ?_)
      simp only [id, zero_smul, add_zero, one_smul, Matrix.nonsing_inv_nonsing_inv _ hu]
      abel

open scoped Matrix.Norms.L2Operator in
/-- Introduction: both updates agree with the flow to first order,
`Φ_Δt(a) = a + Δt (C g(a), C - C H(a) C) + o(Δt)`. -/
theorem exactUpdate_first_order (V : Vec d → ℝ) (u : Update) {a : Param d} (ha : a.2.PosDef) :
    (fun τ : ℝ => exactUpdate u V τ a -
      (a + τ • (act a.2 (score V a), a.2 - a.2 * meanHess V a * a.2))) =o[𝓝 0] fun τ => τ := by
  obtain ⟨h0, h1⟩ := exactUpdate_hasDerivAt V u ha
  have h2 := hasDerivAt_iff_isLittleO_nhds_zero.1 h1
  simpa only [zero_add, h0, sub_sub] using h2

open scoped Matrix.Norms.L2Operator in
/-- Introduction: `a_{t+Δt} - Φ_Δt(a_t) = o(Δt)` as `Δt ↓ 0`, along every flow and for both updates. -/
theorem flow_sub_exactUpdate {a : ℝ → Param d} (hf : IsFlow V a) (u : Update) {t : ℝ}
    (ht : 0 ≤ t) :
    (fun τ => a (t + τ) - exactUpdate u V τ (a t)) =o[𝓝[≥] 0] fun τ => τ := by
  have h1 := (exactUpdate_first_order V u (hf.posDef t ht)).mono
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ici 0))
  have h2 := hasDerivWithinAt_iff_isLittleO.1 ((hf.mean t ht).prodMk (hf.cov t ht))
  have h3 : Tendsto (fun τ : ℝ => t + τ) (𝓝[≥] 0) (𝓝[Set.Ici 0] t) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 t
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun τ hτ =>
        add_nonneg ht hτ⟩
  have h4 := h2.comp_tendsto h3
  simp only [Function.comp_def, add_sub_cancel_left] at h4
  refine (h4.sub h1).congr_left fun τ => ?_
  simp only [Prod.mk.eta]
  abel

/-! ## The flow with a fixed preconditioner -/

/-- Introduction: the Bures–Wasserstein flow with a fixed preconditioner `Q` is affine invariant when
`Q` is transformed with the coordinates, `Q̂ = S⁻¹ Q S⁻ᵀ`. -/
theorem isBWFlow_pull_general (hS : IsUnit S.det) (hV : UniformCurvature V) (b : Vec d) {Q : Mat d}
    {a : ℝ → Param d} (hf : IsBWFlow V Q a) :
    IsBWFlow (pullV V S b) (S⁻¹ * Q * S⁻¹ᵀ) fun t => pullA S b (a t) := by
  refine ⟨fun t ht => (pullA_posDef hS).2 (hf.posDef t ht), fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ : Vec d →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivWithinAt
      t ((hf.mean t ht).sub_const b)
    refine h1.congr_deriv ?_
    rw [score_pull hS hV (hf.posDef t ht)]
    change act S⁻¹ (act _ _) = _
    simp only [← AffineAux.act_mul, mul_assoc, AffineAux.invT_mul hS, mul_one]
  · have h1 := AffineAux.hasDerivWithinAt_conj S⁻¹ S⁻¹ᵀ (hf.cov t ht)
    convert h1 using 1
    · rfl
    rw [meanHess_pull hS hV (hf.posDef t ht)]
    simp only [pullA, mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc,
      AffineAux.invT_mul_cancel_left hS, AffineAux.mul_inv_cancel_left hS]

/-- Introduction: the Bures–Wasserstein flow supplied with the fixed preconditioner `C_⋆` is affine
invariant. Here `opt'` is the optimizer in the coordinates `z = S⁻¹ (θ - b)`. -/
theorem isBWFlow_star_pull (hS : IsUnit S.det) (hV : UniformCurvature V) (b : Vec d)
    {opt opt' : Param d} (ho : IsOptimal V opt) (ho' : IsOptimal (pullV V S b) opt')
    {a : ℝ → Param d} (hf : IsBWFlow V opt.2 a) :
    IsBWFlow (pullV V S b) opt'.2 fun t => pullA S b (a t) := by
  rw [(star_equivariant hV hS b ho ho').1]
  exact isBWFlow_pull_general hS hV b hf

/-! ## The Fisher information -/

/-- Introduction: on the Gaussian family the Fisher–Rao metric (2.4) is the Fisher information,
`⟨ξ, η⟩_a = E_{ρ_a}[∂_ξ log ρ_a ∂_η log ρ_a]`. The logarithmic density is differentiable in `a`, and
the product is integrable. -/
theorem metricInner_eq_fisher {a : Tan d} (ha : a.param.2.PosDef) (ξ η : Tan d) :
    (∀ x, DifferentiableAt ℝ (fun b : Tan d => Real.log (gaussDensity b.param x)) a) ∧
    Integrable (fun x => fderiv ℝ (fun b : Tan d => Real.log (gaussDensity b.param x)) a ξ *
      fderiv ℝ (fun b : Tan d => Real.log (gaussDensity b.param x)) a η) (law a.param) ∧
    metricInner a.param (ξ.vec, ξ.mat) (η.vec, η.mat) =
      ∫ x, fderiv ℝ (fun b : Tan d => Real.log (gaussDensity b.param x)) a ξ *
        fderiv ℝ (fun b : Tan d => Real.log (gaussDensity b.param x)) a η ∂law a.param := by
  have hd (x : Vec d) : ∃ L : Tan d →L[ℝ] ℝ,
      HasFDerivAt (fun b : Tan d => Real.log (gaussDensity b.param x)) L a ∧
        ∀ ζ, L ζ = HessianVariationAux.qs a ζ x := by
    obtain ⟨L, h1, h2⟩ := density_score ha x
    refine ⟨L, h1, fun ζ => ?_⟩
    rw [h2, HessianVariationAux.qs, HessianVariationAux.prec]; ring
  have hq (ζ : Tan d) (x : Vec d) :
      fderiv ℝ (fun b : Tan d => Real.log (gaussDensity b.param x)) a ζ =
        HessianVariationAux.qs a ζ x := by
    obtain ⟨L, h1, h2⟩ := hd x
    rw [h1.fderiv, h2]
  have hadd (x : Vec d) : HessianVariationAux.qs a (ξ + η) x =
      HessianVariationAux.qs a ξ x + HessianVariationAux.qs a η x := by
    rw [← hq, ← hq, ← hq, map_add]
  have hi (ζ : Tan d) : Integrable (fun x => HessianVariationAux.qs a ζ x ^ 2) (law a.param) :=
    (HessianVariationAux.PG.qs a ζ).sq.integrable_law _
  simp only [hq]
  refine ⟨fun x => (hd x).choose_spec.1.differentiableAt,
    ((HessianVariationAux.PG.qs a ξ).mul (HessianVariationAux.PG.qs a η)).integrable_law _, ?_⟩
  have e (x : Vec d) : HessianVariationAux.qs a ξ x * HessianVariationAux.qs a η x =
      2⁻¹ * (HessianVariationAux.qs a (ξ + η) x ^ 2 - HessianVariationAux.qs a ξ x ^ 2 -
        HessianVariationAux.qs a η x ^ 2) := by
    rw [hadd]; ring
  simp only [e]
  rw [LocalIdentitiesAux.integral_polar (hi _) (hi _) (hi _), HessianVariationAux.integral_qs_sq ha,
    HessianVariationAux.integral_qs_sq ha, HessianVariationAux.integral_qs_sq ha, metricInner]
  have h1 := HessianVariationAux.inner_symm (HessianVariationAux.prec_symm a) ξ.vec η.vec
  have h2 := Matrix.trace_mul_comm (HessianVariationAux.prec a * ξ.mat)
    (HessianVariationAux.prec a * η.mat)
  change inner ℝ ξ.vec (act (HessianVariationAux.prec a) η.vec) +
    (HessianVariationAux.prec a * ξ.mat * (HessianVariationAux.prec a * η.mat)).trace / 2 = _
  simp only [Tan.vec_add, Tan.mat_add, HessianVariationAux.act_add, inner_add_left, inner_add_right,
    mul_add, add_mul, Matrix.trace_add, mul_assoc] at h1 h2 ⊢
  linarith

/-! ## Remark 3.2 for a general Gaussian target -/

/-- Remark 3.2: in `C_⋆`-normalized coordinates the flow of any Gaussian target is the flow of
`½ ‖z‖²`. -/
theorem gaussian_flow_normalized (hV : UniformCurvature V) (hG : IsGaussianTarget V) {opt : Param d}
    (ho : IsOptimal V opt) {a : ℝ → Param d} (hf : IsFlow V a) :
    IsFlow (stdV d) fun t => pullA (CFC.sqrt opt.2) opt.1 (a t) := by
  have hS := ConditionNumbersAux.isUnit_sqrt ho.posDef
  have hW := uniformCurvature_pull hV hS opt.1
  have hoW := ConditionNumbersAux.optimal_normalized hV ho
  have hGW :=
    ConditionNumbersAux.isGaussianTarget_pull hV.contDiff.continuous.measurable hG hS opt.1
  have hf' := isFlow_pull (b := opt.1) hS hV hf
  set W := pullV V (CFC.sqrt opt.2) opt.1
  obtain ⟨α, β, h⟩ := AffineAux.normalized hW
  have hH (z : Vec d) : hess W z = 1 := LocalSpectralAux.hess_eq_one h hoW hGW z
  have hg (z : Vec d) : gradient W z = z := by
    obtain ⟨⟨μ, C⟩, hC, e⟩ := hGW
    have hC' : C⁻¹⁻¹ = C :=
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit)
    have h1 := gaussian_target_deriv hW hC.inv (μ := μ) (by rw [hC']; exact e)
    have h2 (x : Vec d) : gradient W x = x - μ := by
      rw [(h1 x).1, ← (h1 x).2, hH, AffineAux.act_one]
    have h3 := (optimal_stationary h hoW).1
    have := RemarksAux.isProb_law ((0, 1) : Param d)
    have hi : Integrable (fun x : Vec d => x) (law ((0, 1) : Param d)) := by
      rw [LocalSpectralAux.law_std]; exact (ExpansionAux.memLp_id).integrable (by norm_num)
    simp only [score, h2] at h3
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, law,
      integral_id_multivariateGaussian] at h3
    have h4 : μ = 0 := by simpa using h3
    rw [h2, h4, sub_zero]
  have e1 (c : Param d) : score W c = score (stdV d) c := by
    simp only [score, hg, RemarksAux.gradient_stdV]
  have e2 (c : Param d) : meanHess W c = meanHess (stdV d) c := by
    simp only [meanHess, hH, RemarksAux.hess_stdV]
  exact ⟨hf'.posDef, fun t ht => by simpa only [e1] using hf'.mean t ht,
    fun t ht => by simpa only [e2] using hf'.cov t ht⟩

/-- Remark 3.2 for any Gaussian target: in `C_⋆`-normalized coordinates `Ĉ' = Ĉ - Ĉ²`, each eigenvalue
`l` of `Ĉ₀` evolves as `l eᵗ / (1 + l (eᵗ - 1))`, and if `λ_{0,⋆} < 1/2`, the smallest eigenvalue first
reaches `1/2` at time `log ((1 - λ_{0,⋆}) / λ_{0,⋆})`. -/
theorem gaussian_recovery_normalized [NeZero d] (hV : UniformCurvature V) (hG : IsGaussianTarget V)
    {opt : Param d} (ho : IsOptimal V opt) {a : ℝ → Param d} (hf : IsFlow V a) {Chat : ℝ → Mat d}
    (hC : ∀ t, Chat t = (pullA (CFC.sqrt opt.2) opt.1 (a t)).2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt Chat (Chat t - Chat t ^ 2) (Set.Ici 0) t ∧
    (∀ (l : ℝ) (v : Vec d), 0 < l → act (Chat 0) v = l • v →
      act (Chat t) v = (l * Real.exp t / (1 + l * (Real.exp t - 1))) • v) ∧
    (lambdaMinRel opt.2 (a 0).2 < 1 / 2 → ((1 / 2 : ℝ) • (1 : Mat d) ≤ Chat t ↔
      Real.log ((1 - lambdaMinRel opt.2 (a 0).2) / lambdaMinRel opt.2 (a 0).2) ≤ t)) := by
  obtain rfl : Chat = fun t => (pullA (CFC.sqrt opt.2) opt.1 (a t)).2 := funext hC
  have hF := gaussian_flow_normalized hV hG ho hf
  refine ⟨gaussian_cov_deriv hF ht, fun l v hl hv => gaussian_flow_eigenvalue hF hl hv ht,
    fun hl => ?_⟩
  have hP := hF.posDef 0 le_rfl
  have hs := (lambdaRel_eigenvalues ho.posDef (posDef_isSymm (hf.posDef 0 le_rfl))).1
  have e : (CFC.sqrt opt.2)⁻¹ * (a 0).2 * (CFC.sqrt opt.2)⁻¹ =
      (pullA (CFC.sqrt opt.2) opt.1 (a 0)).2 := by
    rw [pullA, Matrix.transpose_nonsing_inv, OptimumAux.sqrt_transpose ho.posDef]
  rw [e] at hs
  have h0 := (ConditionNumbersAux.le_spectrum_iff (posDef_isSymm hP)).1 hs.2
  have h1 := hs.1
  rw [hP.1.spectrum_real_eq_range_eigenvalues] at h1
  obtain ⟨i, hi⟩ := h1
  have hv : act (pullA (CFC.sqrt opt.2) opt.1 (a 0)).2 (hP.1.eigenvectorBasis i) =
      hP.1.eigenvalues i • hP.1.eigenvectorBasis i :=
    WithLp.ofLp_injective 2 (hP.1.mulVec_eigenvectorBasis i)
  rw [hi] at hv
  exact gaussian_recovery_covariance hF (hi ▸ hP.eigenvalues_pos i) hl h0
    (hP.1.eigenvectorBasis.orthonormal.ne_zero i) hv ht

/-! ## Theorem 5.3 -/

section Convergence

variable [NeZero d] {B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → Fin B → Vec d}

/-- Theorem 5.3 and its informal version, the prescribed batch size and iteration count, with the
integrability of `Δ(a_N)`: `E[Δ(a_N)] ≤ ε`. -/
theorem stochastic_complexity_integrable (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) (m₀ : Vec d) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < gap V opt (m₀, (hess V m₀)⁻¹))
    (hB : B = ⌈4 * kappaAff V * (1 + kappaAff V * d / (2 * ε))⌉₊) {N : ℕ}
    (hN : N = ⌈16 * kappaAff V ^ 2 *
      Real.log (2 * gap V opt (m₀, (hess V m₀)⁻¹) / ε)⌉₊)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B)
    (hind : iIndepFun ξ μ) (u : Update) (e : Estimator) :
    Integrable (fun ω => gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹)
        (fun k => ξ k ω) N)) μ ∧
      ∫ ω, gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹)
        (fun k => ξ k ω) N) ∂μ ≤ ε ∧
      (1 + N * B : ℝ) ≤ 100 * ((kappaAff V ^ 3 + kappaAff V ^ 4 * d / ε) *
        Real.log (2 * gap V opt (m₀, (hess V m₀)⁻¹) / ε)) := by
  refine ⟨(stochastic_convergence hV ho ?_ hm hξ hind u e m₀ N).1,
    stochastic_complexity hV ho m₀ hε hε' hB hN hm hξ hind u e⟩
  have h := one_le_kappaAff hV
  have h2 : 0 ≤ kappaAff V * d / (2 * ε) := by positivity
  rw [hB]
  exact le_trans (by nlinarith) (Nat.le_ceil _)

end Convergence

/-- Proof of Proposition 2.5: `P ↦ P̂ = S⁻¹ P S⁻ᵀ` is a bijection of the positive definite
matrices. -/
theorem refCov_bijOn (hS : IsUnit S.det) :
    Set.BijOn (fun P : Mat d => S⁻¹ * P * S⁻¹ᵀ) {P | P.PosDef} {P | P.PosDef} := by
  refine ⟨fun P hP => (pullA_posDef (b := 0) hS (a := (0, P))).2 hP, fun P _ Q _ h => ?_,
    fun Q hQ => ?_⟩
  · exact congrArg Prod.snd (MainAux.pullA_injective hS 0
      (Prod.ext rfl h : pullA S 0 (0, P) = pullA S 0 (0, Q)))
  · obtain ⟨a, ha⟩ := pullA_surjective (b := 0) hS ((0, Q) : Param d)
    have h2 : (pullA S 0 a).2 = Q := congrArg Prod.snd ha
    exact ⟨a.2, (pullA_posDef (b := 0) hS).1 (by rw [h2]; exact hQ), h2⟩

/-- Proof of Proposition 2.5, last step: a minimizing sequence for `κ_aff` with unit trace has a
subsequence converging to a positive definite matrix of unit trace, which is a minimizer. -/
theorem minimizing_subseq [NeZero d] (hV : UniformCurvature V) {P : ℕ → Mat d}
    (hP : ∀ n, (P n).PosDef) (ht : ∀ n, (P n).trace = 1)
    (hlim : Tendsto (fun n => kappaRel V (P n)) atTop (𝓝 (kappaAff V))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : Mat d, Q.PosDef ∧ Q.trace = 1 ∧
      Tendsto (P ∘ φ) atTop (𝓝 Q) ∧ kappaRel V Q = kappaAff V := by
  have h1κ := one_le_kappaAff hV
  have hI : 0 < kappaRel V 1 := one_pos.trans_le (KappaAux.one_le_kappaRel hV Matrix.PosDef.one)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (d * (kappaRel V 1 * (kappaAff V + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hev : ∀ᶠ n in atTop, kappaRel V (P n) ≤ kappaAff V + 1 :=
    (hlim.eventually_lt_const (by linarith)).mono fun _ h => h.le
  have hb : ∀ n, kappaRel V (P n) ≤ kappaAff V + 1 →
      P n ∈ {Q : Mat d | c • (1 : Mat d) ≤ Q ∧ Q ≤ (1 : ℝ) • (1 : Mat d)} := by
    intro n hn
    obtain ⟨hl, hL⟩ := ConditionNumbersAux.spectrum_extremes (posDef_isSymm (hP n))
    have h2 := (unit_trace_lower hV (hP n) (ht n) hn hl hL).2
    rw [← hc] at h2
    obtain ⟨U, w, u1, u2, e⟩ := exists_diag (posDef_isSymm (hP n))
    have hw : ∀ i, c ≤ w i := fun i =>
      h2.trans (hl.2 (by rw [e, ConditionNumbersAux.spectrum_diag u1 u2]; exact ⟨i, rfl⟩))
    have hs : ∑ i, w i = 1 := by
      have := ht n
      rw [e, Matrix.trace_mul_cycle, u2, one_mul, Matrix.trace_diagonal] at this
      exact this
    rw [e]
    exact ⟨(smul_one_le_diag_iff u1 u2).2 hw, (diag_le_smul_one_iff u1 u2).2 fun i =>
      hs ▸ Finset.single_le_sum (fun j _ => hc0.le.trans (hw j)) (Finset.mem_univ i)⟩
  have hcomp : IsCompact {Q : Mat d | c • (1 : Mat d) ≤ Q ∧ Q ≤ (1 : ℝ) • (1 : Mat d)} := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d =>
        Set.Icc (-√(d * (1 : ℝ) ^ 2)) √(d * (1 : ℝ) ^ 2)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ((KappaAux.isClosed_le' continuous_const continuous_id).inter
      (KappaAux.isClosed_le' continuous_id continuous_const)) fun Q hQ i _ j _ =>
        abs_le.1 (KappaAux.entry_bound ?_ hQ.2 i j)
    exact (Matrix.nonneg_iff_posSemidef.2 (MainAux.one_posDef_smul hc0).posSemidef).trans hQ.1
  have : FirstCountableTopology (Mat d) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨Q, hQ, φ, hφ, hT⟩ := hcomp.tendsto_subseq' (hev.mono hb).frequently
  have hQp : Q.PosDef := MainAux.posDef_of_le (MainAux.one_posDef_smul hc0) hQ.1
  refine ⟨φ, hφ, Q, hQp, ?_, hT, ?_⟩
  · have h2 : Tendsto (fun n => (P (φ n)).trace) atTop (𝓝 Q.trace) :=
      ((continuous_id.matrix_trace).tendsto Q).comp hT
    simp only [ht] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · have h3 := ((kappaRel_continuousOn hV) Q hQp).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hT, .of_forall fun n => hP (φ n)⟩)
    exact tendsto_nhds_unique h3 (hlim.comp hφ.tendsto_atTop)

/-- Proofs of Theorems 3.4 and 4.1, first step: the inverse-Hessian initialization
`C₀ = (∇²V(x))⁻¹` satisfies `β_P⁻¹ I ≼ Ĉ₀ ≼ α_P⁻¹ I` in `P`-normalized coordinates, i.e.
`β_P⁻¹ P ≼ C₀ ≼ α_P⁻¹ P` in the original ones. -/
theorem hess_inv_band [NeZero d] (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef)
    (b m x : Vec d) :
    ((betaRel V P)⁻¹ • (1 : Mat d) ≤ (pullA (CFC.sqrt P) b (m, (hess V x)⁻¹)).2 ∧
        (pullA (CFC.sqrt P) b (m, (hess V x)⁻¹)).2 ≤ (alphaRel V P)⁻¹ • (1 : Mat d)) ∧
      (betaRel V P)⁻¹ • P ≤ (hess V x)⁻¹ ∧ (hess V x)⁻¹ ≤ (alphaRel V P)⁻¹ • P := by
  have h1 := MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV
    (ConditionNumbersAux.isUnit_sqrt hP) (normalized_pull hV hP 0) rfl
  have e : (pullA (CFC.sqrt P) 0 (m, (hess V x)⁻¹)).2 =
      (CFC.sqrt P)⁻¹ * (hess V x)⁻¹ * (CFC.sqrt P)⁻¹ := by
    rw [pullA, Matrix.transpose_nonsing_inv, OptimumAux.sqrt_transpose hP]
  refine ⟨h1, ?_⟩
  rw [e] at h1
  exact ⟨(ConditionNumbersAux.sqrt_conj_iff hP _).1.2 h1.1,
    (ConditionNumbersAux.sqrt_conj_iff hP _).2.2 h1.2⟩

end FisherRaoGVI
