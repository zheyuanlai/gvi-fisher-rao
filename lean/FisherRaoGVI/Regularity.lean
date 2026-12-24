module

public import FisherRaoGVI.Existence
public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.SamplingExamples
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic

/-! # Section 2: the target averages in terms of `log π`, their smoothness, and uniqueness of local
solutions of the flow

Smoothness of `g` and `H`: in the natural parameter `ζ = (C⁻¹ m, C⁻¹)` a Gaussian expectation is a
quotient of two Laplace integrals `∫ f(x) exp ⟨T(x), ζ⟩ dx`, whose derivative in the direction `η` is
the same integral with `f` replaced by `f ⟨T, η⟩`. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix MatrixOrder ContDiff Topology

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

namespace RegularityAux

open HessianVariationAux

/-! ### Laplace integrals over the sufficient statistic -/

/-- `∫ f(x) exp ⟨T(x), ζ⟩ dx`. -/
noncomputable def lapl (f : Vec d → ℝ) (ζ : Tan d) : ℝ := ∫ x, f x * expo ζ x

theorem isOpen_param : IsOpen {ξ : Tan d | ξ.param.2.PosDef} :=
  isOpen_iff_mem_nhds.2 fun _ hξ => posDef_eventually hξ

theorem isOpen_posDef : IsOpen {ζ : Tan d | ζ.mat.PosDef} := by
  have h := (isOpen_param (d := d)).preimage
    (continuous_id.sub (continuous_const (y := Tan.mk (0 : Vec d) (1 : Mat d))))
  convert h using 1
  ext ζ
  have : (ζ - Tan.mk (0 : Vec d) (1 : Mat d)).param.2 = ζ.mat := by
    change 1 + (ζ.mat - (Tan.mk (0 : Vec d) (1 : Mat d)).mat) = ζ.mat
    rw [Tan.mat_mk Matrix.transpose_one]; abel
  simp [this]

theorem pg_gens (η : Tan d) : PG fun x : Vec d => inner ℝ (gens x) η :=
  PG.of_le (A := ‖η‖) (n := 2) (gens_continuous.inner continuous_const) fun x => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_gens_le x) (norm_nonneg _)

theorem lapl_hasFDerivAt {f : Vec d → ℝ} (hf : PG f) {ζ : Tan d} (hζ : ζ.mat.PosDef) :
    ∃ L : Tan d →L[ℝ] ℝ, HasFDerivAt (lapl f) L ζ ∧
      ∀ η, L η = lapl (fun x => f x * inner ℝ (gens x) η) ζ := by
  obtain ⟨A, n, hA, hb⟩ := hf.bound
  obtain ⟨h1, h2⟩ := dui (F := fun _ => f) (F' := fun _ _ => 0) (ζ := id)
    (ζ' := fun _ => ContinuousLinearMap.id ℝ (Tan d)) (e₀ := ζ) (A := max A 1) (n := n) hζ
    (hA.trans (le_max_left _ _))
    (.of_forall fun e => ⟨hasFDerivAt_id e,
      ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)⟩)
    (.of_forall fun e x => ⟨hasFDerivAt_const _ _, (hb x).trans (by gcongr; exact le_max_left _ _),
      by rw [norm_zero]; positivity⟩)
    (.of_forall fun _ => hf.cont.aestronglyMeasurable) aestronglyMeasurable_const
  refine ⟨_, h2, fun η => ?_⟩
  rw [ContinuousLinearMap.integral_apply h1, lapl]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [mul_comm]

theorem lapl_contDiffOn (n : ℕ) : ∀ {f : Vec d → ℝ}, PG f →
    ContDiffOn ℝ n (lapl f) {ζ : Tan d | ζ.mat.PosDef} := by
  induction n with
  | zero =>
    refine fun hf => contDiffOn_zero.2 fun ζ hζ => ?_
    obtain ⟨L, hL, -⟩ := lapl_hasFDerivAt hf hζ
    exact hL.continuousAt.continuousWithinAt
  | succ n ih =>
    intro f hf
    refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_posDef).2 ⟨fun ζ hζ => ?_, by simp,
      contDiffOn_clm_apply.2 fun η => (ih (hf.mul (pg_gens η))).congr fun ζ hζ => ?_⟩
    · obtain ⟨L, hL, -⟩ := lapl_hasFDerivAt hf hζ
      exact hL.differentiableAt.differentiableWithinAt
    · obtain ⟨L, hL, h⟩ := lapl_hasFDerivAt hf hζ
      rw [hL.fderiv, h]

/-! ### Back to the mean and the covariance -/

open scoped Matrix.Norms.L2Operator in
theorem nat_contDiffAt {n : ℕ∞ω} {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    ContDiffAt ℝ n (nat : Tan d → Tan d) ξ := by
  let M : Tan d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
    { toFun := Tan.mat, map_add' := Tan.mat_add, map_smul' := Tan.mat_smul }
  let v : Tan d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
    { toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul }
  let T : Mat d →L[ℝ] Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => map_smul _ c A }
  let K : Param d →L[ℝ] Tan d := LinearMap.toContinuousLinearMap (mkLin d)
  have h1 : ContDiffAt ℝ n (prec : Tan d → Mat d) ξ := by
    obtain ⟨u, hu⟩ := hξ.isUnit
    have h0 : (prec : Tan d → Mat d) = Ring.inverse ∘ fun ξ => 1 + M ξ := by
      funext ξ; exact Matrix.nonsing_inv_eq_ringInverse _
    have hu' : (u : Mat d) = 1 + M ξ := hu
    rw [h0]
    refine ContDiffAt.comp ξ ?_ (contDiffAt_const.add M.contDiff.contDiffAt)
    rw [← hu']; exact contDiffAt_ringInverse ℝ u
  have h0 : (nat : Tan d → Tan d) = K ∘ fun ξ => (T (prec ξ) (v ξ), prec ξ) := rfl
  rw [h0]
  exact K.contDiff.contDiffAt.comp ξ
    (((T.contDiff.contDiffAt.comp ξ h1).clm_apply v.contDiff.contDiffAt).prodMk h1)

/-- Gaussian smoothing: the expectation of a continuous function of polynomial growth is smooth in
the mean and the covariance. -/
theorem expect_contDiffOn {f : Vec d → ℝ} (hf : PG f) :
    ContDiffOn ℝ ∞ (fun ξ : Tan d => ∫ x, f x ∂law ξ.param) {ξ | ξ.param.2.PosDef} := by
  refine contDiffOn_infty.2 fun n => ?_
  have hn : ContDiffOn ℝ n (nat : Tan d → Tan d) {ξ | ξ.param.2.PosDef} :=
    fun ξ hξ => (nat_contDiffAt hξ).contDiffWithinAt
  have hm : MapsTo (nat : Tan d → Tan d) {ξ | ξ.param.2.PosDef} {ζ | ζ.mat.PosDef} :=
    fun ξ hξ => prec_posDef hξ
  have hone {ξ : Tan d} (hξ : ξ.param.2.PosDef) := integral_expo hξ fun _ => 1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hone
  refine (((lapl_contDiffOn n hf).comp hn hm).div ((lapl_contDiffOn n (PG.const 1)).comp hn hm)
    fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simpa only [Function.comp_apply, lapl, hone hξ] using (norm_const_pos hξ).ne'
  · change _ = lapl f (nat ξ) / lapl (fun _ => 1) (nat ξ)
    rw [lapl, lapl, hone hξ, integral_expo hξ f, mul_div_cancel_left₀ _ (norm_const_pos hξ).ne']

/-! ### The target density -/

theorem log_target (hV : UniformCurvature V) (y : Vec d) :
    Real.log (Real.exp (-V y) / ∫ x, Real.exp (-V x)) =
      -V y + -Real.log (∫ x, Real.exp (-V x)) := by
  obtain ⟨α, β, h⟩ := normalized hV
  have hZ : 0 < ∫ x, Real.exp (-V x) := integral_exp_pos (KLAux.integrable_exp_neg h)
  rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, sub_eq_add_neg]

/-! ### A priori bounds on a compact time interval -/

open ExistenceAux in
open scoped Matrix.Norms.Frobenius in
theorem mem_region {b : ℝ → Param d} {T : ℝ} (hc : ContinuousOn b (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, (b t).2.PosDef) : ∃ N, ∀ t ∈ Icc 0 T, b t ∈ region d N := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => (b t).2.trace) (continuous_id.matrix_trace.comp_continuousOn hc.snd)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => (b t).2.det⁻¹ * (b t).2.adjugate.trace)
    (((continuous_id.matrix_det.comp_continuousOn hc.snd).inv₀ fun t ht => (hb t ht).det_pos.ne').mul
      (continuous_id.matrix_adjugate.matrix_trace.comp_continuousOn hc.snd))
  refine ⟨max D (max A (√B)), fun t ht => ⟨hb t ht, le_trans ?_ (le_max_left _ _),
    le_trans (max_le ?_ ?_) (le_max_right _ _)⟩⟩
  · rw [Matrix.inv_def, Matrix.trace_smul, Ring.inverse_eq_inv', smul_eq_mul]
    exact (le_abs_self _).trans (hD t ht)
  · exact ((norm_fst_le (b t)).trans (hA t ht)).trans (le_max_left _ _)
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right _ _)
    change ‖CFC.sqrt (b t).2‖ ^ 2 ≤ B
    rw [normF, frobSq_eq_trace, (posDef_isSymm (sqrt_posDef (hb t ht))).eq, sqrt_mul_sqrt (hb t ht)]
    exact (le_abs_self _).trans (hB t ht)

end RegularityAux

open RegularityAux

/-! ## The averages (2.3) -/

/-- (2.3): `g(a) = E_{ρ_a}[∇ log π]`, with `π = e^{-V} / ∫ e^{-V}`. -/
theorem score_eq_log_target (hV : UniformCurvature V) (a : Param d) :
    score V a =
      ∫ θ, gradient (fun y => Real.log (Real.exp (-V y) / ∫ x, Real.exp (-V x))) θ ∂law a := by
  simp only [SamplingExamplesAux.gradient_neg_add_const (log_target hV), integral_neg, score]

/-- (2.3): `H(a) = -E_{ρ_a}[∇² log π]`, with `π = e^{-V} / ∫ e^{-V}`. -/
theorem meanHess_eq_log_target (hV : UniformCurvature V) (a : Param d) (i j : Fin d) :
    meanHess V a i j =
      -∫ θ, hess (fun y => Real.log (Real.exp (-V y) / ∫ x, Real.exp (-V x))) θ i j ∂law a := by
  have e : fderiv ℝ (fun y => Real.log (Real.exp (-V y) / ∫ x, Real.exp (-V x))) =
      fun x => -fderiv ℝ V x := by
    funext x
    rw [funext (log_target hV), fderiv_add_const, fderiv_fun_neg]
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [hess, Matrix.of_apply, e, fderiv_fun_neg, _root_.neg_apply, neg_neg]

open scoped Matrix.Norms.L2Operator in
/-- Section 2.2: `g` and `H` are smooth on `𝒜`, an open set of `ℝᵈ × Sym(d)`, by Gaussian
smoothing. Here `ξ ↦ ξ.param = (0, I) + ξ` parametrizes `ℝᵈ × Sym(d)`. -/
theorem score_meanHess_contDiffOn (hV : UniformCurvature V) :
    IsOpen {ξ : Tan d | ξ.param.2.PosDef} ∧
      ContDiffOn ℝ ∞ (fun ξ : Tan d => score V ξ.param) {ξ | ξ.param.2.PosDef} ∧
      ContDiffOn ℝ ∞ (fun ξ : Tan d => meanHess V ξ.param) {ξ | ξ.param.2.PosDef} := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  refine ⟨isOpen_param, contDiffOn_euclidean.2 fun i => ?_, ?_⟩
  · refine (expect_contDiffOn (HessianVariationAux.pg_grad h i)).neg.congr fun ξ _ => ?_
    exact congrArg Neg.neg (eval_integral_piLp
      (fun i => (HessianVariationAux.pg_grad h i).integrable_law _) i)
  · have e : (fun ξ : Tan d => meanHess V ξ.param) = fun ξ => ∑ i, ∑ j,
        (∫ x, hess V x i j ∂law ξ.param) • Matrix.single i j (1 : ℝ) := by
      funext ξ
      conv_lhs => rw [Matrix.matrix_eq_sum_single (meanHess V ξ.param)]
      simp [meanHess, Matrix.smul_single]
    rw [e]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (expect_contDiffOn (HessianVariationAux.pg_hess h i j)).smul contDiffOn_const

/-! ## Uniqueness of local solutions -/

/-- Section 2.2: a solution `b` of the flow (2.6) given only on `[0, T]`, with positive definite
covariances, agrees there with the global flow from the same initial point. For a solution on
`[0, T)`, apply this on `[0, T']` for each `T' < T`. -/
theorem flow_unique_local (hV : UniformCurvature V) {a b : ℝ → Param d} {T : ℝ} (ha : IsFlow V a)
    (hb : ∀ t ∈ Icc 0 T, (b t).2.PosDef)
    (hm : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => (b s).1) (act (b t).2 (score V (b t))) (Icc 0 T) t)
    (hC : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (b s).2)
      ((b t).2 - (b t).2 * meanHess V (b t) * (b t).2) (Icc 0 T) t)
    (h0 : b 0 = a 0) : ∀ t ∈ Icc 0 T, b t = a t := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨α, β, h⟩ := ExistenceAux.normalized hV
  have db : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt b (ExistenceAux.flowField V (ExistenceAux.psi (b t))) (Icc 0 T) t :=
    fun t ht => by
      rw [ExistenceAux.flowField_psi (hb t ht)]
      exact (hm t ht).prodMk (hC t ht)
  have da : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt a (ExistenceAux.flowField V (ExistenceAux.psi (a t))) (Icc 0 T) t :=
    fun t ht => (ExistenceAux.flow_deriv ha ht.1).mono Icc_subset_Ici_self
  have cb : ContinuousOn b (Icc 0 T) := fun t ht => (db t ht).continuousWithinAt
  have ca : ContinuousOn a (Icc 0 T) := fun t ht => (da t ht).continuousWithinAt
  obtain ⟨N, hN⟩ := mem_region cb hb
  obtain ⟨M, hM⟩ := mem_region ca fun t ht => ha.posDef t ht.1
  obtain ⟨K, hK⟩ := ExistenceAux.region_lipschitz h (max N M)
  have hmono : ∀ t ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici t] t := fun t ht =>
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun _ a => ExistenceAux.flowField V (ExistenceAux.psi a))
    (s := fun _ => ExistenceAux.region d (max N M)) (fun _ _ => hK) cb
    (fun t ht => (db t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmono t ht))
    (fun t ht => ?_) ca
    (fun t ht => (da t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmono t ht))
    (fun t ht => ?_) h0
  · obtain ⟨h1, h2, h3⟩ := hN t (Ico_subset_Icc_self ht)
    exact ⟨h1, h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2, h3⟩ := hM t (Ico_subset_Icc_self ht)
    exact ⟨h1, h2.trans (le_max_right _ _), h3.trans (le_max_right _ _)⟩

end FisherRaoGVI
