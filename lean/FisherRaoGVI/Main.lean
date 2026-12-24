module

public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Normal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic

/-! # Theorems 3.4, 4.1 and 4.2 -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

namespace MainAux

variable {d : ℕ} {V : Vec d → ℝ}

theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by
  simp [act]

theorem act_act_inv {S : Mat d} (hS : IsUnit S.det) (v : Vec d) : act S (act S⁻¹ v) = v := by
  rw [← act_mul, Matrix.mul_nonsing_inv _ hS]; simp [act]

theorem conj_cancel {S : Mat d} (hS : IsUnit S.det) (C : Mat d) :
    S * (S⁻¹ * C * S⁻¹ᵀ) * Sᵀ = C := by
  have h : S⁻¹ᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hS, Matrix.transpose_one]
  calc S * (S⁻¹ * C * S⁻¹ᵀ) * Sᵀ = S * S⁻¹ * C * (S⁻¹ᵀ * Sᵀ) := by simp only [mul_assoc]
    _ = C := by rw [h, Matrix.mul_nonsing_inv _ hS, one_mul, mul_one]

theorem pullA_injective {S : Mat d} (hS : IsUnit S.det) (b : Vec d) :
    Function.Injective (pullA S b) := by
  intro x y h
  have h1 : act S⁻¹ (x.1 - b) = act S⁻¹ (y.1 - b) := congrArg Prod.fst h
  have h2 : S⁻¹ * x.2 * S⁻¹ᵀ = S⁻¹ * y.2 * S⁻¹ᵀ := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · have := congrArg (act S) h1
    rw [act_act_inv hS, act_act_inv hS] at this
    exact sub_left_injective this
  · rw [← conj_cancel hS x.2, h2, conj_cancel hS]

/-! Loewner-order facts. -/

theorem smul_mono_left {A : Mat d} (hA : 0 ≤ A) {x y : ℝ} (h : x ≤ y) : x • A ≤ y • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.1 hA).smul (sub_nonneg.2 h)

theorem smul_mono_right {A B : Mat d} (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 h).smul hc

theorem one_posDef_smul {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul hc

theorem posDef_of_le {A B : Mat d} (hA : A.PosDef) (h : A ≤ B) : B.PosDef := by
  have := hA.add_posSemidef (Matrix.le_iff.1 h)
  rwa [add_sub_cancel] at this

theorem inv_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d))⁻¹ = c⁻¹ • (1 : Mat d) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_mul, one_smul]

/-- Inversion of two-sided scalar bounds. -/
theorem inv_bounds {M : Mat d} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (h : α • (1 : Mat d) ≤ M ∧ M ≤ β • (1 : Mat d)) :
    β⁻¹ • (1 : Mat d) ≤ M⁻¹ ∧ M⁻¹ ≤ α⁻¹ • (1 : Mat d) := by
  have hM := posDef_of_le (one_posDef_smul hα) h.1
  rw [← inv_smul_one hα, ← inv_smul_one (hα.trans_le hαβ)]
  exact ⟨inv_anti hM h.2, inv_anti (one_posDef_smul hα) h.1⟩

theorem optimal_bounds {α β : ℝ} (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt) :
    β⁻¹ • (1 : Mat d) ≤ opt.2 ∧ opt.2 ≤ α⁻¹ • (1 : Mat d) := by
  have h1 := inv_bounds h.pos h.le (meanHess_bounds h opt)
  rwa [← (optimal_stationary h ho).2, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 ho.posDef.isUnit)] at h1

theorem le_scalar {C : Mat d} (h : C.PosDef) : ∃ K : ℝ, 0 < K ∧ C ≤ K • (1 : Mat d) := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag (posDef_isSymm h)
  refine ⟨∑ i, |w i| + 1, by positivity, (diag_le_smul_one_iff h1 h2).2 fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (w i)]

theorem scalar_le {C : Mat d} (h : C.PosDef) : ∃ c : ℝ, 0 < c ∧ c • (1 : Mat d) ≤ C := by
  obtain ⟨K, hK, h1⟩ := le_scalar h.inv
  refine ⟨K⁻¹, inv_pos.2 hK, ?_⟩
  have := inv_anti h.inv h1
  rwa [inv_smul_one hK, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit)] at this

theorem exists_smul_le {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ c • A ≤ B := by
  obtain ⟨K, hK, h1⟩ := le_scalar hA
  obtain ⟨c, hc, h2⟩ := scalar_le hB
  refine ⟨c * K⁻¹, by positivity, (smul_mono_right h1 (by positivity)).trans ?_⟩
  rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hK.ne', mul_one]

theorem isClosed_psd : IsClosed {M : Mat d | 0 ≤ M} := by
  have : {M : Mat d | 0 ≤ M} =
      {M | Mᵀ = M} ∩ ⋂ v : Fin d → ℝ, {M | 0 ≤ v ⬝ᵥ (M *ᵥ v)} := by
    ext M
    simp [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [this]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun v => ?_)
  exact isClosed_le continuous_const (by fun_prop)

variable [NeZero d]

theorem le_of_smul_le {A : Mat d} (hA : A.PosDef) {x y : ℝ} (h : x • A ≤ y • A) : x ≤ y := by
  rw [Matrix.le_iff, ← sub_smul] at h
  have h1 := h.diag_nonneg (i := (0 : Fin d))
  have h2 := hA.diag_pos (i := (0 : Fin d))
  simp only [Matrix.smul_apply, smul_eq_mul] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 h2)

theorem lambdaMinRel_spec {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef) :
    0 < lambdaMinRel A B ∧ lambdaMinRel A B • A ≤ B := by
  obtain ⟨c, hc, h1⟩ := exists_smul_le hA hB
  obtain ⟨e, he, h2⟩ := exists_smul_le hB hA
  have hbdd : BddAbove {c : ℝ | c • A ≤ B} := by
    refine ⟨e⁻¹, fun x hx => le_of_smul_le hA ?_⟩
    have := smul_mono_right h2 (inv_pos.2 he).le
    rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at this
    exact le_trans hx this
  have hcl : IsClosed {c : ℝ | c • A ≤ B} := by
    have : {c : ℝ | c • A ≤ B} = (fun c : ℝ => B - c • A) ⁻¹' {M : Mat d | 0 ≤ M} := by
      ext c; simp [sub_nonneg]
    rw [this]
    exact isClosed_psd.preimage (by fun_prop)
  exact ⟨hc.trans_le (le_csSup hbdd h1), hcl.csSup_mem ⟨c, h1⟩ hbdd⟩

theorem lambdaMaxRel_spec {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef) :
    B ≤ lambdaMaxRel A B • A := by
  obtain ⟨c, hc, h1⟩ := exists_smul_le hA hB
  obtain ⟨e, he, h2⟩ := exists_smul_le hB hA
  have hbdd : BddBelow {c : ℝ | B ≤ c • A} :=
    ⟨c, fun x hx => le_of_smul_le hA (h1.trans hx)⟩
  have hcl : IsClosed {c : ℝ | B ≤ c • A} := by
    have : {c : ℝ | B ≤ c • A} = (fun c : ℝ => c • A - B) ⁻¹' {M : Mat d | 0 ≤ M} := by
      ext c; simp [sub_nonneg]
    rw [this]
    exact isClosed_psd.preimage (by fun_prop)
  refine hcl.csInf_mem ⟨e⁻¹, ?_⟩ hbdd
  have := smul_mono_right h2 (inv_pos.2 he).le
  rwa [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at this

/-- `P`-normalized coordinates with `β / α = κ_aff`. -/
theorem setup (hV : UniformCurvature V) : ∃ (S : Mat d) (α β : ℝ), IsUnit S.det ∧
    Normalized (pullV V S 0) α β ∧ β / α = kappaAff V := by
  obtain ⟨P, hP, hκ⟩ := exists_kappaAff hV
  exact ⟨CFC.sqrt P, _, _, (sqrt_posDef hP).det_pos.ne'.isUnit, normalized_pull hV hP 0, hκ⟩

end MainAux

variable {d : ℕ} [NeZero d] {V : Vec d → ℝ}

namespace MainAux

omit [NeZero d] in
/-- The pulled back inverse-Hessian initialization satisfies the normalized bounds. -/
theorem hess_init_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) {α β : ℝ}
    (h : Normalized (pullV V S 0) α β) {a : Param d} {x : Vec d} (ha : a.2 = (hess V x)⁻¹) :
    β⁻¹ • (1 : Mat d) ≤ (pullA S 0 a).2 ∧ (pullA S 0 a).2 ≤ α⁻¹ • (1 : Mat d) := by
  have : (pullA S 0 a).2 = (hess (pullV V S 0) (act S⁻¹ (x - 0)))⁻¹ := by
    rw [← hess_inv_pull hS hV.contDiff, ← ha]; rfl
  rw [this]
  exact inv_bounds h.pos h.le (h.bounds _)

/-- Covariance bounds of an arbitrary initialization in normalized coordinates. -/
theorem init_bounds {S : Mat d} (hS : IsUnit S.det) (hV : UniformCurvature V) {α β : ℝ}
    (h : Normalized (pullV V S 0) α β) {opt a : Param d} (ho : IsOptimal V opt)
    (ha : a.2.PosDef) :
    (lambdaMinRel opt.2 a.2 / β) • (1 : Mat d) ≤ (pullA S 0 a).2 ∧
      (pullA S 0 a).2 ≤ (max 1 (lambdaMaxRel opt.2 a.2) / α) • (1 : Mat d) := by
  have ho' : IsOptimal (pullV V S 0) (pullA S 0 opt) := isOptimal_pull hS hV.contDiff ho
  have ha' : (pullA S 0 a).2.PosDef := (pullA_posDef hS).2 ha
  have hb := optimal_bounds h ho'
  have h1 := lambdaMinRel_spec ho'.posDef ha'
  have h2 := lambdaMaxRel_spec ho'.posDef ha'
  have e1 : lambdaMinRel (pullA S 0 opt).2 (pullA S 0 a).2 = lambdaMinRel opt.2 a.2 :=
    lambdaMinRel_pull hS _ _
  have e2 : lambdaMaxRel (pullA S 0 opt).2 (pullA S 0 a).2 = lambdaMaxRel opt.2 a.2 :=
    lambdaMaxRel_pull hS _ _
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · rw [div_eq_mul_inv, mul_smul]
    exact (smul_mono_right hb.1 h1.1.le).trans h1.2
  · rw [div_eq_mul_inv, mul_smul]
    exact (h2.trans (smul_mono_left (Matrix.nonneg_iff_posSemidef.2 ho'.posDef.posSemidef)
      (le_max_right _ _))).trans
      (smul_mono_right hb.2 (zero_le_one.trans (le_max_left _ _)))

/-- The iteration count of Theorem 4.2 brings the exponential factor below `ε / Δ`. -/
theorem count_bound {τ κ G ε N₀ n : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hε : 0 < ε) (hG : ε < G)
    (hn : 24 * κ / τ * Real.log (G / ε) ≤ n - N₀) :
    Real.exp (-((n - N₀) * τ / (24 * κ))) * G ≤ ε := by
  have hG0 := hε.trans hG
  have h1 : Real.log (G / ε) ≤ (n - N₀) * τ / (24 * κ) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.log (G / ε) * (24 * κ) = 24 * κ / τ * Real.log (G / ε) * τ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn hτ.le
  calc _ ≤ Real.exp (-Real.log (G / ε)) * G := by gcongr
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

end MainAux

/-- `a⋆` exists and is unique under Assumption 2.1. -/
theorem existsUnique_optimal (hV : UniformCurvature V) : ∃! a : Param d, IsOptimal V a := by
  obtain ⟨S, α, β, hS, h, -⟩ := MainAux.setup hV
  obtain ⟨a', ha'⟩ := exists_optimal h
  obtain ⟨a, rfl⟩ := pullA_surjective (b := (0 : Vec d)) hS a'
  have hp : a.2.PosDef := (pullA_posDef hS).1 ha'.posDef
  refine ⟨a, ⟨hp, fun b hb => ?_⟩, fun b hb => ?_⟩
  · rw [← objective_pull (b := 0) hS hV.contDiff hp, ← objective_pull (b := 0) hS hV.contDiff hb]
    exact ha'.le _ ((pullA_posDef hS).2 hb)
  · exact MainAux.pullA_injective hS 0
      (optimal_unique h (isOptimal_pull hS hV.contDiff hb) ha')

/-- (2.14): `κ_aff ≤ κ_⋆ ≤ κ_aff²`. -/
theorem kappa_comparison (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt) :
    kappaAff V ≤ kappaRel V opt.2 ∧ kappaRel V opt.2 ≤ kappaAff V ^ 2 := by
  refine ⟨kappaAff_le hV ho.posDef, ?_⟩
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hα := h.pos
  have hβ := hα.trans_le h.le
  have hC := ho.posDef.inv
  obtain ⟨hcb, hα0, -⟩ := curvature_rel hV ho.posDef
  have hb := meanHess_bounds h (pullA S 0 opt)
  rw [← (optimal_stationary h (isOptimal_pull hS hV.contDiff ho)).2] at hb
  have hinv : (pullA S 0 opt).2⁻¹ = Sᵀ * opt.2⁻¹ * S := by
    have hT : IsUnit Sᵀ.det := by rwa [Matrix.det_transpose]
    rw [pullA, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hS,
      Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hT, mul_assoc]
  have key (θ : Vec d) : (α / β) • opt.2⁻¹ ≤ hess V θ ∧ hess V θ ≤ (β / α) • opt.2⁻¹ := by
    have hθ := h.bounds (act S⁻¹ θ)
    rw [hess_pullV hV.contDiff, zero_add, MainAux.act_act_inv hS] at hθ
    have back (A : Mat d) : (S⁻¹)ᵀ * (Sᵀ * A * S) * S⁻¹ = A := by
      have e : (S⁻¹)ᵀ * Sᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hS, Matrix.transpose_one]
      calc _ = ((S⁻¹)ᵀ * Sᵀ) * A * (S * S⁻¹) := by simp only [mul_assoc]
        _ = A := by rw [e, Matrix.mul_nonsing_inv _ hS, one_mul, mul_one]
    have h1 : Sᵀ * ((α / β) • opt.2⁻¹) * S ≤ Sᵀ * hess V θ * S := by
      rw [mul_smul_comm, smul_mul_assoc, ← hinv]
      refine (MainAux.smul_mono_right hb.2 (by positivity)).trans ?_
      rw [smul_smul, div_mul_cancel₀ _ hβ.ne']
      exact hθ.1
    have h2 : Sᵀ * hess V θ * S ≤ Sᵀ * ((β / α) • opt.2⁻¹) * S := by
      rw [mul_smul_comm, smul_mul_assoc, ← hinv]
      refine le_trans ?_ (MainAux.smul_mono_right hb.1 (by positivity))
      rw [smul_smul, div_mul_cancel₀ _ hα.ne']
      exact hθ.2
    have h1' := conj_le S⁻¹ h1
    have h2' := conj_le S⁻¹ h2
    rw [back, back] at h1' h2'
    exact ⟨h1', h2'⟩
  have hlo : α / β ≤ alphaRel V opt.2 :=
    le_csSup ⟨betaRel V opt.2, fun x hx => MainAux.le_of_smul_le hC ((hx 0).trans (hcb 0).2)⟩
      fun θ => (key θ).1
  have hup : betaRel V opt.2 ≤ β / α :=
    csInf_le ⟨alphaRel V opt.2, fun x hx => MainAux.le_of_smul_le hC ((hcb 0).1.trans (hx 0))⟩
      fun θ => (key θ).2
  calc kappaRel V opt.2 ≤ (β / α) / (α / β) :=
        div_le_div₀ (by positivity) hup (by positivity) hlo
    _ = kappaAff V ^ 2 := by rw [← hκ]; field_simp

/-- Theorem 3.4, (3.6): inverse-Hessian initialization. -/
theorem flow_hessian_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) (x : Vec d) (h0 : (a 0).2 = (hess V x)⁻¹) {t : ℝ}
    (ht : 0 ≤ t) :
    gap V opt (a t) ≤ Real.exp (-2 * t / kappaAff V) * gap V opt (a 0) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hb := MainAux.hess_init_pull hV hS h h0
  have := h.flow_rate (isOptimal_pull hS hV.contDiff ho) (isFlow_pull (b := 0) hS hV hf)
    hb.1 hb.2 ht
  rwa [hκ, gap_pull hS hV.contDiff ho.posDef (hf.posDef t ht),
    gap_pull hS hV.contDiff ho.posDef (hf.posDef 0 le_rfl)] at this

/-- Theorem 3.4, (3.7): arbitrary initial covariance. -/
theorem flow_arbitrary_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ} (ht : 0 ≤ t) :
    gap V opt (a t) ≤ Real.exp (1 / kappaAff V) * gap V opt (a 0) *
      (1 + min 1 (lambdaMinRel opt.2 (a 0).2) * (Real.exp t - 1)) ^ (-2 / kappaAff V) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have ha := hf.posDef 0 le_rfl
  have hl := (MainAux.lambdaMinRel_spec ho.posDef ha).1
  have hb := MainAux.init_bounds hS hV h ho ha
  have hβ := h.pos.trans_le h.le
  have h1 : (min 1 (lambdaMinRel opt.2 (a 0).2) / β) • (1 : Mat d) ≤ (pullA S 0 (a 0)).2 :=
    (MainAux.smul_mono_left (Matrix.nonneg_iff_posSemidef.2 Matrix.PosSemidef.one)
      (div_le_div_of_nonneg_right (min_le_right _ _) hβ.le)).trans hb.1
  have := h.flow_rate_arbitrary (isOptimal_pull hS hV.contDiff ho)
    (isFlow_pull (b := 0) hS hV hf) (lt_min one_pos hl) (min_le_left _ _) h1 ht
  rwa [hκ, gap_pull hS hV.contDiff ho.posDef (hf.posDef t ht),
    gap_pull hS hV.contDiff ho.posDef ha] at this

/-- Theorem 3.4, (3.8): time to reach gap `ε`. -/
theorem flow_time (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt (a 0)) {t : ℝ}
    (ht : max 0 (Real.log (1 / lambdaMinRel opt.2 (a 0).2))
      + kappaAff V / 2 * Real.log (gap V opt (a 0) / ε) + 1 / 2 ≤ t) :
    gap V opt (a t) ≤ ε := by
  have hκ : 0 < kappaAff V := one_pos.trans_le (one_le_kappaAff hV)
  have hl := (MainAux.lambdaMinRel_spec ho.posDef (hf.posDef 0 le_rfl)).1
  have hG := hε.trans hε'
  have hlog : 0 < Real.log (gap V opt (a 0) / ε) :=
    Real.log_pos ((one_lt_div hε).2 hε')
  have ht0 : 0 ≤ t := by
    have := le_max_left 0 (Real.log (1 / lambdaMinRel opt.2 (a 0).2))
    have : 0 ≤ kappaAff V / 2 * Real.log (gap V opt (a 0) / ε) := by positivity
    linarith
  refine (flow_arbitrary_init hV ho hf ht0).trans ?_
  set l := lambdaMinRel opt.2 (a 0).2
  set G := gap V opt (a 0)
  set κ := kappaAff V
  have hζ : 0 < min 1 l := lt_min one_pos hl
  have hζl : -Real.log (min 1 l) ≤ max 0 (Real.log (1 / l)) := by
    rcases min_choice 1 l with h | h <;> rw [h]
    · simp
    · rw [one_div, Real.log_inv]; exact le_max_right _ _
  have hx : 0 < min 1 l * Real.exp t := by positivity
  have h1 : min 1 l * Real.exp t ≤ 1 + min 1 l * (Real.exp t - 1) := by
    linarith [min_le_left 1 l]
  have h2 : (1 + min 1 l * (Real.exp t - 1)) ^ (-2 / κ) ≤ (min 1 l * Real.exp t) ^ (-2 / κ) :=
    Real.rpow_le_rpow_of_nonpos hx h1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hκ.le)
  have h3 : (min 1 l * Real.exp t) ^ (-2 / κ) ≤
      Real.exp (-(1 / κ) - Real.log (G / ε)) := by
    rw [Real.rpow_def_of_pos hx, Real.log_mul hζ.ne' (Real.exp_pos t).ne', Real.log_exp,
      Real.exp_le_exp]
    have h4 : κ / 2 * Real.log (G / ε) + 1 / 2 ≤ Real.log (min 1 l) + t := by linarith
    calc (Real.log (min 1 l) + t) * (-2 / κ)
        ≤ (κ / 2 * Real.log (G / ε) + 1 / 2) * (-2 / κ) :=
          mul_le_mul_of_nonpos_right h4 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hκ.le)
      _ = _ := by field_simp; ring
  calc Real.exp (1 / κ) * G * (1 + min 1 l * (Real.exp t - 1)) ^ (-2 / κ)
      ≤ Real.exp (1 / κ) * G * Real.exp (-(1 / κ) - Real.log (G / ε)) := by
        gcongr; exact h2.trans h3
    _ = ε := by
        rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity)]
        have := (Real.exp_pos (1 / κ)).ne'
        field_simp

/-- Theorem 4.1 for the Riemannian update. -/
theorem riem_hessian_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (m x : Vec d) (n : ℕ) :
    gap V opt ((riemUpdate V (2 * kappaAff V)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤
      (1 - 2 / (9 * kappaAff V ^ 2)) ^ n * gap V opt (m, (hess V x)⁻¹) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hb := MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV hS h rfl
  have ha : (hess V x)⁻¹.PosDef := (pullA_posDef (a := (m, (hess V x)⁻¹)) hS).1
    (MainAux.posDef_of_le (MainAux.one_posDef_smul (inv_pos.2 (h.pos.trans_le h.le))) hb.1)
  have := h.riem_rate (isOptimal_pull hS hV.contDiff ho) hb.1 hb.2 n
  have hi := riemUpdate_iterate_pull (b := 0) (a := (m, (hess V x)⁻¹)) hS hV ha
    (2 * kappaAff V)⁻¹ n
  rwa [hκ, hi.2, gap_pull hS hV.contDiff ho.posDef hi.1,
    gap_pull hS hV.contDiff ho.posDef ha] at this

/-- Theorem 4.1 for the Bregman update. -/
theorem breg_hessian_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (m x : Vec d) (n : ℕ) :
    gap V opt ((bregUpdate V (2 * kappaAff V)⁻¹)^[n] (m, (hess V x)⁻¹)) ≤
      (1 - 2 / (9 * kappaAff V ^ 2)) ^ n * gap V opt (m, (hess V x)⁻¹) := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hb := MainAux.hess_init_pull (a := (m, (hess V x)⁻¹)) hV hS h rfl
  have ha : (hess V x)⁻¹.PosDef := (pullA_posDef (a := (m, (hess V x)⁻¹)) hS).1
    (MainAux.posDef_of_le (MainAux.one_posDef_smul (inv_pos.2 (h.pos.trans_le h.le))) hb.1)
  have := h.breg_rate (isOptimal_pull hS hV.contDiff ho) hb.1 hb.2 n
  have hi := bregUpdate_iterate_pull (b := 0) (a := (m, (hess V x)⁻¹)) hS hV ha
    (τ := (2 * kappaAff V)⁻¹) (by have := one_le_kappaAff hV; positivity) n
  rwa [hκ, hi.2, gap_pull hS hV.contDiff ho.posDef hi.1,
    gap_pull hS hV.contDiff ho.posDef ha] at this

/-- Theorem 4.2 for the Riemannian update, with the constants of its proof. -/
theorem riem_arbitrary_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : Param d} (ha : a.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ (2 * kappaAff V * max 1 (lambdaMaxRel opt.2 a.2))⁻¹) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < gap V opt a) {n : ℕ}
    (hn : ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a.2))⌉₊
      + ⌈24 * kappaAff V / τ * Real.log (gap V opt a / ε)⌉₊ ≤ n) :
    gap V opt ((riemUpdate V τ)^[n] a) ≤ ε := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hκ0 : 0 < kappaAff V := one_pos.trans_le (one_le_kappaAff hV)
  have hl := (MainAux.lambdaMinRel_spec ho.posDef ha).1
  have hb := MainAux.init_bounds hS hV h ho ha
  have hi := riemUpdate_iterate_pull (b := 0) hS hV ha τ n
  have hΛ : α⁻¹ ≤ max 1 (lambdaMaxRel opt.2 a.2) / α := by
    rw [← one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) h.pos.le
  have hτ2 : τ ≤ (2 * (β * (max 1 (lambdaMaxRel opt.2 a.2) / α)))⁻¹ := by
    convert hτ' using 2; rw [← hκ]; ring
  have := h.riem_rate_arbitrary (isOptimal_pull hS hV.contDiff ho) hl hb.1 hb.2 hΛ hτ hτ2
    (Nat.le_ceil _) (le_trans (Nat.le_add_right _ _) hn)
  rw [hκ, hi.2, gap_pull hS hV.contDiff ho.posDef hi.1,
    gap_pull hS hV.contDiff ho.posDef ha] at this
  refine this.trans (MainAux.count_bound hτ hκ0 hε hε' ?_)
  have h1 := Nat.le_ceil (24 * kappaAff V / τ * Real.log (gap V opt a / ε))
  have h2 : ((_ + _ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
  push_cast at h2
  linarith

/-- Theorem 4.2 for the Bregman update, with the constants of its proof. -/
theorem breg_arbitrary_init (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    {a : Param d} (ha : a.2.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ (kappaAff V * max 1 (lambdaMaxRel opt.2 a.2))⁻¹) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < gap V opt a) {n : ℕ}
    (hn : ⌈2 / τ * max 0 (Real.log (1 / lambdaMinRel opt.2 a.2))⌉₊
      + ⌈24 * kappaAff V / τ * Real.log (gap V opt a / ε)⌉₊ ≤ n) :
    gap V opt ((bregUpdate V τ)^[n] a) ≤ ε := by
  obtain ⟨S, α, β, hS, h, hκ⟩ := MainAux.setup hV
  have hκ0 : 0 < kappaAff V := one_pos.trans_le (one_le_kappaAff hV)
  have hl := (MainAux.lambdaMinRel_spec ho.posDef ha).1
  have hb := MainAux.init_bounds hS hV h ho ha
  have hi := bregUpdate_iterate_pull (b := 0) hS hV ha hτ n
  have hΛ : α⁻¹ ≤ max 1 (lambdaMaxRel opt.2 a.2) / α := by
    rw [← one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) h.pos.le
  have hτ2 : τ ≤ (β * (max 1 (lambdaMaxRel opt.2 a.2) / α))⁻¹ := by
    convert hτ' using 2; rw [← hκ]; ring
  have := h.breg_rate_arbitrary (isOptimal_pull hS hV.contDiff ho) hl hb.1 hb.2 hΛ hτ hτ2
    (Nat.le_ceil _) (le_trans (Nat.le_add_right _ _) hn)
  rw [hκ, hi.2, gap_pull hS hV.contDiff ho.posDef hi.1,
    gap_pull hS hV.contDiff ho.posDef ha] at this
  refine this.trans (MainAux.count_bound hτ hκ0 hε hε' ?_)
  have h1 := Nat.le_ceil (24 * kappaAff V / τ * Real.log (gap V opt a / ε))
  have h2 : ((_ + _ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
  push_cast at h2
  linarith

end FisherRaoGVI
