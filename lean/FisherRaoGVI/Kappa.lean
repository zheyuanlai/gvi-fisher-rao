module

public import FisherRaoGVI.Affine
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Matrix.Order

/-! # Condition numbers: Definition 2.4, Proposition 2.5 -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} [NeZero d] {V : Vec d → ℝ}

namespace KappaAux

omit [NeZero d] in
theorem isClosed_nonneg : IsClosed {M : Mat d | 0 ≤ M} := by
  have : {M : Mat d | 0 ≤ M} =
      {M | Mᴴ = M} ∩ ⋂ x : Fin d → ℝ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [this]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop))

omit [NeZero d] in
theorem isClosed_le' {X : Type*} [TopologicalSpace X] {f g : X → Mat d} (hf : Continuous f)
    (hg : Continuous g) : IsClosed {x | f x ≤ g x} := by
  have h : {x | f x ≤ g x} = (fun x => g x - f x) ⁻¹' {M : Mat d | 0 ≤ M} :=
    Set.ext fun x => (sub_nonneg (a := g x) (b := f x)).symm
  exact h ▸ isClosed_nonneg.preimage (hg.sub hf)

omit [NeZero d] in
theorem smul_mono {A B : Mat d} {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 h).smul hc

theorem le_of_smul {Q : Mat d} (hQ : Q.PosDef) {a b : ℝ} (h : a • Q ≤ b • Q) : a ≤ b := by
  have h1 := (Matrix.le_iff.1 h).trace_nonneg
  rw [← sub_smul, Matrix.trace_smul, smul_eq_mul] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hQ.trace_pos)

omit [NeZero d] in
theorem exists_upper {Q : Mat d} (hQ : Q.IsSymm) : ∃ u : ℝ, 0 < u ∧ Q ≤ u • (1 : Mat d) := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hQ
  have h0 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ i, |w i|, by linarith, (diag_le_smul_one_iff h1 h2).2 fun i => ?_⟩
  have := Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ i)
  linarith [le_abs_self (w i)]

omit [NeZero d] in
/-- `c I ≼ Q` and `I ≼ C Q` for a positive definite `Q`. -/
theorem exists_bounds {Q : Mat d} (hQ : Q.PosDef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ c • Q ≤ 1 ∧ 1 ≤ C • Q := by
  obtain ⟨u, hu, h⟩ := exists_upper (posDef_isSymm hQ)
  obtain ⟨v, hv, h'⟩ := exists_upper (posDef_isSymm hQ.inv)
  refine ⟨u⁻¹, v, inv_pos.2 hu, hv, ?_, ?_⟩
  · simpa [smul_smul, hu.ne'] using smul_mono (inv_pos.2 hu).le h
  · have h2 := inv_anti hQ.inv h'
    have h3 : (v • (1 : Mat d))⁻¹ = v⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      simp [smul_smul, hv.ne']
    rw [h3, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQ.isUnit)] at h2
    simpa [smul_smul, hv.ne'] using smul_mono hv.le h2

/-- The two sets of admissible constants have extreme elements. -/
theorem extremes (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    IsGreatest {α | ∀ θ, α • P⁻¹ ≤ hess V θ} (alphaRel V P) ∧
      IsLeast {β | ∀ θ, hess V θ ≤ β • P⁻¹} (betaRel V P) ∧ 0 < alphaRel V P := by
  obtain ⟨α, β, hα, hαβ, hb⟩ := hV.bounds
  simp only [CurvatureBounds, inv_one] at hb
  obtain ⟨c, C, hc, hC, h1, h2⟩ := exists_bounds hP.inv
  have hA : α * c ∈ {α | ∀ θ, α • P⁻¹ ≤ hess V θ} := fun θ => by
    rw [mul_smul]; exact (smul_mono hα.le h1).trans (hb θ).1
  have hB : β * C ∈ {β | ∀ θ, hess V θ ≤ β • P⁻¹} := fun θ => by
    rw [mul_smul]; exact (hb θ).2.trans (smul_mono (hα.le.trans hαβ) h2)
  have hbdd : BddAbove {α | ∀ θ, α • P⁻¹ ≤ hess V θ} :=
    ⟨_, fun a ha => le_of_smul hP.inv ((ha 0).trans (hB 0))⟩
  have hbdd' : BddBelow {β | ∀ θ, hess V θ ≤ β • P⁻¹} :=
    ⟨_, fun b h => le_of_smul hP.inv ((hA 0).trans (h 0))⟩
  refine ⟨⟨?_, fun a ha => le_csSup hbdd ha⟩, ⟨?_, fun a ha => csInf_le hbdd' ha⟩,
    (mul_pos hα hc).trans_le (le_csSup hbdd hA)⟩
  · refine IsClosed.csSup_mem ?_ ⟨_, hA⟩ hbdd
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ => isClosed_le' (by fun_prop) (by fun_prop)
  · refine IsClosed.csInf_mem ?_ ⟨_, hB⟩ hbdd'
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ => isClosed_le' (by fun_prop) (by fun_prop)

end KappaAux

open KappaAux

/-- The best constants `α_P`, `β_P` are attained, positive and ordered. -/
theorem curvature_rel (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    CurvatureBounds V P (alphaRel V P) (betaRel V P) ∧ 0 < alphaRel V P ∧
      alphaRel V P ≤ betaRel V P := by
  obtain ⟨h1, h2, h3⟩ := extremes hV hP
  exact ⟨fun θ => ⟨h1.1 θ, h2.1 θ⟩, h3, le_of_smul hP.inv ((h1.1 0).trans (h2.1 0))⟩

namespace KappaAux

omit [NeZero d] in
theorem smul_inv {P : Mat d} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) : (c • P)⁻¹ = c⁻¹ • P⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne',
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit), one_smul]

theorem one_le_kappaRel (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    1 ≤ kappaRel V P := by
  obtain ⟨-, h1, h2⟩ := curvature_rel hV hP
  exact (one_le_div h1).2 h2

theorem bddBelow (hV : UniformCurvature V) :
    BddBelow (Set.range fun P : {P : Mat d // P.PosDef} => kappaRel V P.1) :=
  ⟨1, by rintro _ ⟨P, rfl⟩; exact one_le_kappaRel hV P.2⟩

omit [NeZero d] in
theorem entry_bound {G : Mat d} {β : ℝ} (h0 : 0 ≤ G) (h : G ≤ β • (1 : Mat d)) (i j : Fin d) :
    |G i j| ≤ √(d * β ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have hs : G.IsSymm := (Matrix.nonneg_iff_posSemidef.1 h0).1
  have hf : G i j ^ 2 ≤ frobSq G :=
    (Finset.single_le_sum (f := fun j => G i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, G i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  refine hf.trans ?_
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag hs
  rw [← zero_smul ℝ (1 : Mat d), smul_one_le_diag_iff h1 h2] at h0
  rw [diag_le_smul_one_iff h1 h2] at h
  rw [frobSq_diag h2]
  refine (Finset.sum_le_card_nsmul _ _ (β ^ 2) fun i _ => ?_).trans (by simp)
  exact pow_le_pow_left₀ (h0 i) (h i) 2

/-- The scaled precisions `G` with `G ≼ ∇²V ≼ k G` and `1 ≤ k ≤ K`. -/
def feasible (V : Vec d → ℝ) (K : ℝ) : Set (ℝ × Mat d) :=
  {p | (1 ≤ p.1 ∧ p.1 ≤ K) ∧ ∀ θ, p.2 ≤ hess V θ ∧ hess V θ ≤ p.1 • p.2}

omit [NeZero d] in
theorem feasible_posDef (hV : UniformCurvature V) {K : ℝ} {p : ℝ × Mat d}
    (hp : p ∈ feasible V K) : p.2.PosDef := by
  obtain ⟨α, β, hα, -, hb⟩ := hV.bounds
  simp only [CurvatureBounds, inv_one] at hb
  have hk : 0 < p.1 := one_pos.trans_le hp.1.1
  have h := smul_mono (inv_pos.2 hk).le ((hb 0).1.trans (hp.2 0).2)
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at h
  have h1 : ((p.1⁻¹ * α) • (1 : Mat d)).PosDef :=
    Matrix.PosDef.one.smul (mul_pos (inv_pos.2 hk) hα)
  simpa using h1.add_posSemidef (Matrix.le_iff.1 h)

omit [NeZero d] in
theorem isCompact_feasible (hV : UniformCurvature V) (K : ℝ) : IsCompact (feasible V K) := by
  obtain ⟨α, β, hα, -, hb⟩ := hV.bounds
  simp only [CurvatureBounds, inv_one] at hb
  have hbox : IsCompact (Set.Icc 1 K ×ˢ Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d =>
      Set.Icc (-√(d * β ^ 2)) √(d * β ^ 2)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ fun p hp => ⟨hp.1, fun i _ j _ => abs_le.1 ?_⟩
  · simp only [feasible, Set.ofPred_and, Set.ofPred_forall]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_iInter fun θ =>
        (isClosed_le' (by fun_prop) (by fun_prop)).inter
          (isClosed_le' (by fun_prop) (by fun_prop)))
  · exact entry_bound (Matrix.nonneg_iff_posSemidef.2 (feasible_posDef hV hp).posSemidef)
      ((hp.2 0).1.trans (hb 0).2) i j

/-- Every reference covariance gives a feasible pair. -/
theorem mem_feasible (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) {K : ℝ}
    (hK : kappaRel V P ≤ K) : (kappaRel V P, alphaRel V P • P⁻¹) ∈ feasible V K := by
  obtain ⟨h1, h2, -⟩ := curvature_rel hV hP
  refine ⟨⟨one_le_kappaRel hV hP, hK⟩, fun θ => ⟨(h1 θ).1, ?_⟩⟩
  rw [smul_smul, kappaRel, div_mul_cancel₀ _ h2.ne']
  exact (h1 θ).2

/-- Conversely, a feasible pair bounds the condition number of `G⁻¹`. -/
theorem kappaRel_le_of_feasible (hV : UniformCurvature V) {K : ℝ} {p : ℝ × Mat d}
    (hp : p ∈ feasible V K) : kappaRel V p.2⁻¹ ≤ p.1 := by
  have hG := feasible_posDef hV hp
  obtain ⟨h1, h2, h3⟩ := extremes hV hG.inv
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit)] at h1 h2
  have ha : 1 ≤ alphaRel V p.2⁻¹ := h1.2 fun θ => by rw [one_smul]; exact (hp.2 θ).1
  have hb : betaRel V p.2⁻¹ ≤ p.1 := h2.2 fun θ => (hp.2 θ).2
  rw [kappaRel, div_le_iff₀ h3]
  nlinarith [hp.1.1]

omit [NeZero d] in
theorem le_conj_iff {S : Mat d} (hS : IsUnit S.det) {A B : Mat d} :
    A ≤ Sᵀ * B * S ↔ S⁻¹ᵀ * A * S⁻¹ ≤ B := by
  have h1 := Matrix.mul_nonsing_inv _ hS
  have h2 := Matrix.nonsing_inv_mul _ hS
  have h1' : S⁻¹ᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have h2' : Sᵀ * S⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  constructor <;> intro h
  · have := conj_le S⁻¹ h
    rwa [show S⁻¹ᵀ * (Sᵀ * B * S) * S⁻¹ = (S⁻¹ᵀ * Sᵀ) * B * (S * S⁻¹) by
      simp only [mul_assoc], h1, h1', one_mul, mul_one] at this
  · have := conj_le S h
    rwa [show Sᵀ * (S⁻¹ᵀ * A * S⁻¹) * S = (Sᵀ * S⁻¹ᵀ) * A * (S⁻¹ * S) by
      simp only [mul_assoc], h2, h2', one_mul, mul_one] at this

omit [NeZero d] in
theorem conj_le_iff {S : Mat d} (hS : IsUnit S.det) {A B : Mat d} :
    Sᵀ * B * S ≤ A ↔ B ≤ S⁻¹ᵀ * A * S⁻¹ := by
  have h := le_conj_iff hS (A := -A) (B := -B)
  simpa only [mul_neg, neg_mul, neg_le_neg_iff] using h

omit [NeZero d] in
theorem inv_conj (S P : Mat d) (c : ℝ) :
    c • (S * P * Sᵀ)⁻¹ = S⁻¹ᵀ * (c • P⁻¹) * S⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

omit [NeZero d] in
theorem forall_shift {S : Mat d} (hS : IsUnit S.det) (b : Vec d) {p : Vec d → Prop} :
    (∀ z, p (b + act S z)) ↔ ∀ θ, p θ := by
  refine ⟨fun h θ => ?_, fun h z => h _⟩
  have := h (act S⁻¹ (θ - b))
  rwa [show act S (act S⁻¹ (θ - b)) = θ - b by
    simp only [act, ← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ hS,
      map_one, one_apply_eq_self], add_sub_cancel] at this

omit [NeZero d] in
theorem kappaRel_pull (hV : ContDiff ℝ 2 V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    (P : Mat d) : kappaRel (pullV V S b) P = kappaRel V (S * P * Sᵀ) := by
  have ha : alphaRel (pullV V S b) P = alphaRel V (S * P * Sᵀ) := by
    refine congrArg sSup (Set.ext fun a => ?_)
    simp only [Set.mem_ofPred_eq, hess_pullV hV, le_conj_iff hS, inv_conj]
    exact forall_shift hS b (p := fun θ => S⁻¹ᵀ * (a • P⁻¹) * S⁻¹ ≤ hess V θ)
  have hb : betaRel (pullV V S b) P = betaRel V (S * P * Sᵀ) := by
    refine congrArg sInf (Set.ext fun a => ?_)
    simp only [Set.mem_ofPred_eq, hess_pullV hV, conj_le_iff hS, inv_conj]
    exact forall_shift hS b (p := fun θ => hess V θ ≤ S⁻¹ᵀ * (a • P⁻¹) * S⁻¹)
  rw [kappaRel, ha, hb, kappaRel]

omit [NeZero d] in
theorem posDef_conj {S : Mat d} (hS : IsUnit S.det) {P : Mat d} (hP : P.PosDef) :
    (S * P * Sᵀ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff
    ((Matrix.isUnit_iff_isUnit_det _).2 hS)).2 hP

end KappaAux

theorem kappaRel_smul (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    kappaRel V (c • P) = kappaRel V P := by
  obtain ⟨h1, h2, -⟩ := extremes hV hP
  have e : ∀ a : ℝ, a • (c • P)⁻¹ = (a / c) • P⁻¹ := fun a => by
    rw [smul_inv hP hc, smul_smul, div_eq_mul_inv]
  have ha : alphaRel V (c • P) = c * alphaRel V P := by
    refine IsGreatest.csSup_eq ⟨fun θ => ?_, fun a h => ?_⟩
    · rw [e, mul_div_cancel_left₀ _ hc.ne']; exact h1.1 θ
    · rw [mul_comm, ← div_le_iff₀ hc]
      exact h1.2 fun θ => by rw [← e]; exact h θ
  have hb : betaRel V (c • P) = c * betaRel V P := by
    refine IsLeast.csInf_eq ⟨fun θ => ?_, fun a h => ?_⟩
    · rw [e, mul_div_cancel_left₀ _ hc.ne']; exact h2.1 θ
    · rw [mul_comm, ← le_div_iff₀ hc]
      exact h2.2 fun θ => by rw [← e]; exact h θ
  rw [kappaRel, ha, hb, mul_div_mul_left _ _ hc.ne', kappaRel]

/-- Proposition 2.5, second part: the infimum defining `κ_aff` is attained. -/
theorem exists_kappaAff (hV : UniformCurvature V) :
    ∃ P : Mat d, P.PosDef ∧ kappaRel V P = kappaAff V := by
  -- Minimize `k` over the compact set of pairs `(k, G)` with `G ≼ ∇²V ≼ k G`, `k ≤ κ_I`.
  obtain ⟨p, hp, hmin⟩ := (isCompact_feasible hV (kappaRel V 1)).exists_isMinOn
    ⟨_, mem_feasible hV Matrix.PosDef.one le_rfl⟩ continuous_fst.continuousOn
  have hG := (feasible_posDef hV hp).inv
  have : Nonempty {P : Mat d // P.PosDef} := ⟨⟨_, hG⟩⟩
  refine ⟨_, hG, le_antisymm (le_ciInf fun P => (kappaRel_le_of_feasible hV hp).trans ?_)
    (ciInf_le (bddBelow hV) (⟨_, hG⟩ : {P : Mat d // P.PosDef}))⟩
  rcases le_total (kappaRel V P.1) (kappaRel V 1) with h | h
  · exact hmin (mem_feasible hV P.2 h)
  · exact hp.1.2.trans h

theorem kappaAff_le (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) :
    kappaAff V ≤ kappaRel V P :=
  ciInf_le (bddBelow hV) (⟨P, hP⟩ : {P : Mat d // P.PosDef})

theorem one_le_kappaAff (hV : UniformCurvature V) : 1 ≤ kappaAff V :=
  have : Nonempty {P : Mat d // P.PosDef} := ⟨⟨1, Matrix.PosDef.one⟩⟩
  le_ciInf fun P => one_le_kappaRel hV P.2

/-- Proposition 2.5, first part: `κ_aff` is affine invariant. -/
theorem kappaAff_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d) :
    kappaAff (pullV V S b) = kappaAff V := by
  refine Function.Surjective.iInf_congr
    (fun P : {P : Mat d // P.PosDef} => ⟨S * P.1 * Sᵀ, posDef_conj hS P.2⟩) (fun Q => ?_)
    fun P => (kappaRel_pull hV.contDiff hS b P.1).symm
  have hS' : IsUnit S⁻¹.det := Matrix.isUnit_nonsing_inv_det _ hS
  refine ⟨⟨S⁻¹ * Q.1 * S⁻¹ᵀ, posDef_conj hS' Q.2⟩, Subtype.ext ?_⟩
  have h1 := Matrix.mul_nonsing_inv _ hS
  have h1' : S⁻¹ᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  change S * (S⁻¹ * Q.1 * S⁻¹ᵀ) * Sᵀ = Q.1
  rw [show S * (S⁻¹ * Q.1 * S⁻¹ᵀ) * Sᵀ = (S * S⁻¹) * Q.1 * (S⁻¹ᵀ * Sᵀ) by
    simp only [mul_assoc], h1, h1', one_mul, mul_one]

/-- `P`-normalized coordinates `θ = b + P^{1/2} z`. -/
theorem normalized_pull (hV : UniformCurvature V) {P : Mat d} (hP : P.PosDef) (b : Vec d) :
    Normalized (pullV V (CFC.sqrt P) b) (alphaRel V P) (betaRel V P) := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hV hP
  have hS := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef hP).isUnit
  have hT := (posDef_isSymm (sqrt_posDef hP)).eq
  have e : ∀ c : ℝ, (CFC.sqrt P)ᵀ * (c • P⁻¹) * CFC.sqrt P = c • 1 := fun c => by
    have hi : P⁻¹ = (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ := by
      rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hP]
    rw [hT, hi, mul_smul_comm, smul_mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hS, one_mul,
      Matrix.nonsing_inv_mul _ hS]
  refine ⟨hV.contDiff.comp (contDiff_const.add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).contDiff), h2, h3, fun z => ?_⟩
  rw [hess_pullV hV.contDiff, ← e, ← e]
  exact ⟨conj_le _ (h1 _).1, conj_le _ (h1 _).2⟩

end FisherRaoGVI
