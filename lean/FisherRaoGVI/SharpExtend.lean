module

public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.Main

/-! # Theorem 6.5: adding independent standard Gaussian coordinates -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

namespace SharpExtendAux
open MeasureTheory ProbabilityTheory

variable {n m : ℕ}

/-- The first `n` coordinates. -/
noncomputable def pr (n m : ℕ) : Vec (n + m) →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => z (Fin.castAdd m i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem pr_apply (z : Vec (n + m)) (i : Fin n) : pr n m z i = z (Fin.castAdd m i) := rfl

/-- `u ↦ u ⊕ 0`. -/
noncomputable def inj (m : ℕ) (u : Vec n) : Vec (n + m) := WithLp.toLp 2 (Fin.append u.ofLp 0)

@[simp] theorem inj_castAdd (u : Vec n) (i : Fin n) : inj m u (Fin.castAdd m i) = u i := by
  simp [inj]

@[simp] theorem inj_natAdd (u : Vec n) (j : Fin m) : inj m u (Fin.natAdd n j) = 0 := by
  simp [inj]

theorem inner_vec {d : ℕ} (x y : Vec d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_inj (z : Vec (n + m)) (t : Vec n) : inner ℝ z (inj m t) = inner ℝ (pr n m z) t := by
  simp [inner_vec, Fin.sum_univ_add]

theorem inner_inj_inj (u v : Vec n) : inner ℝ (inj m u) (inj m v) = inner ℝ u v := by
  simp [inner_vec, Fin.sum_univ_add]

theorem norm_inj (u : Vec n) : ‖inj m u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_inj_inj]

theorem map_pr : (stdG (n + m)).map (pr n m) = stdG n := by
  have : IsProbabilityMeasure ((stdG (n + m)).map (pr n m)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, ← norm_inj (m := m) t, ← charFun_stdGaussian, charFun_apply, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [inner_inj]

/-- Block diagonal matrices. -/
def blk (A : Mat n) (B : Mat m) : Mat (n + m) :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section blk
variable (A A' : Mat n) (B B' : Mat m)

@[simp] theorem blk_cc (i j) : blk A B (Fin.castAdd m i) (Fin.castAdd m j) = A i j := by simp [blk]
@[simp] theorem blk_cn (i j) : blk A B (Fin.castAdd m i) (Fin.natAdd n j) = 0 := by simp [blk]
@[simp] theorem blk_nc (i j) : blk A B (Fin.natAdd n i) (Fin.castAdd m j) = 0 := by simp [blk]
@[simp] theorem blk_nn (i j) : blk A B (Fin.natAdd n i) (Fin.natAdd n j) = B i j := by simp [blk]

theorem ext_blk {M N : Mat (n + m)}
    (h1 : ∀ i j, M (Fin.castAdd m i) (Fin.castAdd m j) = N (Fin.castAdd m i) (Fin.castAdd m j))
    (h2 : ∀ i j, M (Fin.castAdd m i) (Fin.natAdd n j) = N (Fin.castAdd m i) (Fin.natAdd n j))
    (h3 : ∀ i j, M (Fin.natAdd n i) (Fin.castAdd m j) = N (Fin.natAdd n i) (Fin.castAdd m j))
    (h4 : ∀ i j, M (Fin.natAdd n i) (Fin.natAdd n j) = N (Fin.natAdd n i) (Fin.natAdd n j)) :
    M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem blk_one : blk (1 : Mat n) (1 : Mat m) = 1 := by
  simp [blk]

theorem blk_smul (c : ℝ) : c • blk A B = blk (c • A) (c • B) := by
  apply ext_blk <;> simp

theorem blk_sub : blk A B - blk A' B' = blk (A - A') (B - B') := by
  apply ext_blk <;> simp

theorem blk_transpose : (blk A B)ᵀ = blk Aᵀ Bᵀ := by
  apply ext_blk <;> simp

theorem act_apply {d : ℕ} (M : Mat d) (v : Vec d) (i) : act M v i = ∑ j, M i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]

theorem posSemidef_blk {A : Mat n} {B : Mat m} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (blk A B).PosSemidef := by
  refine Matrix.PosSemidef.submatrix ?_ _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.1.eq, hB.1.eq]; simp
  · have h1 := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp [Matrix.fromBlocks_mulVec, dotProduct] at h1 h2 ⊢
    linarith

theorem posDef_blk {A : Mat n} {B : Mat m} (hA : A.PosDef) (hB : B.PosDef) : (blk A B).PosDef := by
  refine (posSemidef_blk hA.posSemidef hB.posSemidef).posDef_iff_isUnit.2 ?_
  rw [Matrix.isUnit_iff_isUnit_det, blk, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁]
  exact (mul_pos hA.det_pos hB.det_pos).ne'.isUnit

theorem blk_mono {A A' : Mat n} {B B' : Mat m} (hA : A ≤ A') (hB : B ≤ B') :
    blk A B ≤ blk A' B' := by
  rw [Matrix.le_iff, blk_sub]
  exact posSemidef_blk (Matrix.le_iff.1 hA) (Matrix.le_iff.1 hB)

end blk

variable {V : Vec n → ℝ}

/-- `W(z) = V(z₁) + ‖z₂‖² / 2`. -/
noncomputable def ext (m : ℕ) (V : Vec n → ℝ) (z : Vec (n + m)) : ℝ :=
  V (pr n m z) + ∑ j : Fin m, z (Fin.natAdd n j) ^ 2 / 2

/-- Coordinate `n + j`. -/
noncomputable abbrev co (n : ℕ) {m : ℕ} (j : Fin m) : Vec (n + m) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.natAdd n j)

theorem cast_ne (i : Fin n) (j : Fin m) : (Fin.castAdd m i = Fin.natAdd n j) = False := by
  simp [Fin.ext_iff]; omega

theorem pr_cast (i : Fin n) :
    pr n m (EuclideanSpace.single (Fin.castAdd m i) 1) = EuclideanSpace.single i 1 := by
  ext k; simp

theorem pr_nat (j : Fin m) : pr n m (EuclideanSpace.single (Fin.natAdd n j) 1) = 0 := by
  ext k; simp [cast_ne]

theorem ext_contDiff {k : WithTop ℕ∞} (hV : ContDiff ℝ k V) : ContDiff ℝ k (ext m V) :=
  (hV.comp (pr n m).contDiff).add
    (ContDiff.sum fun j _ => ((co n j).contDiff.pow 2).div_const 2)

theorem ext_hasFDerivAt (hV : ContDiff ℝ 2 V) (z : Vec (n + m)) :
    HasFDerivAt (ext m V) ((fderiv ℝ V (pr n m z)).comp (pr n m) +
      ∑ j : Fin m, z (Fin.natAdd n j) • co n j) z := by
  refine HasFDerivAt.add ?_ (HasFDerivAt.fun_sum fun j _ => ?_)
  · exact ((hV.differentiable (by norm_num)) _).hasFDerivAt.comp z (pr n m).hasFDerivAt
  · have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (z (Fin.natAdd n j)) (z (Fin.natAdd n j)) :=
      ((hasDerivAt_pow 2 _).div_const 2).congr_deriv (by norm_num)
    exact h.comp_hasFDerivAt z (co n j).hasFDerivAt

theorem ext_hess (hV : ContDiff ℝ 2 V) (z : Vec (n + m)) :
    hess (ext m V) z = blk (hess V (pr n m z)) 1 := by
  have h1 : fderiv ℝ (ext m V) = fun z => (fderiv ℝ V (pr n m z)).comp (pr n m) +
      ∑ j : Fin m, z (Fin.natAdd n j) • co n j := funext fun z => (ext_hasFDerivAt hV z).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ V) (pr n m z) :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
  have h2 : HasFDerivAt (fun z => (fderiv ℝ V (pr n m z)).comp (pr n m) +
      ∑ j : Fin m, z (Fin.natAdd n j) • co n j)
      (((ContinuousLinearMap.compL ℝ (Vec (n + m)) (Vec n) ℝ).flip (pr n m)).comp
        ((fderiv ℝ (fderiv ℝ V) (pr n m z)).comp (pr n m)) +
        ∑ j : Fin m, (co n j).smulRight (co n j)) z := by
    refine HasFDerivAt.add ?_ (HasFDerivAt.fun_sum fun j _ => ?_)
    · exact ((ContinuousLinearMap.compL ℝ (Vec (n + m)) (Vec n) ℝ).flip (pr n m)).hasFDerivAt.comp z
        (hd.hasFDerivAt.comp z (pr n m).hasFDerivAt)
    · exact ((co n j).hasFDerivAt (x := z)).smul_const _
  have key (u v : Vec (n + m)) : fderiv ℝ (fderiv ℝ (ext m V)) z u v =
      fderiv ℝ (fderiv ℝ V) (pr n m z) (pr n m u) (pr n m v) +
        ∑ j : Fin m, u (Fin.natAdd n j) * v (Fin.natAdd n j) := by
    rw [h1, h2.fderiv]; simp
  apply ext_blk <;> intro i j <;>
    simp [hess, key, pr_cast, pr_nat, cast_ne, Matrix.one_apply, eq_comm]

theorem gradient_apply {d : ℕ} (U : Vec d → ℝ) (θ : Vec d) (i : Fin d) :
    gradient U θ i = fderiv ℝ U θ (EuclideanSpace.single i 1) := by
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), EuclideanSpace.inner_single_right]
  simp [gradient]

theorem ext_gradient (hV : ContDiff ℝ 2 V) (z : Vec (n + m)) :
    gradient (ext m V) z = inj m (gradient V (pr n m z)) + (z - inj m (pr n m z)) := by
  ext i
  rw [gradient_apply, (ext_hasFDerivAt hV z).fderiv]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [pr_cast, pr_nat, gradient_apply, eq_comm (b := Fin.castAdd m _), cast_ne]

theorem law_zero_one {d : ℕ} : law ((0, 1) : Param d) = stdG d := multivariateGaussian_zero_one

/-- Vanishing score and unit mean Hessian identify `(0, I)` as the minimizer. -/
theorem isOptimal_zero_one {d : ℕ} {V : Vec d → ℝ} {α β : ℝ} (h : Normalized V α β) (hα : α ≤ 1)
    (hs : score V (0, 1) = 0) (hH : meanHess V (0, 1) = 1) : IsOptimal V (0, 1) := by
  obtain ⟨opt, ho⟩ := exists_optimal h
  have hα' : 1 ≤ α⁻¹ := (one_le_inv₀ h.pos).2 hα
  have hg : gradNormSq V (0, 1) = 0 := by
    simp [gradNormSq, hs, hH, CFC.sqrt_one, frobSq]
  have := gradient_domination h ho (a := (0, 1)) one_pos le_rfl (one_smul ℝ _).le (by
    have := Matrix.PosSemidef.one (n := Fin d) (R := ℝ) |>.smul (sub_nonneg.2 hα')
    rwa [sub_smul, one_smul] at this)
  rw [hg, one_mul, inv_inv] at this
  have hgap : gap V opt (0, 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right this (by linarith [h.pos])
  refine ⟨Matrix.PosDef.one, fun b hb => le_trans ?_ (ho.le b hb)⟩
  simpa [gap] using hgap

theorem le_of_smul {d : ℕ} [NeZero d] {Q : Mat d} (hQ : Q.PosDef) {a b : ℝ} (h : a • Q ≤ b • Q) :
    a ≤ b := by
  have h1 := (Matrix.le_iff.1 h).trace_nonneg
  rw [← sub_smul, Matrix.trace_smul, smul_eq_mul] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hQ.trace_pos)

/-- Any admissible pair of constants bounds the condition number. -/
theorem kappaRel_le {d : ℕ} [NeZero d] {U : Vec d → ℝ} (hU : UniformCurvature U) {P : Mat d}
    (hP : P.PosDef) {a b : ℝ} (ha : 0 < a) (h : CurvatureBounds U P a b) :
    kappaRel U P ≤ b / a := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hU hP
  have ha' : a ≤ alphaRel U P := le_csSup
    ⟨_, fun c hc => le_of_smul hP.inv ((hc 0).trans (h1 0).2)⟩ fun θ => (h θ).1
  have hb' : betaRel U P ≤ b := csInf_le
    ⟨_, fun c hc => le_of_smul hP.inv ((h1 0).1.trans (hc 0))⟩ fun θ => (h θ).2
  exact div_le_div₀ (h2.le.trans (h3.trans hb')) hb' ha ha'

theorem smul_mono_left {A : Mat m} (hA : 0 ≤ A) {x y : ℝ} (h : x ≤ y) : x • A ≤ y • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.1 hA).smul (sub_nonneg.2 h)

/-- Curvature bounds survive the extension when the constants straddle one. -/
theorem ext_bounds (hV : ContDiff ℝ 2 V) {G : Mat n} {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (h : ∀ θ, a • G ≤ hess V θ ∧ hess V θ ≤ b • G) (z : Vec (n + m)) :
    a • blk G 1 ≤ hess (ext m V) z ∧ hess (ext m V) z ≤ b • blk G 1 := by
  have h0 : (0 : Mat m) ≤ 1 := Matrix.PosSemidef.one.nonneg
  rw [ext_hess hV, blk_smul, blk_smul]
  exact ⟨blk_mono (h _).1 (by simpa using smul_mono_left h0 ha),
    blk_mono (h _).2 (by simpa using smul_mono_left h0 hb)⟩

theorem ext_normalized (hV : UniformCurvature V) : ∃ a b, a ≤ 1 ∧ Normalized (ext m V) a b := by
  obtain ⟨a, b, h0, h1, h2⟩ := hV.bounds
  have hI : (0 : Mat n) ≤ 1 := Matrix.PosSemidef.one.nonneg
  refine ⟨min a 1, max b 1, min_le_right _ _, ext_contDiff hV.contDiff, lt_min h0 one_pos,
    (min_le_right _ _).trans (le_max_right _ _), fun z => ?_⟩
  have := ext_bounds (m := m) hV.contDiff (G := 1) (min_le_right a 1) (le_max_right b 1)
    (fun θ => by
      have := h2 θ
      rw [inv_one] at this
      exact ⟨(smul_mono_left hI (min_le_left _ _)).trans this.1,
        this.2.trans (smul_mono_left hI (le_max_left _ _))⟩) z
  rwa [blk_one] at this

theorem uniform {d : ℕ} {U : Vec d → ℝ} {a b : ℝ} (h : Normalized U a b) : UniformCurvature U :=
  ⟨h.contDiff, a, b, h.pos, h.le, fun θ => by simpa using h.bounds θ⟩

theorem normalized {d : ℕ} {U : Vec d → ℝ} (hU : UniformCurvature U) : ∃ a b, Normalized U a b := by
  obtain ⟨a, b, h0, h1, h2⟩ := hU.bounds
  exact ⟨a, b, hU.contDiff, h0, h1, fun θ => by simpa only [inv_one] using h2 θ⟩

theorem integral_pr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec n → E}
    (hf : Continuous f) : ∫ z, f (pr n m z) ∂stdG (n + m) = ∫ z, f z ∂stdG n := by
  rw [← map_pr (n := n) (m := m), integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem ext_isOptimal (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    IsOptimal (ext m V) (0, 1) := by
  obtain ⟨_, _, hN⟩ := normalized hV
  obtain ⟨a, b, ha, hW⟩ := ext_normalized (m := m) hV
  obtain ⟨h1, h2⟩ := optimal_stationary hN ho
  refine isOptimal_zero_one hW ha ?_ ?_
  · rw [score, law_zero_one, neg_eq_zero]
    by_cases h : Integrable (gradient (ext m V)) (stdG (n + m))
    swap
    · exact integral_undef h
    ext i
    refine ((EuclideanSpace.proj i : Vec (n + m) →L[ℝ] ℝ).integral_comp_comm h).symm.trans ?_
    simp only [PiLp.proj_apply, ext_gradient hV.contDiff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have h3 := integral_gradient_pairing hN 0 (EuclideanSpace.single i 1) 1 0
      rw [Matrix.transpose_one, mul_one, h1] at h3
      simp only [act, map_one, map_zero, one_apply_eq_self, zero_add, zero_apply,
        add_zero, inner_zero_left, neg_zero, Matrix.transpose_zero, Matrix.zero_mul,
        Matrix.trace_zero, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h3
      simpa [integral_pr (hN.gradient_entry_contDiff i).continuous] using h3
    · simpa using integral_entry (d := n + m) (Fin.natAdd n i)
  · have h2' : meanHess V (0, 1) = 1 := by rw [← h2, inv_one]
    simp only [meanHess, law_zero_one, ext_hess hV.contDiff] at h2' ⊢
    rw [← blk_one, ← h2']
    apply ext_blk <;> intro i j <;> simp [integral_pr (hN.hess_entry_continuous _ _)]

/-- A tangent vector of `V`, extended by zero. -/
noncomputable def tan (m : ℕ) (ξ : Tan n) : Tan (n + m) := Tan.mk (inj m ξ.vec) (blk ξ.mat 0)

theorem tan_mat (ξ : Tan n) : (tan m ξ).mat = blk ξ.mat 0 :=
  Tan.mat_mk (by rw [blk_transpose, ξ.mat_transpose, Matrix.transpose_zero])

theorem inj_add (u v : Vec n) : inj m (u + v) = inj m u + inj m v := by
  ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem inj_smul (c : ℝ) (u : Vec n) : inj m (c • u) = c • inj m u := by
  ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end SharpExtendAux

end FisherRaoGVI
