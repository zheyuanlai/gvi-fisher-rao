module

public import FisherRaoGVI.LocalSpectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Remark 6.2: comparison with the preconditioned Bures–Wasserstein flow -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- The Bures–Wasserstein field `(g, 2I - H C - C H)` in `C⋆`-normalized coordinates. -/
noncomputable def fieldBW (V : Vec d → ℝ) (ξ : Tan d) : Tan d :=
  Tan.mk (score V ξ.param)
    ((2 : ℝ) • (1 : Mat d) - meanHess V ξ.param * ξ.param.2 - ξ.param.2 * meanHess V ξ.param)

/-- Its linearized generator at the optimizer. -/
noncomputable def LBW (V : Vec d → ℝ) : Tan d →L[ℝ] Tan d := -fderiv ℝ (fieldBW V) 0

namespace BuresWassersteinAux

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- `Tan.vec` as a continuous linear map. -/
noncomputable def vecL (d : ℕ) : Tan d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul }

/-- `Tan.mat` as a continuous linear map. -/
noncomputable def matL (d : ℕ) : Tan d →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap
    { toFun := Tan.mat, map_add' := Tan.mat_add, map_smul' := Tan.mat_smul }

/-- `Tan.mk` as a continuous linear map. -/
noncomputable def mkL (d : ℕ) : Vec d × Mat d →L[ℝ] Tan d :=
  LinearMap.toContinuousLinearMap
    { toFun p := Tan.mk p.1 p.2
      map_add' p q := Tan.ext rfl (by
        change (2⁻¹ : ℝ) • (p.2 + q.2 + (p.2 + q.2)ᵀ) =
          (2⁻¹ : ℝ) • (p.2 + p.2ᵀ) + (2⁻¹ : ℝ) • (q.2 + q.2ᵀ)
        rw [Matrix.transpose_add]; module)
      map_smul' c p := Tan.ext rfl (by
        change (2⁻¹ : ℝ) • (c • p.2 + (c • p.2)ᵀ) = c • (2⁻¹ : ℝ) • (p.2 + p.2ᵀ)
        rw [Matrix.transpose_smul]; module) }

/-- `Matrix.toEuclideanCLM` as a continuous linear map. -/
noncomputable def actL (d : ℕ) : Mat d →L[ℝ] Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap

/-- Near the optimizer, the Bures–Wasserstein field is an algebraic expression in `field`. -/
theorem fieldBW_eq (hV : UniformCurvature V) : ∀ᶠ ξ in 𝓝 (0 : Tan d), fieldBW V ξ =
    mkL d (actL d (Ring.inverse (1 + matL d ξ)) (vecL d (field V ξ)),
      Ring.inverse (1 + matL d ξ) * matL d (field V ξ) +
        matL d (field V ξ) * Ring.inverse (1 + matL d ξ)) := by
  have hc : ContinuousAt (fun ξ : Tan d => (1 + matL d ξ).det) 0 :=
    ((continuous_const.add (matL d).continuous).matrix_det).continuousAt
  have h0 : (1 + matL d 0).det ≠ 0 := by simp
  filter_upwards [hc.eventually_ne h0] with ξ hξ
  have hu : IsUnit (1 + matL d ξ).det := isUnit_iff_ne_zero.2 hξ
  obtain ⟨h1, h2⟩ := field_apply hV ξ
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  set C := 1 + matL d ξ with hC
  have hp : ξ.param.2 = C := rfl
  rw [show vecL d (field V ξ) = _ from h1, show matL d (field V ξ) = _ from h2, fieldBW, hp]
  set H := meanHess V ξ.param
  change _ = Tan.mk _ _
  congr 1
  · change _ = (Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹) ((Matrix.toEuclideanCLM (𝕜 := ℝ) C) _)
    rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]
    rfl
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_assoc C H C, Matrix.nonsing_inv_mul_cancel_left _ _ hu, ← Matrix.mul_assoc C H C,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu, two_smul]
    abel_nf

theorem inverse_differentiableAt :
    DifferentiableAt ℝ (fun ξ : Tan d => Ring.inverse (1 + matL d ξ)) 0 := by
  have h : DifferentiableAt ℝ (Ring.inverse (M₀ := Mat d)) (1 + matL d 0) :=
    differentiableAt_inverse (by simp)
  exact h.comp 0 ((matL d).differentiableAt.const_add 1)

theorem fieldBW_differentiableAt (hV : UniformCurvature V) :
    DifferentiableAt ℝ (fieldBW V) 0 := by
  have hF := (field_hasFDerivAt hV).differentiableAt
  have hv := (vecL d).differentiableAt.comp 0 hF
  have hm := (matL d).differentiableAt.comp 0 hF
  have hi := inverse_differentiableAt (d := d)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (fieldBW_eq hV)
  exact (mkL d).differentiableAt.comp 0
    ((((actL d).differentiableAt.comp 0 hi).clm_apply hv).prodMk ((hi.mul hm).add (hm.mul hi)))

/-- `field` vanishes at the optimizer. -/
theorem field_zero (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) : field V 0 = 0 := by
  obtain ⟨α, β, h1, h2, h3⟩ := hV.bounds
  have hN : Normalized V α β := ⟨hV.contDiff, h1, h2, by simpa [CurvatureBounds] using h3⟩
  obtain ⟨hg, hH⟩ := optimal_stationary hN ho
  have hp : (0 : Tan d).param = (0, 1) := by simp [Tan.param]
  obtain ⟨e1, e2⟩ := field_apply hV 0
  rw [hp] at e1 e2
  refine Tan.ext ?_ ?_
  · rw [e1, hg]; simp [act]
  · rw [e2, ← hH]; simp

/-- At the optimizer `ℒ_BW (u, X)` is `ℒ_⋆ (u, X)` with its covariance part doubled. -/
theorem LBW_apply (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    (LBW V ξ).vec = (Lstar V ξ).vec ∧ (LBW V ξ).mat = (2 : ℝ) • (Lstar V ξ).mat := by
  have hF := field_hasFDerivAt hV
  have hv := (vecL d).hasFDerivAt.comp 0 hF
  have hm := (matL d).hasFDerivAt.comp 0 hF
  have hi := (inverse_differentiableAt (d := d)).hasFDerivAt
  have h := ((mkL d).hasFDerivAt.comp 0
    ((((actL d).hasFDerivAt.comp 0 hi).clm_apply hv).prodMk
      ((hi.mul' hm).add (hm.mul' hi)))).congr_of_eventuallyEq (fieldBW_eq hV)
  have e : LBW V ξ = mkL d ((Lstar V ξ).vec, (2 : ℝ) • (Lstar V ξ).mat) := by
    have h0 := field_zero hV ho
    rw [LBW, h.fderiv]
    simp only [h0, Function.comp_apply, map_zero, add_zero, Ring.inverse_one,
      neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      MulOpposite.op_zero, zero_smul, MulOpposite.op_one, one_smul, zero_add, map_neg]
    rw [← map_neg, two_smul, Prod.neg_mk, neg_neg, neg_add, neg_neg]
    congr 2
    exact congrArg (· (Lstar V ξ).vec) (map_one (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)))
  have ht : ((2 : ℝ) • (Lstar V ξ).mat)ᵀ = (2 : ℝ) • (Lstar V ξ).mat := by
    rw [Matrix.transpose_smul, Tan.mat_transpose]
  rw [e]
  exact ⟨rfl, Tan.mat_mk ht⟩

/-- `Sym(d)` as functions on unordered pairs. -/
def symEquiv (d : ℕ) : SymMat d ≃ₗ[ℝ] (Sym2 (Fin d) → ℝ) where
  toFun X := Sym2.lift ⟨fun i j => X.1 i j, fun i j => (congrFun (congrFun X.2 i) j).symm⟩
  invFun f := ⟨Matrix.of fun i j => f s(i, j), by
    ext i j
    exact congrArg f Sym2.eq_swap⟩
  map_add' X Y := by ext s; induction s with | _ i j; rfl
  map_smul' c X := by ext s; induction s with | _ i j; rfl
  left_inv X := rfl
  right_inv f := by ext s; induction s with | _ i j; rfl

theorem finrank_tan : Module.finrank ℝ (Tan d) = d + d * (d + 1) / 2 := by
  change Module.finrank ℝ (Vec d × SymMat d) = _
  rw [Module.finrank_prod, (symEquiv d).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Finset.card_univ, ← Finset.sym2_univ, Finset.card_sym2, Finset.card_univ,
    finrank_euclideanSpace, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm d]

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {S T : E →ₗ[ℝ] E}

theorem inner_eq_sum (hS : S.IsSymmetric) (hn : Module.finrank ℝ E = n) (x : E) :
    inner ℝ (S x) x = ∑ i, hS.eigenvalues hn i * (hS.eigenvectorBasis hn).repr x i ^ 2 := by
  rw [← (hS.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id]
  ring

omit [FiniteDimensional ℝ E] in
theorem norm_sq_eq_sum (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, b.repr x i ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]

/-- Dimension counting behind the min-max principle: the span of the first `j + 1` eigenvectors
of `S`, pulled back by `K`, meets the span of the last `n - j` eigenvectors of `T`. -/
theorem exists_between (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n)
    (K : E →ₗ[ℝ] E) (j : Fin n) :
    ∃ x ≠ 0, hS.eigenvalues hn j * ‖K x‖ ^ 2 ≤ inner ℝ (S (K x)) (K x) ∧
      inner ℝ (T x) x ≤ hT.eigenvalues hn j * ‖x‖ ^ 2 := by
  set b := hS.eigenvectorBasis hn
  set c := hT.eigenvectorBasis hn
  let φ : E →ₗ[ℝ] ({i // i ≠ j} → ℝ) :=
    { toFun x i := if j < i.1 then b.repr (K x) i.1 else c.repr x i.1
      map_add' x y := by ext i; by_cases h : j < i.1 <;> simp [h]
      map_smul' r x := by ext i; by_cases h : j < i.1 <;> simp [h] }
  have hφ : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [hn, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl]
    have := j.pos
    simp
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hφ
  have hx' : ∀ i (h : i ≠ j), (if j < i then b.repr (K x) i else c.repr x i) = 0 := fun i h =>
    congrFun (LinearMap.mem_ker.1 hx) ⟨i, h⟩
  refine ⟨x, hx0, ?_, ?_⟩
  · rw [inner_eq_sum hS hn, norm_sq_eq_sum b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt i j with h | h
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn h) (sq_nonneg _)
    · have := hx' i h.ne'
      rw [if_pos h] at this
      simp [b, this]
  · rw [inner_eq_sum hT hn, norm_sq_eq_sum c, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge i j with h | h
    · have := hx' i h.ne
      rw [if_neg h.not_gt] at this
      simp [c, this]
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn h) (sq_nonneg _)

end Comparison

/-- The isometry from the Fisher–Rao to the Bures–Wasserstein tangent norm, `(u, X) ↦ (u, √2 X)`. -/
noncomputable def scale (d : ℕ) : Tan d ≃ₗ[ℝ] Tan d where
  toFun ξ := (ξ.1, √2 • ξ.2)
  invFun ξ := (ξ.1, (√2)⁻¹ • ξ.2)
  map_add' ξ η := Prod.ext rfl (smul_add _ ξ.2 η.2)
  map_smul' c ξ := Prod.ext rfl (smul_comm _ c ξ.2)
  left_inv ξ := Prod.ext rfl (inv_smul_smul₀ (by positivity) ξ.2)
  right_inv ξ := Prod.ext rfl (smul_inv_smul₀ (by positivity) ξ.2)

@[simp] theorem scale_vec (ξ : Tan d) : (scale d ξ).vec = ξ.vec := rfl
@[simp] theorem scale_mat (ξ : Tan d) : (scale d ξ).mat = √2 • ξ.mat := rfl

theorem inner_scale (ξ η : Tan d) : inner ℝ (scale d ξ) η = inner ℝ ξ (scale d η) := by
  simp [Tan.inner_def]

theorem scale_norm (ξ : Tan d) : ‖ξ‖ ^ 2 ≤ ‖scale d ξ‖ ^ 2 ∧ ‖scale d ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by
  have h : frobSq (√2 • ξ.mat) = 2 * frobSq ξ.mat := by
    simp [frobSq, mul_pow, Finset.mul_sum]
  have h0 := frobSq_nonneg ξ.mat
  rw [Tan.norm_sq, Tan.norm_sq, scale_vec, scale_mat, h]
  constructor <;> nlinarith [sq_nonneg ‖ξ.vec‖]

/-- The symmetrization `K ℒ_⋆ K` of `ℒ_BW = K² ℒ_⋆`. -/
noncomputable def symBW (V : Vec d → ℝ) : Tan d →ₗ[ℝ] Tan d :=
  (scale d).toLinearMap ∘ₗ (Lstar V : Tan d →ₗ[ℝ] Tan d) ∘ₗ (scale d).toLinearMap

theorem symBW_symmetric (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (symBW V).IsSymmetric := fun ξ η => by
  change inner ℝ (scale d (Lstar V (scale d ξ))) η = inner ℝ ξ (scale d (Lstar V (scale d η)))
  rw [inner_scale, ← inner_scale ξ]
  exact Lstar_symmetric hV ho _ _

theorem LBW_eq_conj (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (LBW V : Tan d →ₗ[ℝ] Tan d) = (scale d).conj (symBW V) := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨h1, h2⟩ := LBW_apply hV ho ξ
  have e : (scale d).conj (symBW V) ξ = scale d (scale d (Lstar V ξ)) := by
    rw [LinearEquiv.conj_apply_apply]
    change scale d (scale d (Lstar V (scale d ((scale d).symm ξ)))) = _
    rw [LinearEquiv.apply_symm_apply]
  rw [e]
  refine Tan.ext h1 (h2.trans ?_)
  rw [scale_mat, scale_mat, smul_smul, Real.mul_self_sqrt zero_le_two]

theorem roots_eq {T : Tan d →ₗ[ℝ] Tan d} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ (Tan d) = n) :
    T.charpoly.roots = Multiset.map (fun j : Fin n => hT.eigenvalues hn j.rev) Finset.univ.val := by
  rw [hT.roots_charpoly_eq_eigenvalues hn]
  have h : (Finset.univ : Finset (Fin n)).val = Multiset.map Fin.rev Finset.univ.val := by
    rw [← Finset.image_val_of_injOn (Fin.rev_injective.injOn),
      Finset.image_univ_of_surjective Fin.rev_surjective]
  conv_lhs => rw [h, Multiset.map_map]
  rfl

theorem eigenvalues_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {n : ℕ}
    (hn : Module.finrank ℝ (Tan d) = n) (j : Fin n) :
    (Lstar_symmetric hV ho).eigenvalues hn j ≤ (symBW_symmetric hV ho).eigenvalues hn j ∧
      (symBW_symmetric hV ho).eigenvalues hn j ≤
        2 * (Lstar_symmetric hV ho).eigenvalues hn j := by
  set hA := Lstar_symmetric hV ho
  set hB := symBW_symmetric hV ho
  have hquad : ∀ ξ, inner ℝ (symBW V ξ) ξ = inner ℝ (Lstar V (scale d ξ)) (scale d ξ) :=
    fun ξ => inner_scale _ _
  have h0 : 0 ≤ hA.eigenvalues hn j := by
    refine eigenvalue_nonneg_of_nonneg (hA.hasEigenvalue_eigenvalues hn j) fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [real_inner_comm]
      exact (Lstar_pos hV ho hx).le
  constructor
  · obtain ⟨x, hx, h1, h2⟩ := exists_between hA hB hn (scale d).toLinearMap j
    have hpos : 0 < ‖x‖ ^ 2 := by positivity
    rw [hquad] at h2
    refine le_of_mul_le_mul_right ?_ hpos
    exact (mul_le_mul_of_nonneg_left (scale_norm x).1 h0).trans (h1.trans h2)
  · obtain ⟨x, hx, h1, h2⟩ := exists_between hB hA hn (scale d).symm.toLinearMap j
    set y := (scale d).symm x
    have hxy : x = scale d y := ((scale d).apply_symm_apply x).symm
    have hy : y ≠ 0 := fun h => hx (by rw [hxy, h, map_zero])
    have hpos : 0 < ‖y‖ ^ 2 := by positivity
    change _ * ‖y‖ ^ 2 ≤ inner ℝ (symBW V y) y at h1
    rw [hquad, ← hxy] at h1
    refine le_of_mul_le_mul_right ?_ hpos
    have h3 := mul_le_mul_of_nonneg_left (scale_norm y).2 h0
    rw [← hxy] at h3
    have h4 := h1.trans (h2.trans h3)
    linarith

end BuresWassersteinAux

theorem fieldBW_hasFDerivAt (hV : UniformCurvature V) : HasFDerivAt (fieldBW V) (-LBW V) 0 := by
  rw [LBW, neg_neg]
  exact (BuresWassersteinAux.fieldBW_differentiableAt hV).hasFDerivAt

/-- Remark 6.2: the ordered eigenvalues, counted with multiplicity, satisfy
`λ_j^FR ≤ λ_j^BW ≤ 2 λ_j^FR`. -/
theorem eigenvalue_comparison (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    ∃ lFR lBW : Fin (d + d * (d + 1) / 2) → ℝ, Monotone lFR ∧ Monotone lBW ∧
      (LinearMap.charpoly (Lstar V : Tan d →ₗ[ℝ] Tan d)).roots =
        Multiset.map lFR Finset.univ.val ∧
      (LinearMap.charpoly (LBW V : Tan d →ₗ[ℝ] Tan d)).roots =
        Multiset.map lBW Finset.univ.val ∧
      ∀ j, lFR j ≤ lBW j ∧ lBW j ≤ 2 * lFR j := by
  have hA := Lstar_symmetric hV ho
  have hB := BuresWassersteinAux.symBW_symmetric hV ho
  have hn := BuresWassersteinAux.finrank_tan (d := d)
  refine ⟨fun j => hA.eigenvalues hn j.rev, fun j => hB.eigenvalues hn j.rev,
    fun i j h => hA.eigenvalues_antitone hn (Fin.rev_le_rev.2 h),
    fun i j h => hB.eigenvalues_antitone hn (Fin.rev_le_rev.2 h),
    BuresWassersteinAux.roots_eq hA hn, ?_,
    fun j => BuresWassersteinAux.eigenvalues_le hV ho hn j.rev⟩
  rw [BuresWassersteinAux.LBW_eq_conj hV ho, LinearEquiv.charpoly_conj]
  exact BuresWassersteinAux.roots_eq hB hn

end FisherRaoGVI
