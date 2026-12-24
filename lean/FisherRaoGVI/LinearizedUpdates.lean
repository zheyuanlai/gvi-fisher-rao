module

public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.Stochastic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Tactic

/-! # Proposition D.2: linearization of the two updates -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {τ : ℝ}

/-- The updates (2.9) and (2.11) with exact Gaussian expectations. -/
def exactUpdate (u : Update) (V : Vec d → ℝ) (τ : ℝ) (a : Param d) : Param d :=
  match u with
  | .riemannian => riemUpdate V τ a
  | .bregman => bregUpdate V τ a

/-- The update map `Φ` in displacement coordinates `a = a⋆ + ξ`. -/
def updateMap (u : Update) (V : Vec d → ℝ) (τ : ℝ) (ξ : Tan d) : Tan d :=
  Tan.ofParam (exactUpdate u V τ ξ.param)

/-- The weighted inner product (6.7). -/
def innerW (τ : ℝ) (ξ η : Tan d) : ℝ :=
  inner ℝ ξ.vec η.vec + (1 + τ) / 2 * (ξ.mat * η.mat).trace

/-- The norm of (6.7). -/
def normW (τ : ℝ) (ξ : Tan d) : ℝ := √(innerW τ ξ ξ)

/-- The Bregman generator: `ℒ_⋆ ξ = (v, Y)` is sent to `(v, Y / (1 + τ))`. -/
def LKL (V : Vec d → ℝ) (τ : ℝ) : Tan d →ₗ[ℝ] Tan d :=
  (LinearMap.prodMap (LinearMap.id : Vec d →ₗ[ℝ] Vec d)
    ((1 + τ)⁻¹ • (LinearMap.id : SymMat d →ₗ[ℝ] SymMat d)) : Tan d →ₗ[ℝ] Tan d) ∘ₗ
    (Lstar V : Tan d →ₗ[ℝ] Tan d)

/-- The generator of the linearized update. -/
def updateGen (u : Update) (V : Vec d → ℝ) (τ : ℝ) : Tan d →ₗ[ℝ] Tan d :=
  match u with
  | .riemannian => (Lstar V : Tan d →ₗ[ℝ] Tan d)
  | .bregman => LKL V τ

namespace LinearizedUpdatesAux

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A linear map that is self-adjoint for `⟪S ·, S ·⟫` is conjugate to a symmetric one. -/
theorem conj_symm (S : E ≃ₗ[ℝ] E) {G : E →ₗ[ℝ] E}
    (hG : ∀ x y, inner ℝ (S (G x)) (S y) = inner ℝ (S x) (S (G y))) :
    ∃ T : E →ₗ[ℝ] E, T.IsSymmetric ∧ (∀ x, S (G x) = T (S x)) ∧
      ∀ c, Module.End.HasEigenvalue T c → Module.End.HasEigenvalue G c := by
  refine ⟨S.toLinearMap ∘ₗ G ∘ₗ S.symm.toLinearMap, fun x y => ?_, fun x => by simp, fun c hc => ?_⟩
  · simpa using hG (S.symm x) (S.symm y)
  · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := S.symm v)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, by simpa using hv.2⟩
    have := hv.apply_eq_smul
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [← map_smul, ← this, LinearEquiv.symm_apply_apply]

theorem norm_le_of_eigenvalues (S : E ≃ₗ[ℝ] E) {G : E →ₗ[ℝ] E}
    (hG : ∀ x y, inner ℝ (S (G x)) (S y) = inner ℝ (S x) (S (G y))) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ c, Module.End.HasEigenvalue G c → |c| ≤ r) (x : E) : ‖S (G x)‖ ≤ r * ‖S x‖ := by
  obtain ⟨T, hT, h1, h2⟩ := conj_symm S hG
  rw [h1]
  generalize S x = y
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← (hT.eigenvectorBasis rfl).sum_sq_inner_right, ← (hT.eigenvectorBasis rfl).sum_sq_inner_right,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq' (abs_le.1 (h _ (h2 _ (hT.hasEigenvalue_eigenvalues rfl i)))).1
    (abs_le.1 (h _ (h2 _ (hT.hasEigenvalue_eigenvalues rfl i)))).2

theorem exists_eigenvalues (S : E ≃ₗ[ℝ] E) {G : E →ₗ[ℝ] E}
    (hG : ∀ x y, inner ℝ (S (G x)) (S y) = inner ℝ (S x) (S (G y))) {x : E} (hx : x ≠ 0) :
    ∃ c₁ c₂, Module.End.HasEigenvalue G c₁ ∧ Module.End.HasEigenvalue G c₂ ∧
      c₁ * ‖S x‖ ^ 2 ≤ inner ℝ (S (G x)) (S x) ∧ inner ℝ (S (G x)) (S x) ≤ c₂ * ‖S x‖ ^ 2 := by
  obtain ⟨T, hT, h1, h2⟩ := conj_symm S hG
  have hy : S x ≠ 0 := by simpa using hx
  rw [h1]
  generalize S x = y at hy
  set b := hT.eigenvectorBasis rfl
  have e : inner ℝ (T y) y = ∑ i, hT.eigenvalues rfl i * inner ℝ (b i) y ^ 2 := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT, hT.apply_eigenvectorBasis, inner_smul_right, real_inner_comm, sq, mul_assoc]; rfl
  have ne : Nonempty (Fin (Module.finrank ℝ E)) := by
    have : Nontrivial E := ⟨y, 0, hy⟩
    exact ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (hT.eigenvalues rfl)
  obtain ⟨j, hj⟩ := Finite.exists_max (hT.eigenvalues rfl)
  refine ⟨_, _, h2 _ (hT.hasEigenvalue_eigenvalues rfl i), h2 _ (hT.hasEigenvalue_eigenvalues rfl j), ?_, ?_⟩
  · rw [e, ← b.sum_sq_inner_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi k) (sq_nonneg _)
  · rw [e, ← b.sum_sq_inner_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj k) (sq_nonneg _)

end Spectral

/-- The isometry from `innerW τ` to the inner product of `Tan d`. -/
def scale (hτ : 0 < τ) : Tan d ≃ₗ[ℝ] Tan d :=
  (LinearEquiv.prodCongr (LinearEquiv.refl ℝ (Vec d))
    (LinearEquiv.smulOfNeZero ℝ (SymMat d) √(1 + τ) (by positivity)) :
      (Vec d × SymMat d) ≃ₗ[ℝ] (Vec d × SymMat d))

theorem scale_vec (hτ : 0 < τ) (ξ : Tan d) : (scale hτ ξ).vec = ξ.vec := rfl
theorem scale_mat (hτ : 0 < τ) (ξ : Tan d) : (scale hτ ξ).mat = √(1 + τ) • ξ.mat := rfl

theorem scale_inner (hτ : 0 < τ) (ξ η : Tan d) :
    inner ℝ (scale hτ ξ) (scale hτ η) = innerW τ ξ η := by
  have : √(1 + τ) * √(1 + τ) = 1 + τ := Real.mul_self_sqrt (by positivity)
  rw [Tan.inner_def, innerW, scale_vec, scale_vec, scale_mat, scale_mat, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, this, Matrix.trace_smul, smul_eq_mul]; ring

theorem scale_norm (hτ : 0 < τ) (ξ : Tan d) : ‖scale hτ ξ‖ = normW τ ξ := by
  rw [normW, ← scale_inner hτ, norm_eq_sqrt_real_inner]

theorem LKL_vec (ξ : Tan d) : (LKL V τ ξ).vec = (Lstar V ξ).vec := rfl
theorem LKL_mat (ξ : Tan d) : (LKL V τ ξ).mat = (1 + τ)⁻¹ • (Lstar V ξ).mat := rfl

theorem frobSq_nonneg (M : Mat d) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem innerW_self (ξ : Tan d) : innerW τ ξ ξ = ‖ξ.vec‖ ^ 2 + (1 + τ) / 2 * frobSq ξ.mat := by
  rw [innerW, Tan.trace_mul_self, real_inner_self_eq_norm_sq]

theorem innerW_bounds (hτ : 0 < τ) (ξ : Tan d) :
    ‖ξ‖ ^ 2 ≤ innerW τ ξ ξ ∧ innerW τ ξ ξ ≤ (1 + τ) * ‖ξ‖ ^ 2 := by
  rw [innerW_self, Tan.norm_sq]
  constructor <;> nlinarith [mul_nonneg hτ.le (frobSq_nonneg ξ.mat), mul_nonneg hτ.le (sq_nonneg ‖ξ.vec‖)]

theorem innerW_comm (ξ η : Tan d) : innerW τ ξ η = innerW τ η ξ := by
  rw [innerW, innerW, real_inner_comm, Matrix.trace_mul_comm]

section Derivative

theorem sqrt_exp_sqrt {C H : Mat d} (hC : C.PosDef) (τ : ℝ) :
    CFC.sqrt C * NormedSpace.exp (τ • (1 - CFC.sqrt C * H * CFC.sqrt C)) * CFC.sqrt C =
      NormedSpace.exp (τ • (1 - C * H)) * C := by
  have hu : IsUnit (CFC.sqrt C) := (sqrt_posDef hC).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hRR := sqrt_mul_sqrt hC
  generalize CFC.sqrt C = R at *
  subst hRR
  have : R * (τ • (1 - R * H * R)) * R⁻¹ = τ • (1 - R * R * H) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, Matrix.mul_nonsing_inv _ hd,
      show R * (R * H * R) * R⁻¹ = R * R * H * (R * R⁻¹) by simp only [mul_assoc],
      Matrix.mul_nonsing_inv _ hd, mul_one]
  rw [← this, Matrix.exp_conj _ _ hu, mul_assoc (R * _), ← mul_assoc (R⁻¹),
    Matrix.nonsing_inv_mul _ hd, one_mul]

/-- The Riemannian covariance step in terms of the flow field `F = C - C H C`. -/
theorem riem_cov {C H : Mat d} (hC : C.PosDef) (τ : ℝ) :
    CFC.sqrt C * NormedSpace.exp (τ • (1 - CFC.sqrt C * H * CFC.sqrt C)) * CFC.sqrt C =
      NormedSpace.exp (τ • ((C - C * H * C) * C⁻¹)) * C := by
  rw [sqrt_exp_sqrt hC, sub_mul, mul_assoc (C * H),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit), mul_one]

/-- The Bregman covariance step in terms of the flow field `F = C - C H C`. -/
theorem breg_cov {C H : Mat d} (hC : C.PosDef) (hτ : 0 < τ) :
    (1 + τ) • (C⁻¹ + τ • H)⁻¹ = C * (C - (τ / (1 + τ)) • (C - C * H * C))⁻¹ * C := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit
  have h1 : (1 + τ) ≠ 0 := by positivity
  have h2 : C⁻¹ + τ • H = C⁻¹ * ((1 + τ) • (C - (τ / (1 + τ)) • (C - C * H * C))) * C⁻¹ := by
    have e : (1 + τ) • (C - (τ / (1 + τ)) • (C - C * H * C)) = C + τ • (C * H * C) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ h1]; module
    rw [e, mul_add, add_mul, Matrix.nonsing_inv_mul _ hd, one_mul, mul_smul_comm, smul_mul_assoc,
      show C⁻¹ * (C * H * C) * C⁻¹ = (C⁻¹ * C) * H * (C * C⁻¹) by simp only [mul_assoc],
      Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd, one_mul, mul_one]
  have h3 (M : Mat d) : ((1 + τ) • M)⁻¹ = (1 + τ)⁻¹ • M⁻¹ := by
    by_cases hM : IsUnit M.det
    · exact Matrix.inv_smul' M (Units.mk0 _ h1) hM
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, smul_zero, Matrix.nonsing_inv_apply_not_isUnit]
      rw [Matrix.det_smul]
      simpa [h1] using hM
  rw [h2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hd, h3,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ h1, one_smul, ← mul_assoc]

theorem normalized (h : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := h.bounds
  exact ⟨α, β, h.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩

theorem field_zero (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) : field V 0 = 0 := by
  obtain ⟨α, β, h⟩ := normalized hV
  obtain ⟨h1, h2⟩ := optimal_stationary h ho
  have e : (0 : Tan d).param = (0, 1) := by simp [Tan.param]
  obtain ⟨h3, h4⟩ := field_apply hV 0
  rw [e] at h3 h4
  refine Tan.ext ?_ ?_
  · rw [h3, h1]; simp [act]
  · rw [h4, ← h2]; simp

open scoped Matrix.Norms.L2Operator

def vecL : Tan d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap ⟨⟨Tan.vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def matL : Tan d →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap ⟨⟨Tan.mat, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def mkL : (Vec d × Mat d) →L[ℝ] Tan d :=
  LinearMap.toContinuousLinearMap ⟨⟨fun p => Tan.mk p.1 p.2, fun p q => Tan.ext rfl <| by
    change (2⁻¹ : ℝ) • (p.2 + q.2 + (p.2 + q.2)ᵀ) = (2⁻¹ : ℝ) • (p.2 + p.2ᵀ) + (2⁻¹ : ℝ) • (q.2 + q.2ᵀ)
    rw [Matrix.transpose_add]; module⟩, fun c p => Tan.ext rfl <| by
    change (2⁻¹ : ℝ) • (c • p.2 + (c • p.2)ᵀ) = c • (2⁻¹ : ℝ) • (p.2 + p.2ᵀ)
    rw [Matrix.transpose_smul]; module⟩

theorem vecL_apply (ξ : Tan d) : vecL ξ = ξ.vec := rfl
theorem matL_apply (ξ : Tan d) : matL ξ = ξ.mat := rfl
theorem mkL_apply (p : Vec d × Mat d) : mkL p = Tan.mk p.1 p.2 := rfl

theorem mk_self (ξ : Tan d) : Tan.mk ξ.vec ξ.mat = ξ :=
  Tan.ext rfl (Tan.mat_mk ξ.mat_transpose)

theorem isHermitian_iff {A : Mat d} : A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem posSemidef_iff_inner {M : Mat d} (h : Mᵀ = M) :
    M.PosSemidef ↔ ∀ v : Vec d, 0 ≤ inner ℝ v (act M v) := by
  simp only [act, Matrix.inner_toEuclideanCLM]
  refine ⟨fun hM v => by simpa using hM.dotProduct_mulVec_nonneg v.ofLp, fun hM => ?_⟩
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff.2 h) fun x => ?_
  simpa using hM (WithLp.toLp 2 x)

theorem inner_act_sub_smul (M : Mat d) (c : ℝ) (v : Vec d) :
    inner ℝ v (act (M - c • 1) v) = inner ℝ v (act M v) - c * ‖v‖ ^ 2 := by
  simp [act, inner_sub_right, inner_smul_right]

theorem posDef_near : ∀ᶠ ξ : Tan d in nhds 0, ξ.param.2.PosDef := by
  have h : ∀ᶠ ξ : Tan d in nhds 0, ‖matL ξ‖ < 1 := by
    refine (matL.continuous.norm.tendsto 0).eventually_lt_const ?_
    simp
  filter_upwards [h] with ξ hξ
  rw [matL_apply] at hξ
  have hs : (1 + ξ.mat - (1 - ‖ξ.mat‖) • (1 : Mat d)).PosSemidef := by
    rw [posSemidef_iff_inner (by simp [ξ.mat_transpose])]
    intro v
    rw [inner_act_sub_smul]
    have h1 : inner ℝ v (act (1 + ξ.mat) v) = ‖v‖ ^ 2 + inner ℝ v (act ξ.mat v) := by
      simp [act, inner_add_right]
    have h2 : ‖act ξ.mat v‖ ≤ ‖ξ.mat‖ * ‖v‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ξ.mat).le_opNorm v
    have h3 := (abs_le.1 (abs_real_inner_le_norm v (act ξ.mat v))).1
    nlinarith [norm_nonneg v]
  have h1 : ((1 - ‖ξ.mat‖) • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul (by linarith)
  simpa [Tan.param] using h1.add_posSemidef hs

theorem exp_deriv {f : Tan d → Mat d} {f' : Tan d →L[ℝ] Mat d} (h : HasFDerivAt f f' 0)
    (h0 : f 0 = 0) : HasFDerivAt (fun ξ => NormedSpace.exp (f ξ)) f' 0 := by
  have h1 : HasFDerivAt NormedSpace.exp (1 : Mat d →L[ℝ] Mat d) (f 0) := by
    rw [h0]; exact hasFDerivAt_exp_zero
  exact h1.comp 0 h

theorem inv_deriv {f : Tan d → Mat d} {f' : Tan d →L[ℝ] Mat d} (h : HasFDerivAt f f' 0)
    (h0 : f 0 = 1) : HasFDerivAt (fun ξ => (f ξ)⁻¹) (-f') 0 := by
  have h1 : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ (Mat d) 1 1) (f 0) := by
    rw [h0]; simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Mat d)ˣ)
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  refine (h1.comp 0 h).congr_fderiv ?_
  ext1 ξ; simp

theorem param_deriv : HasFDerivAt (fun ξ : Tan d => ξ.param.2) (matL : Tan d →L[ℝ] Mat d) 0 :=
  (matL.hasFDerivAt).const_add 1

theorem param_zero : (0 : Tan d).param.2 = 1 := by simp [Tan.param]

theorem cov_deriv (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ) (u : Update) :
    HasFDerivAt (fun ξ => (exactUpdate u V τ ξ.param).2)
      (matL ∘L LinearMap.toContinuousLinearMap (LinearMap.id - τ • updateGen u V τ)) 0 := by
  have hF : HasFDerivAt (fun ξ => (field V ξ).mat) (-(matL ∘L Lstar V)) 0 := by
    refine ((matL.hasFDerivAt).comp 0 (field_hasFDerivAt hV)).congr_fderiv ?_
    ext1 ξ; simp
  have hF0 : (field V 0).mat = 0 := by rw [field_zero hV ho]; rfl
  cases u
  · have e : (fun ξ : Tan d => (exactUpdate .riemannian V τ ξ.param).2) =ᶠ[nhds 0] fun ξ =>
        NormedSpace.exp (τ • ((field V ξ).mat * (ξ.param.2)⁻¹)) * ξ.param.2 := by
      filter_upwards [posDef_near] with ξ hξ
      rw [(field_apply hV ξ).2]
      exact riem_cov hξ τ
    refine HasFDerivAt.congr_of_eventuallyEq ?_ e
    have h1 := ((hF.mul' (inv_deriv param_deriv param_zero)).const_smul τ)
    have h2 := (exp_deriv h1 (by simp [hF0])).mul' param_deriv
    refine h2.congr_fderiv ?_
    ext1 ξ
    simp [hF0, param_zero, updateGen, matL_apply, sub_eq_add_neg]
  · have e : (fun ξ : Tan d => (exactUpdate .bregman V τ ξ.param).2) =ᶠ[nhds 0] fun ξ =>
        ξ.param.2 * (ξ.param.2 - (τ / (1 + τ)) • (field V ξ).mat)⁻¹ * ξ.param.2 := by
      filter_upwards [posDef_near] with ξ hξ
      rw [(field_apply hV ξ).2]
      exact breg_cov hξ hτ
    refine HasFDerivAt.congr_of_eventuallyEq ?_ e
    have h1 := inv_deriv (param_deriv.sub (hF.const_smul (τ / (1 + τ)))) (by simp [hF0, param_zero])
    have h2 := (param_deriv.mul' h1).mul' param_deriv
    refine h2.congr_fderiv ?_
    ext1 ξ
    simp [hF0, param_zero, updateGen, matL_apply, LKL_mat, smul_smul, div_eq_mul_inv, sub_eq_add_neg]

theorem updateMap_zero (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (u : Update) : updateMap u V τ 0 = 0 := by
  have hF := field_zero hV ho
  have hC : ((0 : Tan d).param.2).PosDef := by rw [param_zero]; exact Matrix.PosDef.one
  have h1 : act (0 : Tan d).param.2 (score V (0 : Tan d).param) = 0 := by
    rw [← (field_apply hV 0).1, hF]; rfl
  have h2 := (field_apply hV 0).2
  rw [hF, Tan.mat_zero] at h2
  have h3 : (exactUpdate u V τ (0 : Tan d).param).2 = 1 := by
    cases u
    · exact (riem_cov hC τ).trans (by rw [← h2]; simp [param_zero])
    · exact (breg_cov hC hτ).trans (by rw [← h2]; simp [param_zero])
  have h4 : (exactUpdate u V τ (0 : Tan d).param).1 = 0 := by
    cases u
    · change (0 : Vec d) + τ • _ = 0; rw [h1]; simp
    · change (0 : Vec d) + τ • _ = 0; rw [h1]; simp
  rw [updateMap, Tan.ofParam, h3, h4, sub_self]
  exact mk_self 0

theorem updateMap_deriv (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (u : Update) : HasFDerivAt (updateMap u V τ)
        (LinearMap.toContinuousLinearMap (LinearMap.id - τ • updateGen u V τ)) 0 := by
  have hm : HasFDerivAt (fun ξ => (exactUpdate u V τ ξ.param).1)
      (vecL ∘L LinearMap.toContinuousLinearMap (LinearMap.id - τ • updateGen u V τ)) 0 := by
    have e : (fun ξ : Tan d => (exactUpdate u V τ ξ.param).1) =
        fun ξ => vecL ξ + τ • vecL (field V ξ) := by
      ext1 ξ
      rw [vecL_apply (field V ξ), (field_apply hV ξ).1]
      cases u <;> rfl
    rw [e]
    refine ((vecL.hasFDerivAt).add
      (((vecL.hasFDerivAt).comp 0 (field_hasFDerivAt hV)).const_smul τ)).congr_fderiv ?_
    ext1 ξ
    cases u <;> simp [updateGen, vecL_apply, LKL_vec, sub_eq_add_neg]
  have h := (mkL (d := d)).hasFDerivAt.comp 0 (hm.prodMk ((cov_deriv hV ho hτ u).sub_const 1))
  refine h.congr_fderiv ?_
  ext1 ξ
  exact mk_self _

end Derivative

end LinearizedUpdatesAux

open LinearizedUpdatesAux

/-- The defining identity of the Bregman generator, (D.4). -/
theorem LKL_inner (hτ : 0 < τ) (ξ η : Tan d) :
    innerW τ (LKL V τ ξ) η = inner ℝ (Lstar V ξ) η := by
  have : (1 + τ) ≠ 0 := by positivity
  rw [innerW, LKL_vec, LKL_mat, Tan.inner_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  field_simp

/-- Proposition D.2: `DΦ_{R,Δt}(a⋆) = I - Δt ℒ_⋆` and `DΦ_{KL,Δt}(a⋆) = I - Δt ℒ^{KL}_{⋆,Δt}`. -/
theorem updateMap_hasFDerivAt (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (u : Update) :
    updateMap u V τ 0 = 0 ∧
      HasFDerivAt (updateMap u V τ)
        (LinearMap.toContinuousLinearMap (LinearMap.id - τ • updateGen u V τ)) 0 :=
  ⟨updateMap_zero hV ho hτ u, updateMap_deriv hV ho hτ u⟩

theorem LKL_symmetric (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (ξ η : Tan d) : innerW τ (LKL V τ ξ) η = innerW τ ξ (LKL V τ η) := by
  rw [LKL_inner hτ, innerW_comm, LKL_inner hτ, real_inner_comm ξ]
  exact Lstar_symmetric hV ho ξ η

variable [NeZero d]

/-- `γ_{KL,Δt}`, the smallest eigenvalue of the Bregman generator. -/
def gammaKL (V : Vec d → ℝ) (τ : ℝ) : ℝ := sInf {c | Module.End.HasEigenvalue (LKL V τ) c}

namespace LinearizedUpdatesAux

instance : Nontrivial (Tan d) :=
  inferInstanceAs (Nontrivial (Vec d × SymMat d))

omit [NeZero d] in
theorem scale_symm (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (ξ η : Tan d) : inner ℝ (scale hτ (LKL V τ ξ)) (scale hτ η) =
      inner ℝ (scale hτ ξ) (scale hτ (LKL V τ η)) := by
  rw [scale_inner, scale_inner, LKL_symmetric hV ho hτ]

/-- Eigenvalues of `I - τ G`. -/
theorem eigen_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {G : E →ₗ[ℝ] E} (hτ : τ ≠ 0) {c : ℝ}
    (hc : Module.End.HasEigenvalue (LinearMap.id - τ • G) c) :
    Module.End.HasEigenvalue G ((1 - c) / τ) := by
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hv.2⟩
  have h : v - τ • G v = c • v := hv.apply_eq_smul
  rw [div_eq_inv_mul, mul_smul, sub_smul, one_smul, ← h, sub_sub_cancel, inv_smul_smul₀ hτ]

theorem contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : E ≃ₗ[ℝ] E) {G : E →ₗ[ℝ] E}
    (hG : ∀ x y, inner ℝ (S (G x)) (S y) = inner ℝ (S x) (S (G y))) (hτ : 0 < τ) {g l : ℝ}
    (hl : 0 < l) (hτ' : τ ≤ l⁻¹) (hgl : g ≤ l)
    (h : ∀ c, Module.End.HasEigenvalue G c → g ≤ c ∧ c ≤ l) (x : E) :
    ‖S (x - τ • G x)‖ ≤ (1 - τ * g) * ‖S x‖ := by
  have h1 : τ * l ≤ 1 := by rwa [← le_div_iff₀ hl, one_div]
  refine norm_le_of_eigenvalues S (G := LinearMap.id - τ • G) (fun x y => ?_) ?_ (fun c hc => ?_) x
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hG, conj_trivial]
  · nlinarith
  · obtain ⟨h2, h3⟩ := h _ (eigen_sub hτ.ne' hc)
    rw [le_div_iff₀ hτ] at h2
    rw [div_le_iff₀ hτ] at h3
    rw [abs_le]; constructor <;> nlinarith

end LinearizedUpdatesAux

/-- (D.5), together with the fact that the extreme eigenvalues are attained. -/
theorem LKL_spectrum (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ) :
    IsLeast {c | Module.End.HasEigenvalue (LKL V τ) c} (gammaKL V τ) ∧
      gammaStar V / (1 + τ) ≤ gammaKL V τ ∧
      ∀ c, Module.End.HasEigenvalue (LKL V τ) c → c ≤ lambdaStar V := by
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  have key : ∀ c, Module.End.HasEigenvalue (LKL V τ) c →
      gammaStar V / (1 + τ) ≤ c ∧ c ≤ lambdaStar V := fun c hc => by
    obtain ⟨ξ, hξ⟩ := hc.exists_hasEigenvector
    have h1 := LKL_inner (V := V) hτ ξ ξ
    have h2 := Lstar_rayleigh hV ho ξ
    have h3 := innerW_bounds hτ ξ
    have h4 : 0 < ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ.2; positivity
    have h5 : innerW τ (LKL V τ ξ) ξ = c * innerW τ ξ ξ := by
      rw [hξ.apply_eq_smul, innerW, innerW, Tan.vec_smul, Tan.mat_smul, inner_smul_left,
        Matrix.smul_mul, Matrix.trace_smul, conj_trivial, smul_eq_mul]; ring
    have hc0 : 0 < c := by
      by_contra hc0
      nlinarith [mul_pos g0 h4, mul_nonneg (neg_nonneg.2 (not_lt.1 hc0)) (h4.le.trans h3.1)]
    constructor
    · rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ h4
      nlinarith
    · refine le_of_mul_le_mul_right ?_ (h4.trans_le h3.1)
      nlinarith
  have hne : {c | Module.End.HasEigenvalue (LKL V τ) c}.Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : Tan d)
    obtain ⟨c, _, hc, _⟩ := exists_eigenvalues (scale hτ) (scale_symm hV ho hτ) hx
    exact ⟨c, hc⟩
  have hl : IsLeast {c | Module.End.HasEigenvalue (LKL V τ) c} (gammaKL V τ) :=
    ⟨hne.csInf_mem (Module.End.finite_hasEigenvalue _),
      fun c hc => csInf_le (Module.End.finite_hasEigenvalue _).bddBelow hc⟩
  exact ⟨hl, (key _ hl.1).1, fun c hc => (key c hc).2⟩

/-- Contraction of the linearized Riemannian update. -/
theorem riem_linear_contraction (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (hτ' : τ ≤ (lambdaStar V)⁻¹) (ξ : Tan d) :
    ‖ξ - τ • Lstar V ξ‖ ≤ (1 - τ * gammaStar V) * ‖ξ‖ := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  exact contraction (LinearEquiv.refl ℝ _) (G := (Lstar V : Tan d →ₗ[ℝ] Tan d))
    (Lstar_symmetric hV ho) hτ (by linarith) hτ' (by linarith)
    (fun c hc => ⟨(gammaStar_isLeast hV ho).2 hc, (lambdaStar_isGreatest hV ho).2 hc⟩) ξ

/-- Contraction of the linearized Bregman update. -/
theorem breg_linear_contraction (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (hτ : 0 < τ)
    (hτ' : τ ≤ (lambdaStar V)⁻¹) (ξ : Tan d) :
    normW τ (ξ - τ • LKL V τ ξ) ≤ (1 - τ * gammaKL V τ) * normW τ ξ := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  obtain ⟨h1, h2, h3⟩ := LKL_spectrum hV ho hτ
  rw [← scale_norm hτ, ← scale_norm hτ]
  exact contraction (scale hτ) (scale_symm hV ho hτ) hτ (by linarith) hτ' (h3 _ h1.1)
    (fun c hc => ⟨h1.2 hc, h3 c hc⟩) ξ

end FisherRaoGVI
