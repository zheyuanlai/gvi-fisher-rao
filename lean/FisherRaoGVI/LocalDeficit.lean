module

public import FisherRaoGVI.LinearizedUpdates
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Tactic

/-! # Corollary 6.6 and Remark 6.7: best stable step of the linearized updates

The paper states these for the examples of Theorem 6.5, where `γ_⋆⁻¹ ≍ Λ_⋆ ≍ τ`. The bounds below
hold for every target in terms of `γ_⋆ / Λ_⋆`; `deficit_of_sharp` is the form used in the paper. -/

@[expose] public section

open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d : ℕ}

/-- The spectral radius. Both linearized updates are self-adjoint in an inner product, so all their
eigenvalues are real. -/
def specRad (J : Tan d →ₗ[ℝ] Tan d) : ℝ := sSup {r | ∃ c, Module.End.HasEigenvalue J c ∧ r = |c|}

/-- `J_{s,Δt} = DΦ_{s,Δt}(a⋆)`; see `updateMap_hasFDerivAt`. -/
def linUpdate (u : Update) (V : Vec d → ℝ) (h : ℝ) : Tan d →ₗ[ℝ] Tan d :=
  LinearMap.id - h • updateGen u V h

/-- The norm in which each linearized update is self-adjoint. -/
def updateNorm (u : Update) (h : ℝ) (ξ : Tan d) : ℝ :=
  match u with
  | .riemannian => ‖ξ‖
  | .bregman => normW h ξ

/-- The infimum of the spectral radius over stable steps. -/
def bestRate (u : Update) (V : Vec d → ℝ) : ℝ :=
  sInf {r | ∃ h, 0 < h ∧ specRad (linUpdate u V h) < 1 ∧ r = specRad (linUpdate u V h)}

/-- `x` and `y` agree up to the factor `c`. -/
def Comparable (c x y : ℝ) : Prop := y / c ≤ x ∧ x ≤ c * y

namespace LocalDeficitAux

variable {V : Vec d → ℝ} {τ : ℝ}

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

theorem frobSq_nonneg (M : Mat d) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem innerW_self (ξ : Tan d) : innerW τ ξ ξ = ‖ξ.vec‖ ^ 2 + (1 + τ) / 2 * frobSq ξ.mat := by
  rw [innerW, Tan.trace_mul_self, real_inner_self_eq_norm_sq]

theorem innerW_bounds (hτ : 0 < τ) (ξ : Tan d) :
    ‖ξ‖ ^ 2 ≤ innerW τ ξ ξ ∧ innerW τ ξ ξ ≤ (1 + τ) * ‖ξ‖ ^ 2 := by
  rw [innerW_self, Tan.norm_sq]
  constructor <;> nlinarith [mul_nonneg hτ.le (frobSq_nonneg ξ.mat), mul_nonneg hτ.le (sq_nonneg ‖ξ.vec‖)]

/-- Both generators are self-adjoint for an inner product `⟪S ·, S ·⟫` comparable to `⟪·, ·⟫`. -/
theorem exists_isometry (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    (hτ : 0 < τ) : ∃ S : Tan d ≃ₗ[ℝ] Tan d,
      (∀ ξ η, inner ℝ (S (updateGen u V τ ξ)) (S η) = inner ℝ (S ξ) (S (updateGen u V τ η))) ∧
      (∀ ξ, updateNorm u τ ξ = ‖S ξ‖) ∧
      (∀ ξ, inner ℝ (S (updateGen u V τ ξ)) (S ξ) = inner ℝ (Lstar V ξ) ξ) ∧
      (∀ ξ, ‖ξ‖ ^ 2 ≤ ‖S ξ‖ ^ 2 ∧ ‖S ξ‖ ^ 2 ≤ (1 + τ) * ‖ξ‖ ^ 2) ∧
      ∀ ξ, ξ.mat = 0 → ‖S ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  cases u
  · refine ⟨LinearEquiv.refl ℝ _, Lstar_symmetric hV ho, fun _ => rfl, fun _ => rfl,
      fun ξ => ⟨le_rfl, ?_⟩, fun _ _ => rfl⟩
    change ‖ξ‖ ^ 2 ≤ _
    nlinarith [mul_nonneg hτ.le (sq_nonneg ‖ξ‖)]
  · have hs (ξ : Tan d) : ‖scale hτ ξ‖ ^ 2 = innerW τ ξ ξ := by
      rw [← real_inner_self_eq_norm_sq, scale_inner]
    refine ⟨scale hτ, fun ξ η => ?_, fun ξ => (scale_norm hτ ξ).symm, fun ξ => ?_, fun ξ => ?_,
      fun ξ h => ?_⟩
    · rw [scale_inner, scale_inner]; exact LKL_symmetric hV ho hτ ξ η
    · rw [scale_inner]; exact LKL_inner hτ ξ ξ
    · rw [hs]; exact innerW_bounds hτ ξ
    · rw [hs, innerW_self, Tan.norm_sq, h]; simp [frobSq]

theorem eigen_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {G : E →ₗ[ℝ] E} (hτ : τ ≠ 0) {c : ℝ}
    (hc : Module.End.HasEigenvalue (LinearMap.id - τ • G) c) :
    Module.End.HasEigenvalue G ((1 - c) / τ) := by
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hv.2⟩
  have h : v - τ • G v = c • v := hv.apply_eq_smul
  rw [div_eq_inv_mul, mul_smul, sub_smul, one_smul, ← h, sub_sub_cancel, inv_smul_smul₀ hτ]

theorem sub_eigen {E : Type*} [AddCommGroup E] [Module ℝ E] {G : E →ₗ[ℝ] E} {c : ℝ}
    (hc : Module.End.HasEigenvalue G c) :
    Module.End.HasEigenvalue (LinearMap.id - τ • G) (1 - τ * c) := by
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hv.2⟩
  have h : G v = c • v := hv.apply_eq_smul
  change v - τ • G v = _
  rw [h]; module

theorem abs_le_specRad {J : Tan d →ₗ[ℝ] Tan d} {c : ℝ} (hc : Module.End.HasEigenvalue J c) :
    |c| ≤ specRad J := by
  refine le_csSup (((Module.End.finite_hasEigenvalue J).image fun c => |c|).subset ?_).bddAbove
    ⟨c, hc, rfl⟩
  rintro r ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

variable [NeZero d]

/-- The mean component of `ℒ_⋆` on pure translations has unit Rayleigh quotient. -/
theorem exists_unit (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    ∃ ξ : Tan d, ξ ≠ 0 ∧ ξ.mat = 0 ∧ inner ℝ (Lstar V ξ) ξ = ‖ξ‖ ^ 2 := by
  obtain ⟨α, β, h0, h1, h2⟩ := hV.bounds
  have hn : Normalized V α β := ⟨hV.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩
  have hH : ∫ z, hess V z 0 0 ∂ProbabilityTheory.stdGaussian (Vec d) = 1 := by
    have := congrFun (congrFun (optimal_stationary hn ho).2 0) 0
    rw [show ((0 : Vec d), (1 : Mat d)).2⁻¹ = 1 from inv_one, meanHess, Matrix.of_apply, law,
      ProbabilityTheory.multivariateGaussian_zero_one] at this
    simpa using this.symm
  set e : Vec d := EuclideanSpace.single 0 1 with he
  have hm : (Tan.mk e 0).mat = 0 := Tan.mat_mk (Matrix.transpose_zero)
  have hN : ‖Tan.mk e (0 : Mat d)‖ ^ 2 = 1 := by
    rw [Tan.norm_sq, hm, Tan.vec_mk, he]; simp [frobSq]
  refine ⟨Tan.mk e 0, fun h => by simp [h] at hN, hm, ?_⟩
  rw [hN, Lstar_quadratic hV ho, hm, Tan.vec_mk]
  have h3 (z : Vec d) : inner ℝ ((2 : ℝ) • e + act (0 : Mat d) z)
      (act (hess V z) ((2 : ℝ) • e + act (0 : Mat d) z)) = 4 * hess V z 0 0 := by
    have : act (0 : Mat d) z = 0 := by simp [act]
    rw [this, add_zero, act, Matrix.inner_toEuclideanCLM, he]
    simp [Matrix.mulVec_smul]
    ring
  simp only [h3, MeasureTheory.integral_const_mul, hH]
  simp [frobSq]

/-- What is needed about the spectrum of the generators. -/
theorem gen_spectrum (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    (hτ : 0 < τ) :
    (∀ c, Module.End.HasEigenvalue (updateGen u V τ) c →
      gammaStar V ≤ c * (1 + τ) ∧ c ≤ lambdaStar V) ∧
    (∃ c, Module.End.HasEigenvalue (updateGen u V τ) c ∧ c ≤ gammaStar V) ∧
    (∃ c, Module.End.HasEigenvalue (updateGen u V τ) c ∧ lambdaStar V ≤ c * (1 + τ)) ∧
    ∃ c, Module.End.HasEigenvalue (updateGen u V τ) c ∧ 1 ≤ c := by
  obtain ⟨S, h1, -, h3, h4, h5⟩ := exists_isometry hV ho u hτ
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  have hpos {ξ : Tan d} (h : ξ ≠ 0) : 0 < ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 h; positivity
  have hL {ξ : Tan d} {c : ℝ} (h : Module.End.HasEigenvector (Lstar V : Tan d →ₗ[ℝ] Tan d) c ξ) :
      inner ℝ (Lstar V ξ) ξ = c * ‖ξ‖ ^ 2 := by
    have : Lstar V ξ = c • ξ := h.apply_eq_smul
    rw [this, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  refine ⟨fun c hc => ?_, ?_, ?_, ?_⟩
  · obtain ⟨ξ, hξ⟩ := hc.exists_hasEigenvector
    have e := h3 ξ
    rw [hξ.apply_eq_smul, map_smul, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial] at e
    have h2 := Lstar_rayleigh hV ho ξ
    have p := hpos hξ.2
    have hb := h4 ξ
    have hc0 : 0 < c := by
      by_contra hc0
      nlinarith [mul_pos g0 p, mul_nonneg (neg_nonneg.2 (not_lt.1 hc0)) (p.le.trans hb.1)]
    constructor
    · refine le_of_mul_le_mul_right ?_ p
      nlinarith
    · refine le_of_mul_le_mul_right ?_ (p.trans_le hb.1)
      nlinarith
  · obtain ⟨ξ, hξ⟩ := (gammaStar_isLeast hV ho).1.exists_hasEigenvector
    obtain ⟨c, _, hc, -, h, -⟩ := exists_eigenvalues S h1 hξ.2
    refine ⟨c, hc, le_of_mul_le_mul_right ?_ ((hpos hξ.2).trans_le (h4 ξ).1)⟩
    rw [h3, hL hξ] at h
    nlinarith [(h4 ξ).1]
  · obtain ⟨ξ, hξ⟩ := (lambdaStar_isGreatest hV ho).1.exists_hasEigenvector
    obtain ⟨_, c, -, hc, -, h⟩ := exists_eigenvalues S h1 hξ.2
    refine ⟨c, hc, le_of_mul_le_mul_right ?_ (hpos hξ.2)⟩
    rw [h3, hL hξ] at h
    have hc0 : 0 < c := by
      by_contra hc0
      nlinarith [mul_pos (one_pos.trans_le g1) (hpos hξ.2),
        mul_nonneg (neg_nonneg.2 (not_lt.1 hc0)) (sq_nonneg ‖S ξ‖)]
    nlinarith [(h4 ξ).2]
  · obtain ⟨ξ, h0, hm, hq⟩ := exists_unit hV ho
    obtain ⟨_, c, -, hc, -, h⟩ := exists_eigenvalues S h1 h0
    refine ⟨c, hc, le_of_mul_le_mul_right ?_ (hpos h0)⟩
    rw [h3, hq, h5 ξ hm] at h
    linarith

theorem stable_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    (hτ : 0 < τ) (h : specRad (linUpdate u V τ) < 1) : τ ≤ 8 / lambdaStar V := by
  obtain ⟨-, -, ⟨c, hc, h1⟩, b, hb, h2⟩ := gen_spectrum hV ho u hτ
  have g1 := (gammaStar_le_one hV ho).2.2
  have hc := (abs_lt.1 ((abs_le_specRad (sub_eigen hc)).trans_lt h)).1
  have hb := (abs_lt.1 ((abs_le_specRad (sub_eigen hb)).trans_lt h)).1
  rw [le_div_iff₀ (by linarith)]
  have h3 : τ < 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hτ.le]

theorem le_specRad (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    (hτ : 0 < τ) : 1 - τ * gammaStar V ≤ specRad (linUpdate u V τ) := by
  obtain ⟨-, ⟨c, hc, h1⟩, -⟩ := gen_spectrum hV ho u hτ
  refine le_trans ?_ ((le_abs_self _).trans (abs_le_specRad (sub_eigen hc)))
  nlinarith

/-- Eigenvalues at the step `Λ_⋆⁻¹`. -/
theorem eigen_good (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {c : ℝ}
    (hc : Module.End.HasEigenvalue (linUpdate u V (lambdaStar V)⁻¹) c) :
    |c| ≤ 1 - gammaStar V / lambdaStar V / 2 := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  have hl : 0 < lambdaStar V := by linarith
  have h1 : (lambdaStar V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ g1
  have h0 : 0 < (lambdaStar V)⁻¹ := by positivity
  obtain ⟨h2, h3⟩ := (gen_spectrum hV ho u h0).1 _ (eigen_sub h0.ne' hc)
  rw [div_inv_eq_mul] at h2 h3
  have h4 : 0 ≤ c := by
    by_contra h
    nlinarith
  have h5 : gammaStar V ≤ (1 - c) * lambdaStar V * 2 := by
    have : 0 ≤ (1 - c) * lambdaStar V := by
      by_contra h
      nlinarith
    nlinarith
  rw [abs_of_nonneg h4, div_div, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

theorem specRad_good (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) :
    specRad (linUpdate u V (lambdaStar V)⁻¹) ≤ 1 - gammaStar V / lambdaStar V / 2 := by
  have h0 : 0 < (lambdaStar V)⁻¹ :=
    inv_pos.2 (one_pos.trans_le (gammaStar_le_one hV ho).2.2)
  obtain ⟨-, ⟨c, hc, -⟩, -⟩ := gen_spectrum hV ho u h0
  refine csSup_le ⟨_, _, sub_eigen hc, rfl⟩ ?_
  rintro r ⟨c, hc, rfl⟩
  exact eigen_good hV ho u hc

theorem ratio_pos (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    0 < gammaStar V / lambdaStar V := by
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  exact div_pos g0 (by linarith)

theorem deficit_bounds (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) :
    Comparable 8 (1 - bestRate u V) (gammaStar V / lambdaStar V) := by
  have hr := ratio_pos hV ho
  have h0 : 0 < (lambdaStar V)⁻¹ :=
    inv_pos.2 (one_pos.trans_le (gammaStar_le_one hV ho).2.2)
  have g0 := (gammaStar_le_one hV ho).1
  have hg := specRad_good hV ho u
  constructor
  · have : bestRate u V ≤ specRad (linUpdate u V (lambdaStar V)⁻¹) := by
      refine csInf_le ⟨0, ?_⟩ ⟨_, h0, by linarith, rfl⟩
      rintro r ⟨h, hh, -, rfl⟩
      obtain ⟨-, ⟨c, hc, -⟩, -⟩ := gen_spectrum hV ho u hh
      exact (abs_nonneg _).trans (abs_le_specRad (sub_eigen hc))
    linarith
  · have : 1 - 8 * (gammaStar V / lambdaStar V) ≤ bestRate u V := by
      refine le_csInf ⟨_, _, h0, by linarith, rfl⟩ ?_
      rintro r ⟨h, hh, hs, rfl⟩
      refine le_trans ?_ (le_specRad hV ho u hh)
      have := mul_le_mul_of_nonneg_right (stable_le hV ho u hh hs) g0.le
      rw [div_mul_eq_mul_div, mul_div_assoc] at this
      linarith
    linarith

theorem count_lower (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (hκ : 16 ≤ lambdaStar V / gammaStar V) (u : Update) {ε : ℝ} (hτ : 0 < τ)
    (hs : specRad (linUpdate u V τ) < 1) {n : ℕ}
    (hn : ∀ ξ, updateNorm u τ ((linUpdate u V τ ^ n) ξ) ≤ ε * updateNorm u τ ξ) :
    lambdaStar V / gammaStar V * Real.log (1 / ε) / 16 ≤ n := by
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  obtain ⟨S, -, h2, -⟩ := exists_isometry hV ho u hτ
  obtain ⟨-, ⟨c, hc, h1⟩, -⟩ := gen_spectrum hV ho u hτ
  obtain ⟨ξ, hξ⟩ := (sub_eigen (τ := τ) hc).exists_hasEigenvector
  have hl : 0 < lambdaStar V := by linarith
  set x := 8 * (gammaStar V / lambdaStar V) with hx
  have hx0 : 0 < x := by have := ratio_pos hV ho; positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [le_div_iff₀ g0] at hκ
    rw [hx, mul_div_assoc', div_le_iff₀ hl]; linarith
  have hμ : 1 - x ≤ 1 - τ * c := by
    have h3 := mul_le_mul_of_nonneg_right (stable_le hV ho u hτ hs) g0.le
    rw [div_mul_eq_mul_div, mul_div_assoc] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 hτ.le
    linarith
  have hp : (1 - x) ^ n ≤ ε := by
    have h3 := hn ξ
    have h4 : (linUpdate u V τ ^ n) ξ = (1 - τ * c) ^ n • ξ := hξ.pow_apply n
    have hS : 0 < ‖S ξ‖ := norm_pos_iff.2 (by simpa using hξ.2)
    rw [h2, h2, h4, map_smul, norm_smul] at h3
    exact (pow_le_pow_left₀ (by linarith) hμ n).trans
      ((le_abs_self _).trans (le_of_mul_le_mul_right h3 hS))
  have h5 : n * Real.log (1 - x) ≤ Real.log ε := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) n) hp
  have h6 : -(2 * x) ≤ Real.log (1 - x) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have h7 : Real.log (1 / ε) ≤ n * (2 * x) := by
    rw [one_div, Real.log_inv]
    nlinarith [mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) n)]
  rw [div_le_iff₀ (by norm_num), div_mul_eq_mul_div, div_le_iff₀ g0]
  calc lambdaStar V * Real.log (1 / ε) ≤ lambdaStar V * (n * (2 * x)) :=
        mul_le_mul_of_nonneg_left h7 hl.le
    _ = n * 16 * gammaStar V := by rw [hx]; field_simp; ring

theorem count_upper (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 16 * (lambdaStar V / gammaStar V * Real.log (1 / ε)) ≤ n)
    (hε1 : ε ≤ 1) (ξ : Tan d) :
    updateNorm u (lambdaStar V)⁻¹ ((linUpdate u V (lambdaStar V)⁻¹ ^ n) ξ) ≤
      ε * updateNorm u (lambdaStar V)⁻¹ ξ := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  have hl : 0 < lambdaStar V := by linarith
  have h0 : 0 < (lambdaStar V)⁻¹ := by positivity
  have hr := ratio_pos hV ho
  have hr1 : gammaStar V / lambdaStar V ≤ 1 := (div_le_one hl).2 (by linarith)
  obtain ⟨S, h1, h2, -⟩ := exists_isometry hV ho u h0
  have hJ : ∀ x y, inner ℝ (S (linUpdate u V (lambdaStar V)⁻¹ x)) (S y) =
      inner ℝ (S x) (S (linUpdate u V (lambdaStar V)⁻¹ y)) := fun x y => by
    simp only [linUpdate, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub,
      map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1,
      conj_trivial]
  set r := 1 - gammaStar V / lambdaStar V / 2 with hrdef
  have hr0 : 0 ≤ r := by linarith
  have hpow : ∀ n : ℕ, ‖S ((linUpdate u V (lambdaStar V)⁻¹ ^ n) ξ)‖ ≤ r ^ n * ‖S ξ‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
      exact (norm_le_of_eigenvalues S hJ hr0 (fun c hc => eigen_good hV ho u hc) _).trans
        (mul_le_mul_of_nonneg_left ih hr0)
  rw [h2, h2]
  refine (hpow n).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have h3 : Real.log (1 / ε) ≤ n * (gammaStar V / lambdaStar V / 2) := by
    have := mul_le_mul_of_nonneg_right hn hr.le
    have e : 16 * (lambdaStar V / gammaStar V * Real.log (1 / ε)) * (gammaStar V / lambdaStar V) =
        16 * Real.log (1 / ε) := by field_simp
    rw [e] at this
    linarith
  calc r ^ n ≤ Real.exp (-(gammaStar V / lambdaStar V / 2)) ^ n :=
        pow_le_pow_left₀ hr0 (by linarith [Real.add_one_le_exp (-(gammaStar V / lambdaStar V / 2))]) n
    _ = Real.exp (-(n * (gammaStar V / lambdaStar V / 2))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 (by linarith)
    _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

end LocalDeficitAux

open LocalDeficitAux

theorem bestRate_deficit :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → ∀ u : Update,
        Comparable c (1 - bestRate u V) (gammaStar V / lambdaStar V) :=
  ⟨8, by norm_num, fun _ _ _ hV ho u => deficit_bounds hV ho u⟩

/-- Remark 6.7: every stable step is `O(Λ_⋆⁻¹)`. -/
theorem stable_step_le :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → ∀ (u : Update) (h : ℝ), 0 < h → specRad (linUpdate u V h) < 1 →
        h ≤ c / lambdaStar V :=
  ⟨8, by norm_num, fun _ _ _ hV ho u _ hh hs => stable_le hV ho u hh hs⟩

/-- The iteration count: a norm reduction by `ε` in every direction needs
`(Λ_⋆ / γ_⋆) log (1 / ε)` iterations for every stable step, and one stable step, independent of `ε`,
attains this order. -/
theorem iteration_count :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → c ≤ lambdaStar V / gammaStar V →
      ∀ u : Update,
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ h : ℝ, 0 < h → specRad (linUpdate u V h) < 1 → ∀ n : ℕ,
          (∀ ξ, updateNorm u h ((linUpdate u V h ^ n) ξ) ≤ ε * updateNorm u h ξ) →
            lambdaStar V / gammaStar V * Real.log (1 / ε) / c ≤ n) ∧
        ∃ h : ℝ, 0 < h ∧ specRad (linUpdate u V h) < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ n : ℕ,
          c * (lambdaStar V / gammaStar V * Real.log (1 / ε)) ≤ n →
            ∀ ξ, updateNorm u h ((linUpdate u V h ^ n) ξ) ≤ ε * updateNorm u h ξ := by
  refine ⟨16, by norm_num, fun d _ V hV ho hκ u =>
    ⟨fun ε hε hε1 h hh hs n hn => count_lower hV ho hκ u hh hs hn, (lambdaStar V)⁻¹, ?_, ?_,
      fun ε hε hε1 n hn => count_upper hV ho u hε hn (by linarith)⟩⟩
  · exact inv_pos.2 (one_pos.trans_le (gammaStar_le_one hV ho).2.2)
  · linarith [specRad_good hV ho u, ratio_pos hV ho]

/-- Corollary 6.6: if `γ_⋆⁻¹ ≍ T` and `Λ_⋆ ≍ T`, as for the examples of Theorem 6.5, the deficit of
the best stable step is `≍ T⁻²`. -/
theorem deficit_of_sharp {c : ℝ} (hc : 1 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → ∀ T : ℝ, 0 < T → Comparable c (gammaStar V)⁻¹ T →
        Comparable c (lambdaStar V) T → ∀ u : Update,
          Comparable c' (1 - bestRate u V) (T ^ 2)⁻¹ := by
  have hc0 : 0 < c := by linarith
  refine ⟨8 * c ^ 2, by nlinarith, fun d _ V hV ho T hT h1 h2 u => ?_⟩
  obtain ⟨h3, h4⟩ := deficit_bounds hV ho u
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  have hl : 0 < lambdaStar V := by linarith
  have a1 : T * gammaStar V ≤ c := by
    have := h1.1
    rwa [div_le_iff₀ hc0, inv_mul_eq_div, le_div_iff₀ g0] at this
  have a2 : 1 ≤ c * T * gammaStar V := by
    have := h1.2
    rwa [inv_le_iff_one_le_mul₀ g0] at this
  have a3 : T ≤ lambdaStar V * c := (div_le_iff₀ hc0).1 h2.1
  have b1 : (T ^ 2)⁻¹ / c ^ 2 ≤ gammaStar V / lambdaStar V := by
    rw [← one_div, div_div, div_le_div_iff₀ (by positivity) hl]
    nlinarith [h2.2, mul_le_mul_of_nonneg_left a2 (mul_pos hc0 hT).le]
  have b2 : gammaStar V / lambdaStar V ≤ c ^ 2 * (T ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hl (by positivity)]
    calc gammaStar V * T ^ 2 = (T * gammaStar V) * T := by ring
      _ ≤ c * (lambdaStar V * c) := mul_le_mul a1 a3 hT.le hc0.le
      _ = c ^ 2 * lambdaStar V := by ring
  constructor
  · rw [mul_comm (8 : ℝ), ← div_div]
    linarith
  · linarith

end FisherRaoGVI
