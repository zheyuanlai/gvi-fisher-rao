module

public import FisherRaoGVI.Affine
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Optimum
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic

/-! # Section 6: the tangent space at the optimizer and the linearized generator

As in the paper, Section 6 is stated in `C⋆`-normalized coordinates, where `a⋆ = (0, I)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

/-- `Sym(d)`. -/
def SymMat (d : ℕ) : Submodule ℝ (Mat d) where
  carrier := {X | Xᵀ = X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = X + Y
    rw [Matrix.transpose_add, show Xᵀ = X from hX, show Yᵀ = Y from hY]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c X hX := by
    change (c • X)ᵀ = c • X
    rw [Matrix.transpose_smul, show Xᵀ = X from hX]

/-- Tangent vectors `(u, X) ∈ ℝᵈ × Sym(d)` at the optimizer. -/
def Tan (d : ℕ) := Vec d × SymMat d

variable {d : ℕ}

instance : AddCommGroup (Tan d) := inferInstanceAs (AddCommGroup (Vec d × SymMat d))
instance : Module ℝ (Tan d) := inferInstanceAs (Module ℝ (Vec d × SymMat d))
instance : FiniteDimensional ℝ (Tan d) :=
  inferInstanceAs (FiniteDimensional ℝ (Vec d × SymMat d))

/-- The mean component `u`. -/
def Tan.vec (ξ : Tan d) : Vec d := ξ.1

/-- The covariance component `X`. -/
def Tan.mat (ξ : Tan d) : Mat d := ξ.2.1

theorem Tan.mat_transpose (ξ : Tan d) : ξ.matᵀ = ξ.mat := ξ.2.2

/-- The tangent vector `(u, (M + Mᵀ) / 2)`; for symmetric `M` it is `(u, M)`. -/
def Tan.mk (u : Vec d) (M : Mat d) : Tan d :=
  (u, ⟨(2⁻¹ : ℝ) • (M + Mᵀ), by
    change ((2⁻¹ : ℝ) • (M + Mᵀ))ᵀ = _
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩)

@[simp] theorem Tan.vec_mk (u : Vec d) (M : Mat d) : (Tan.mk u M).vec = u := rfl

theorem Tan.mat_mk {u : Vec d} {M : Mat d} (hM : Mᵀ = M) : (Tan.mk u M).mat = M := by
  change (2⁻¹ : ℝ) • (M + Mᵀ) = M
  rw [hM, ← two_smul ℝ M, smul_smul]; norm_num

@[simp] theorem Tan.vec_add (ξ η : Tan d) : (ξ + η).vec = ξ.vec + η.vec := rfl
@[simp] theorem Tan.mat_add (ξ η : Tan d) : (ξ + η).mat = ξ.mat + η.mat := rfl
@[simp] theorem Tan.vec_smul (c : ℝ) (ξ : Tan d) : (c • ξ).vec = c • ξ.vec := rfl
@[simp] theorem Tan.mat_smul (c : ℝ) (ξ : Tan d) : (c • ξ).mat = c • ξ.mat := rfl
@[simp] theorem Tan.vec_zero : (0 : Tan d).vec = 0 := rfl
@[simp] theorem Tan.mat_zero : (0 : Tan d).mat = 0 := rfl

theorem Tan.ext {ξ η : Tan d} (h₁ : ξ.vec = η.vec) (h₂ : ξ.mat = η.mat) : ξ = η :=
  Prod.ext h₁ (Subtype.ext h₂)

theorem Tan.trace_mul_self (ξ : Tan d) : (ξ.mat * ξ.mat).trace = frobSq ξ.mat := by
  have h : ∀ i j, ξ.mat j i = ξ.mat i j := fun i j => congrFun (congrFun ξ.mat_transpose i) j
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobSq, sq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]

/-- The inner product (6.1): `⟨(u, X), (v, Y)⟩_⋆ = uᵀv + ½ Tr(XY)`. -/
@[instance_reducible]
def Tan.core (d : ℕ) : InnerProductSpace.Core ℝ (Tan d) where
  inner ξ η := inner ℝ ξ.vec η.vec + (ξ.mat * η.mat).trace / 2
  conj_inner_symm ξ η := by
    simp only [conj_trivial]
    rw [real_inner_comm, Matrix.trace_mul_comm]
  re_inner_nonneg ξ := by
    simp only [RCLike.re_to_real]
    rw [Tan.trace_mul_self]
    exact add_nonneg real_inner_self_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
  add_left ξ η ζ := by
    simp only [Tan.vec_add, Tan.mat_add, inner_add_left, Matrix.add_mul, Matrix.trace_add]; ring
  smul_left ξ η c := by
    simp only [Tan.vec_smul, Tan.mat_smul, inner_smul_left, Matrix.smul_mul, Matrix.trace_smul,
      conj_trivial, smul_eq_mul]; ring
  definite ξ h := by
    rw [Tan.trace_mul_self] at h
    have h1 : 0 ≤ inner ℝ ξ.vec ξ.vec := real_inner_self_nonneg
    have h2 : 0 ≤ frobSq ξ.mat :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine Tan.ext (inner_self_eq_zero.1 (by linarith : inner ℝ ξ.vec ξ.vec = 0)) ?_
    have h3 : frobSq ξ.mat = 0 := by linarith
    ext i j
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h4 j (Finset.mem_univ j))

instance : NormedAddCommGroup (Tan d) := (Tan.core d).toNormedAddCommGroup
instance : InnerProductSpace ℝ (Tan d) := InnerProductSpace.ofCore (Tan.core d).toCore

/-- (6.1). -/
theorem Tan.inner_def (ξ η : Tan d) :
    inner ℝ ξ η = inner ℝ ξ.vec η.vec + (ξ.mat * η.mat).trace / 2 := rfl

theorem Tan.norm_sq (ξ : Tan d) : ‖ξ‖ ^ 2 = ‖ξ.vec‖ ^ 2 + frobSq ξ.mat / 2 := by
  rw [← real_inner_self_eq_norm_sq, Tan.inner_def, Tan.trace_mul_self, real_inner_self_eq_norm_sq]

/-- The parameter `a⋆ + ξ = (u, I + X)`. -/
def Tan.param (ξ : Tan d) : Param d := (ξ.vec, 1 + ξ.mat)

/-- The displacement `a - a⋆ = (m, C - I)`. -/
def Tan.ofParam (a : Param d) : Tan d := Tan.mk a.1 (a.2 - 1)

/-- The flow field `ℱ(m, C) = (C g, C - C H C)` near `a⋆ = (0, I)`. -/
def field (V : Vec d → ℝ) (ξ : Tan d) : Tan d :=
  Tan.mk (act ξ.param.2 (score V ξ.param))
    (ξ.param.2 - ξ.param.2 * meanHess V ξ.param * ξ.param.2)

/-- `ℒ_⋆ = -Dℱ(a⋆)`. -/
def Lstar (V : Vec d → ℝ) : Tan d →L[ℝ] Tan d := -fderiv ℝ (field V) 0

/-- `γ_⋆`, the smallest eigenvalue of `ℒ_⋆`. -/
def gammaStar (V : Vec d → ℝ) : ℝ :=
  sInf {c | Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c}

/-- `Λ_⋆`, the largest eigenvalue of `ℒ_⋆`. -/
def lambdaStar (V : Vec d → ℝ) : ℝ :=
  sSup {c | Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c}

/-- `L_⋆ = log (e κ_⋆)`, in `C⋆`-normalized coordinates. -/
def logKappa (V : Vec d → ℝ) : ℝ := Real.log (Real.exp 1 * kappaRel V 1)

/-- The target is a nondegenerate Gaussian. -/
def IsGaussianTarget (V : Vec d → ℝ) : Prop := ∃ a : Param d, a.2.PosDef ∧ target V = law a

end FisherRaoGVI
