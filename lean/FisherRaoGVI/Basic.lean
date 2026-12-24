module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Order

/-!
# Fisher–Rao Gaussian variational inference: definitions

Source: Lai and Chen, *Affine invariant convergence of Fisher–Rao gradient flows and their
discretizations for Gaussian variational inference*, arXiv:2612.16109v1, Section 2.

Everything is stated in arbitrary dimension `d`, with Mathlib's multivariate Gaussian measure,
Bochner integrals and Kullback–Leibler divergence. Matrix inequalities are in the Loewner order.
This file contains definitions only.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

/-- The state space `ℝᵈ` with its Euclidean norm. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Real `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Parameters `a = (m, C)`. The paper's `𝒜` is the subset where `C` is positive definite,
which is always an explicit hypothesis below. -/
abbrev Param (d : ℕ) := Vec d × Mat d

variable {d : ℕ}

/-! ## Target potential and curvature -/

/-- The Hessian matrix `∇²V(θ)`. -/
def hess (V : Vec d → ℝ) (θ : Vec d) : Mat d :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ V) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- `α P⁻¹ ≼ ∇²V(θ) ≼ β P⁻¹` for every `θ`. -/
def CurvatureBounds (V : Vec d → ℝ) (P : Mat d) (α β : ℝ) : Prop :=
  ∀ θ, α • P⁻¹ ≤ hess V θ ∧ hess V θ ≤ β • P⁻¹

/-- Assumption 2.1 (uniform curvature). -/
structure UniformCurvature (V : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 V
  bounds : ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ CurvatureBounds V 1 α β

/-- `α_P`, the best lower curvature constant relative to `P`. -/
def alphaRel (V : Vec d → ℝ) (P : Mat d) : ℝ := sSup {α | ∀ θ, α • P⁻¹ ≤ hess V θ}

/-- `β_P`, the best upper curvature constant relative to `P`. -/
def betaRel (V : Vec d → ℝ) (P : Mat d) : ℝ := sInf {β | ∀ θ, hess V θ ≤ β • P⁻¹}

/-- `κ_P = β_P / α_P`. -/
def kappaRel (V : Vec d → ℝ) (P : Mat d) : ℝ := betaRel V P / alphaRel V P

/-- Definition 2.4: `κ_aff = inf_{P ≻ 0} κ_P`. -/
def kappaAff (V : Vec d → ℝ) : ℝ := ⨅ P : {P : Mat d // P.PosDef}, kappaRel V P.1

/-! ## Gaussian family and objective -/

/-- `ρ_a = N(m, C)`. -/
def law (a : Param d) : Measure (Vec d) := multivariateGaussian a.1 a.2

/-- The target `π = Z⁻¹ e^{-V}`. -/
def target (V : Vec d → ℝ) : Measure (Vec d) :=
  volume.withDensity fun θ => ENNReal.ofReal (Real.exp (-V θ) / ∫ x, Real.exp (-V x))

/-- The objective `ℰ(a) = KL(ρ_a ‖ π)` of (2.2). -/
def objective (V : Vec d → ℝ) (a : Param d) : ℝ := (klDiv (law a) (target V)).toReal

/-- The explicit form `E_{ρ_a}[V] - ½ log det C`, equal to `objective` up to a constant. -/
def energy (V : Vec d → ℝ) (a : Param d) : ℝ :=
  (∫ θ, V θ ∂law a) - Real.log a.2.det / 2

/-- `g(a) = -E_{ρ_a}[∇V]` in (2.3). -/
def score (V : Vec d → ℝ) (a : Param d) : Vec d := -∫ θ, gradient V θ ∂law a

/-- `H(a) = E_{ρ_a}[∇²V]` in (2.3), entry by entry. -/
def meanHess (V : Vec d → ℝ) (a : Param d) : Mat d :=
  Matrix.of fun i j => ∫ θ, hess V θ i j ∂law a

/-- `a` is a minimizer `a⋆` of the objective over `𝒜`. -/
structure IsOptimal (V : Vec d → ℝ) (a : Param d) : Prop where
  posDef : a.2.PosDef
  le : ∀ b : Param d, b.2.PosDef → objective V a ≤ objective V b

/-- The gap `Δ(a) = ℰ(a) - ℰ(a⋆)`. -/
def gap (V : Vec d → ℝ) (opt a : Param d) : ℝ := objective V a - objective V opt

/-! ## Fisher–Rao geometry -/

/-- Matrix–vector product on Euclidean space. -/
def act (M : Mat d) (v : Vec d) : Vec d := Matrix.toEuclideanCLM (𝕜 := ℝ) M v

/-- Squared Frobenius norm. -/
def frobSq (M : Mat d) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- `‖(u, U)‖²_a` in the Fisher–Rao metric (2.4). -/
def metricSq (a : Param d) (u : Vec d) (U : Mat d) : ℝ :=
  inner ℝ u (act a.2⁻¹ u) + frobSq ((CFC.sqrt a.2)⁻¹ * U * (CFC.sqrt a.2)⁻¹) / 2

/-- The squared Fisher–Rao gradient norm `‖grad ℰ(a)‖²_a`, in the form (2.5). -/
def gradNormSq (V : Vec d → ℝ) (a : Param d) : ℝ :=
  inner ℝ (score V a) (act a.2 (score V a)) +
    frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) / 2

/-- A solution on `[0, ∞)` of the Fisher–Rao gradient flow (2.6), staying in `𝒜`. -/
structure IsFlow (V : Vec d → ℝ) (a : ℝ → Param d) : Prop where
  posDef : ∀ t, 0 ≤ t → (a t).2.PosDef
  mean : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (a s).1) (act (a t).2 (score V (a t))) (Set.Ici 0) t
  cov : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (a s).2)
      ((a t).2 - (a t).2 * meanHess V (a t) * (a t).2) (Set.Ici 0) t

/-! ## The two updates, with the gradient and Hessian estimates as arguments -/

/-- The Riemannian step (2.9) with supplied `g` and `H`. -/
def riemStep (τ : ℝ) (g : Vec d) (H : Mat d) (a : Param d) : Param d :=
  (a.1 + τ • act a.2 g,
    CFC.sqrt a.2 * NormedSpace.exp (τ • (1 - CFC.sqrt a.2 * H * CFC.sqrt a.2)) * CFC.sqrt a.2)

/-- The Bregman step (2.11) with supplied `g` and `H`. -/
def bregStep (τ : ℝ) (g : Vec d) (H : Mat d) (a : Param d) : Param d :=
  (a.1 + τ • act a.2 g, (1 + τ) • (a.2⁻¹ + τ • H)⁻¹)

/-- The Riemannian update with exact Gaussian expectations. -/
def riemUpdate (V : Vec d → ℝ) (τ : ℝ) (a : Param d) : Param d :=
  riemStep τ (score V a) (meanHess V a) a

/-- The Bregman update with exact Gaussian expectations. -/
def bregUpdate (V : Vec d → ℝ) (τ : ℝ) (a : Param d) : Param d :=
  bregStep τ (score V a) (meanHess V a) a

/-- `λ_min(C⋆^{-1/2} C₀ C⋆^{-1/2})`, as the best `c` with `c C⋆ ≼ C₀`. -/
def lambdaMinRel (Cstar C : Mat d) : ℝ := sSup {c | c • Cstar ≤ C}

/-- `λ_max(C⋆^{-1/2} C₀ C⋆^{-1/2})`, as the best `c` with `C₀ ≼ c C⋆`. -/
def lambdaMaxRel (Cstar C : Mat d) : ℝ := sInf {c | C ≤ c • Cstar}

end FisherRaoGVI
