module

public import FisherRaoGVI.Complements
public import FisherRaoGVI.ShellExample
public import FisherRaoGVI.SharpCorollaries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Appendix D.4: the shell potential `V_{k,ℓ}`, (D.13) to (D.16)

Coordinates: `θ ∈ ℝ^{k+1}` with `x = θ 0` and `y = (θ 1, …, θ k)`; `q θ θ = ‖y‖²` and
`rad θ = r(y) = √(k + ‖y‖²)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

open ShellExampleAux (q rad)

/-- `½ [h - k log(1 + h/k)]`, the left side of (D.13). -/
noncomputable def shellDev (k : ℕ) (h : ℝ) : ℝ := (h - k * Real.log (1 + h / k)) / 2

/-- The density `f_k` of `‖Y‖² ∼ χ²_k`. -/
noncomputable def chiSqDens (k : ℕ) (v : ℝ) : ℝ :=
  if 0 < v then v ^ ((k : ℝ) / 2 - 1) * Real.exp (-v / 2) / (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2))
  else 0

/-- The density `f_r(v) = 2 v f_k(v² - k)` of `r(Y) = √(k + ‖Y‖²)`, zero below `√k`. -/
noncomputable def radDens (k : ℕ) (v : ℝ) : ℝ :=
  if √(k : ℝ) < v then 2 * v * chiSqDens k (v ^ 2 - k) else 0

/-- `r₀ = √(2k + h)`. -/
noncomputable def shellRadius (k : ℕ) (h : ℝ) : ℝ := √(2 * k + h)

/-- `p_tail = P(r(Y) ≥ r₀)`. -/
noncomputable def tailProb (k : ℕ) (h : ℝ) : ℝ :=
  (stdG k).real {y | shellRadius k h ≤ √(k + ‖y‖ ^ 2)}

/-- `ω = f_r(r₀) / p_tail`. -/
noncomputable def hazard (k : ℕ) (h : ℝ) : ℝ := radDens k (shellRadius k h) / tailProb k h

/-- The bump `φ`: smooth, nonnegative, supported on `[-1, 1]`, constant and positive on
`[-1/2, 1/2]`, with unit integral. -/
noncomputable def shellBump (u : ℝ) : ℝ := ShellExampleAux.ph u / ∫ w, ShellExampleAux.ph w

/-- `ψ'(v) = ∫_{-∞}^{ωv} φ`. -/
noncomputable def shellSlope (ω v : ℝ) : ℝ := ∫ w in Set.Iic (ω * v), shellBump w

/-- `ψ''(v) = ω φ(ω v)`. -/
noncomputable def shellCurv (ω v : ℝ) : ℝ := ω * shellBump (ω * v)

/-- `ψ`, the primitive of `ψ'` with `ψ(0) = 0`. -/
noncomputable def shellProfile (ω v : ℝ) : ℝ := ∫ t in (0 : ℝ)..v, shellSlope ω t

variable {k : ℕ}

/-- The shell coordinate `r(y) - r₀ + σ x`. -/
noncomputable def shellCoord (h σ : ℝ) (θ : Vec (k + 1)) : ℝ := rad θ - shellRadius k h + σ * θ 0

/-- `U_σ(x, y) = ψ(r(y) - r₀ + σ x)`. -/
noncomputable def shellU (h σ : ℝ) (θ : Vec (k + 1)) : ℝ :=
  shellProfile (hazard k h) (shellCoord h σ θ)

/-- `A_σ = E[ψ''(r(Y) - r₀ + σ T)]`. -/
noncomputable def shellA (k : ℕ) (h σ : ℝ) : ℝ :=
  ∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) ∂stdG (k + 1)

/-- `B_σ = k⁻¹ E[tr ∇²_yy U_σ(T, Y)]`. -/
noncomputable def shellB (k : ℕ) (h σ : ℝ) : ℝ :=
  (∫ θ : Vec (k + 1), ∑ i : Fin k, hess (shellU h σ) θ i.succ i.succ ∂stdG (k + 1)) / k

/-- The shell potential (D.15). -/
noncomputable def shellV (k : ℕ) (h σ : ℝ) (θ : Vec (k + 1)) : ℝ :=
  θ 0 ^ 2 / (8 * h) + q θ θ / 4 +
    (shellU h σ θ - inner ℝ (∫ z, gradient (shellU h σ) z ∂stdG (k + 1)) θ) / (2 * shellB k h σ)

/-- The tuning condition (D.14). -/
structure ShellTuned (k : ℕ) (h σ : ℝ) : Prop where
  pos : 0 < σ
  tuned : σ ^ 2 * shellA k h σ = 2 * (1 - 1 / (4 * h)) * shellB k h σ
  small : hazard k h * σ ≤ 1

/-- The covariance direction `X_k = diag(0, I_k / √k)` of (D.16). -/
noncomputable def shellX (k : ℕ) : Mat (k + 1) := Matrix.diagonal (Fin.cons 0 fun _ => 1 / √(k : ℝ))

/-- The mean direction `u = (-(r₀² - k) / (2 σ √k r₀), 0)` of (D.16). -/
noncomputable def shellDir (k : ℕ) (h σ : ℝ) : Vec (k + 1) :=
  EuclideanSpace.single 0
    (-((shellRadius k h ^ 2 - k) / (2 * σ * √(k : ℝ) * shellRadius k h)))

/-- The Gaussian shell estimates: `h ≍ √(kℓ)`, `p_tail ≍ e^{-ℓ}/√ℓ`, `ω ≍ h/√k`, `r₀ ≍ √k`, and the
density bounds (D.17). -/
structure RadialBounds (c : ℝ) (k : ℕ) (l h : ℝ) : Prop where
  h_pos : 0 < h
  dev : shellDev k h = l
  h_scale : Comparable c h √(k * l)
  tail_pos : 0 < tailProb k h
  tail_scale : Comparable c (tailProb k h) (Real.exp (-l) / √l)
  hazard_scale : Comparable c (hazard k h) (h / √k)
  radius_scale : Comparable c (shellRadius k h) √k
  law : (stdG k).map (fun y => √(k + ‖y‖ ^ 2)) =
    volume.withDensity fun v => ENNReal.ofReal (radDens k v)
  slope : Comparable c (-deriv (fun v => Real.log (radDens k v)) (shellRadius k h)) (hazard k h)
  tangent : ∀ v, radDens k (shellRadius k h + v) ≤ radDens k (shellRadius k h) *
    Real.exp (v * deriv (fun v => Real.log (radDens k v)) (shellRadius k h))
  near : ∀ v, |v| ≤ 3 / hazard k h →
    Comparable c (radDens k (shellRadius k h + v)) (radDens k (shellRadius k h))

/-- The conclusions of the shell analysis: (D.18) to (D.22). -/
structure ShellEstimates (c : ℝ) (k : ℕ) (l h σ : ℝ) : Prop where
  tuned : ShellTuned k h σ
  scale : Comparable c (σ ^ 2) h⁻¹
  h_scale : Comparable c h √(k * l)
  smooth : ContDiff ℝ (⊤ : ℕ∞) (shellV k h σ)
  curvature : UniformCurvature (shellV k h σ)
  optimal : IsOptimal (shellV k h σ) (0, 1)
  alpha : alphaRel (shellV k h σ) 1 = (4 * h)⁻¹
  beta : Comparable c (betaRel (shellV k h σ) 1) (h / tailProb k h)
  kappa : Comparable c (kappaRel (shellV k h σ) 1) (k * l ^ (3 / 2 : ℝ) * Real.exp l)
  kappa_aff : Comparable c (kappaAff (shellV k h σ)) (h / tailProb k h)
  tail_scale : Comparable c (tailProb k h) (Real.exp (-l) / √l)
  gamma : Comparable c (gammaStar (shellV k h σ))⁻¹ h
  lambda : Comparable c (lambdaStar (shellV k h σ)) h
  tangent_quotient : Comparable c
    (inner ℝ (Lstar (shellV k h σ) (Tan.mk (shellDir k h σ) (shellX k)))
        (Tan.mk (shellDir k h σ) (shellX k)) / ‖Tan.mk (shellDir k h σ) (shellX k)‖ ^ 2) h⁻¹
  covariance_quotient : Comparable c
    (inner ℝ (Lstar (shellV k h σ) (Tan.mk 0 (shellX k))) (Tan.mk 0 (shellX k)) /
      ‖Tan.mk 0 (shellX k)‖ ^ 2) h

end FisherRaoGVI
