module

public import FisherRaoGVI.ShellDefs
public import FisherRaoGVI.Complements
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.LocalDeficit
public import FisherRaoGVI.LocalSharp
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.SharpBump
public import FisherRaoGVI.SharpCorollaries
public import FisherRaoGVI.SharpExtend
public import FisherRaoGVI.ShellExample
public import FisherRaoGVI.ShellRadial
public import FisherRaoGVI.ShellSpectral
public import FisherRaoGVI.Stein
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Theorem 6.5, Corollary 6.6 and Remark 6.7 for the potentials of Appendix D.4

The examples are `extendV m (bumpV √(log K))` in dimension `1 + m`, `shellV k h σ` in dimension
`k + 1`, and `extendV m (shellV k h σ)` in dimension `k + 1 + m`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-- Larger constants keep the shell estimates. -/
theorem ShellEstimates.mono {c c' l h σ : ℝ} {k : ℕ} (hc : 0 < c) (hcc : c ≤ c') (hl : 0 ≤ l)
    (hh : 0 < h) (hp : 0 < tailProb k h) (E : ShellEstimates c k l h σ) :
    ShellEstimates c' k l h σ :=
  have m {x y : ℝ} (H : Comparable c x y) (hy : 0 ≤ y) : Comparable c' x y :=
    ShellPotentialAux.comp_mono hc hcc hy H
  { E with
    scale := m E.scale (by positivity)
    h_scale := m E.h_scale (by positivity)
    beta := m E.beta (by positivity)
    kappa := m E.kappa (by positivity)
    kappa_aff := m E.kappa_aff (by positivity)
    tail_scale := m E.tail_scale (by positivity)
    gamma := m E.gamma hh.le
    lambda := m E.lambda hh.le
    tangent_quotient := m E.tangent_quotient (by positivity)
    covariance_quotient := m E.covariance_quotient hh.le }

/-- The shell estimates (D.18) to (D.22), for all `k ≥ c` and `1 ≤ ℓ ≤ ε k`: the constants of the
Gaussian shell estimates and of the spectral estimates combined. -/
theorem shell_family :
    ∃ ε c : ℝ, 0 < ε ∧ 1 ≤ c ∧ ∀ (k : ℕ) (l : ℝ), c ≤ k → 1 ≤ l → l ≤ ε * k →
      ∃ h σ : ℝ, 0 < h ∧ shellDev k h = l ∧ ShellEstimates c k l h σ := by
  obtain ⟨ε₁, c₁, hε₁, hc₁, H₁⟩ := shell_radial
  obtain ⟨ε₂, c₂, hε₂, hc₂, H₂⟩ := shell_estimates hc₁
  refine ⟨min ε₁ ε₂, max c₁ c₂, lt_min hε₁ hε₂, hc₁.trans (le_max_left _ _),
    fun k l hk hl hlk => ?_⟩
  obtain ⟨h, R⟩ := H₁ k l ((le_max_left _ _).trans hk) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k.cast_nonneg))
  obtain ⟨σ, E⟩ := H₂ k l h R ((le_max_right _ _).trans hk) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) k.cast_nonneg))
  exact ⟨h, σ, R.h_pos, R.dev, E.mono (by linarith) (le_max_right _ _) (by linarith) R.h_pos R.tail_pos⟩

/-! ### The one-dimensional bump potential -/

/-- `v''(t) = b⁻² + (1 - b⁻²) φ(b (t - b)) / E[φ(b (T - b))]`. -/
noncomputable def bumpCurv (b t : ℝ) : ℝ :=
  (b ^ 2)⁻¹ + (1 - (b ^ 2)⁻¹) * shellBump (b * (t - b)) /
    ∫ x, shellBump (b * (x - b)) ∂gaussianReal 0 1

/-- `v'`, the primitive of `v''` with `E[v'(T)] = 0`. -/
noncomputable def bumpSlope (b t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, bumpCurv b s) - ∫ x, (∫ s in (0 : ℝ)..x, bumpCurv b s) ∂gaussianReal 0 1

/-- `v`, the primitive of `v'` with `v(0) = 0`. -/
noncomputable def bumpPot (b t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, bumpSlope b s

/-- The bump potential on `ℝ¹`. -/
noncomputable def bumpV (b : ℝ) (θ : Vec 1) : ℝ := bumpPot b (θ 0)

/-! ### Independent standard Gaussian coordinates -/

variable {n m : ℕ}

/-- The first `n` coordinates `θ₁`. -/
noncomputable def headV (n m : ℕ) (z : Vec (n + m)) : Vec n := WithLp.toLp 2 fun i => z (Fin.castAdd m i)

/-- The last `m` coordinates `θ₂`. -/
noncomputable def tailV (n m : ℕ) (z : Vec (n + m)) : Vec m := WithLp.toLp 2 fun j => z (Fin.natAdd n j)

/-- `V(θ₁) + ½ ‖θ₂‖²`. -/
noncomputable def extendV (m : ℕ) (V : Vec n → ℝ) (z : Vec (n + m)) : ℝ :=
  V (headV n m z) + ‖tailV n m z‖ ^ 2 / 2

/-- The block `(u₁, X₁₁)` of a tangent vector. -/
noncomputable def headTan (ξ : Tan (n + m)) : Tan n :=
  Tan.mk (headV n m ξ.vec) (ξ.mat.submatrix (Fin.castAdd m) (Fin.castAdd m))

/-- `‖u₂‖² + ½ ‖X₂₂‖²_F + ‖X₁₂‖²_F`. -/
noncomputable def addedSq (ξ : Tan (n + m)) : ℝ :=
  ‖tailV n m ξ.vec‖ ^ 2 + frobSq (ξ.mat.submatrix (Fin.natAdd n) (Fin.natAdd n)) / 2 +
    ∑ i, ∑ j, ξ.mat (Fin.castAdd m i) (Fin.natAdd n j) ^ 2

/-! ### The conclusions -/

/-- `τ = L_K + √(d L_K)` with `L_K = log (eK)`. -/
noncomputable def dimScale (K : ℝ) (d : ℕ) : ℝ :=
  Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K))

variable {d : ℕ}

/-- The conclusions of Theorem 6.5 (i). -/
structure DimensionRates (c K : ℝ) (V : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  curvature : UniformCurvature V
  optimal : IsOptimal V (0, 1)
  kappa_le : kappaRel V 1 ≤ K
  gamma : Comparable c (gammaStar V)⁻¹ (dimScale K d)
  lambda : Comparable c (lambdaStar V) (dimScale K d)
  log_kappa : Comparable c (logKappa V) (Real.log (Real.exp 1 * K))

/-- The conclusions of Theorem 6.5 (ii). -/
structure ConditioningRates (c K : ℝ) (V : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  curvature : UniformCurvature V
  optimal : IsOptimal V (0, 1)
  kappa_le : kappaRel V 1 ≤ K
  gamma : Comparable c (gammaStar V)⁻¹ √(kappaRel V 1)
  lambda : Comparable c (lambdaStar V) √(kappaRel V 1)
  beta : Comparable c (betaRel V 1) √(kappaRel V 1)
  kappa_aff : Comparable c (kappaRel V 1) (kappaAff V ^ 2)
  kappa : Comparable c (kappaRel V 1) K

/-- The conclusions of Corollary 6.6 and Remark 6.7 at scale `T`: `SharpCounts` for both updates, a
step attaining the infimum of the spectral radius, the iteration count of every such step, and the
optimal Riemannian step `2 / (Λ_⋆ + γ_⋆)`. -/
structure SharpSteps (c : ℝ) (V : Vec d → ℝ) (T : ℝ) : Prop where
  counts : ∀ u : Update, SharpCounts c u V T
  attained : ∀ u : Update, ∃ s : ℝ, 0 < s ∧ specRad (linUpdate u V s) < 1 ∧
    specRad (linUpdate u V s) = bestRate u V
  best : ∀ (u : Update) (s : ℝ), 0 < s → specRad (linUpdate u V s) = bestRate u V →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ N : ℕ, c * (T ^ 2 * Real.log (1 / ε)) ≤ N →
      ∀ ξ, updateNorm u s ((linUpdate u V s ^ N) ξ) ≤ ε * updateNorm u s ξ
  riemannian : specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V))) =
      bestRate .riemannian V ∧
    1 - bestRate .riemannian V = 2 * gammaStar V / (lambdaStar V + gammaStar V)

/-! ### The extension adds unit eigenvalues -/

namespace SharpRatesAux

theorem extendV_eq (V : Vec n → ℝ) : extendV m V = SharpExtendAux.ext m V := by
  ext z
  rw [extendV, SharpExtendAux.ext, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  rfl

/-- `(θ₁, θ₂) ↦ θ`. -/
noncomputable def glue (p : Vec n × Vec m) : Vec (n + m) := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)

@[simp] theorem glue_castAdd (p : Vec n × Vec m) (i) : glue p (Fin.castAdd m i) = p.1 i := by simp [glue]
@[simp] theorem glue_natAdd (p : Vec n × Vec m) (j) : glue p (Fin.natAdd n j) = p.2 j := by simp [glue]

theorem glue_continuous : Continuous (glue : Vec n × Vec m → Vec (n + m)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> fun_prop

theorem inner_glue (p : Vec n × Vec m) (t : Vec (n + m)) :
    inner ℝ (glue p) t = inner ℝ p.1 (headV n m t) + inner ℝ p.2 (tailV n m t) := by
  simp [PiLp.inner_apply, Fin.sum_univ_add, headV, tailV]

/-- The two blocks of a standard Gaussian are independent standard Gaussians. -/
theorem glue_law : ((stdG n).prod (stdG m)).map glue = stdG (n + m) := by
  have hg := (glue_continuous (n := n) (m := m)).measurable
  have : IsProbabilityMeasure (((stdG n).prod (stdG m)).map glue) :=
    Measure.isProbabilityMeasure_map hg.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop)]
  have h1 : ∀ p : Vec n × Vec m, Complex.exp ((inner ℝ (glue p) t : ℝ) * Complex.I) =
      Complex.exp ((inner ℝ p.1 (headV n m t) : ℝ) * Complex.I) *
        Complex.exp ((inner ℝ p.2 (tailV n m t) : ℝ) * Complex.I) := fun p => by
    rw [← Complex.exp_add, inner_glue]; push_cast; ring_nf
  simp_rw [h1]
  rw [integral_prod_mul (fun x : Vec n => Complex.exp ((inner ℝ x (headV n m t) : ℝ) * Complex.I))
    (fun y : Vec m => Complex.exp ((inner ℝ y (tailV n m t) : ℝ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have h2 : ‖t‖ ^ 2 = ‖headV n m t‖ ^ 2 + ‖tailV n m t‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]; rfl
  congr 1
  have h3 : (‖t‖ : ℂ) ^ 2 = (‖headV n m t‖ : ℂ) ^ 2 + (‖tailV n m t‖ : ℂ) ^ 2 := by exact_mod_cast h2
  rw [h3]; ring

theorem integral_glue {f : Vec (n + m) → ℝ} (hf : Integrable f (stdG (n + m))) :
    ∫ z, f z ∂stdG (n + m) = ∫ x, ∫ y, f (glue (x, y)) ∂stdG m ∂stdG n := by
  have hg := (glue_continuous (n := n) (m := m)).measurable.aemeasurable (μ := (stdG n).prod (stdG m))
  rw [← glue_law] at hf ⊢
  rw [integral_map hg hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_aemeasurable hg)

/-- `E[(a + ⟨b, Y⟩) (a' + ⟨b', Y⟩)] = a a' + ⟨b, b'⟩`. -/
theorem integral_affine_mul {d : ℕ} (a a' : ℝ) (b b' : Fin d → ℝ) :
    Integrable (fun y : Vec d => (a + ∑ j, b j * y j) * (a' + ∑ j, b' j * y j)) (stdG d) ∧
    ∫ y : Vec d, (a + ∑ j, b j * y j) * (a' + ∑ j, b' j * y j) ∂stdG d = a * a' + ∑ j, b j * b' j := by
  have e (y : Vec d) : (a + ∑ j, b j * y j) * (a' + ∑ j, b' j * y j) =
      (a * a' + ∑ j, (a * b' j + a' * b j) * y j) + ∑ j, ∑ k, b j * b' k * (y j * y k) := by
    have h1 : (∑ j, b j * y j) * (∑ j, b' j * y j) = ∑ j, ∑ k, b j * b' k * (y j * y k) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ j, (a * b' j + a' * b j) * y j = a * ∑ j, b' j * y j + a' * ∑ j, b j * y j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← h1, h2]; ring
  have i1 (j : Fin d) : Integrable (fun y : Vec d => (a * b' j + a' * b j) * y j) (stdG d) :=
    (integrable_entry j).const_mul _
  have i2 (j k : Fin d) : Integrable (fun y : Vec d => b j * b' k * (y j * y k)) (stdG d) :=
    (integrable_entry_mul j k).const_mul _
  have i3 : Integrable (fun y : Vec d => a * a' + ∑ j, (a * b' j + a' * b j) * y j) (stdG d) :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ => i1 j)
  have i4 : Integrable (fun y : Vec d => ∑ j, ∑ k, b j * b' k * (y j * y k)) (stdG d) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k
  simp_rw [e]
  refine ⟨i3.add i4, ?_⟩
  rw [integral_add i3 i4, integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => i1 j),
    integral_finsetSum _ fun j _ => i1 j,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k]
  simp_rw [integral_finsetSum _ fun k _ => i2 _ k, integral_const_mul, integral_entry,
    integral_entry_mul]
  simp

open SharpExtendAux (blk ext_hess ext_normalized ext_isOptimal uniform)

theorem headTan_mat (ξ : Tan (n + m)) :
    (headTan ξ).mat = ξ.mat.submatrix (Fin.castAdd m) (Fin.castAdd m) :=
  Tan.mat_mk (by rw [Matrix.transpose_submatrix, ξ.mat_transpose])

theorem mat_symm {d : ℕ} (ξ : Tan d) (i j) : ξ.mat i j = ξ.mat j i :=
  (congrFun (congrFun ξ.mat_transpose j) i)

theorem norm_split (ξ : Tan (n + m)) : ‖ξ‖ ^ 2 = ‖headTan ξ‖ ^ 2 + addedSq ξ := by
  rw [Tan.norm_sq, Tan.norm_sq, headTan_mat, addedSq, headTan, Tan.vec_mk]
  have h2 : ‖ξ.vec‖ ^ 2 = ‖headV n m ξ.vec‖ ^ 2 + ‖tailV n m ξ.vec‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]; rfl
  have h3 : ∑ i : Fin m, ∑ j : Fin n, ξ.mat (Fin.natAdd n i) (Fin.castAdd m j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin m, ξ.mat (Fin.castAdd m i) (Fin.natAdd n j) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mat_symm]
  simp only [h2, frobSq, Fin.sum_univ_add, Finset.sum_add_distrib, h3, Matrix.submatrix_apply]
  ring

/-- The rank-one expansion of the quadratic form of `blk H 1`. -/
theorem blk_form (H : Mat n) (w : Vec (n + m)) :
    inner ℝ w (act (blk H 1) w) =
      ∑ i, ∑ j, H i j * (w (Fin.castAdd m i) * w (Fin.castAdd m j)) + ∑ k, w (Fin.natAdd n k) ^ 2 := by
  simp only [SharpExtendAux.inner_vec, SharpExtendAux.act_apply, Fin.sum_univ_add,
    SharpExtendAux.blk_cc, SharpExtendAux.blk_cn, SharpExtendAux.blk_nc, SharpExtendAux.blk_nn,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun k _ => by ring)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem form_split {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (ξ : Tan (n + m)) : inner ℝ (Lstar (extendV m V) ξ) ξ =
      inner ℝ (Lstar V (headTan ξ)) (headTan ξ) + addedSq ξ := by
  obtain ⟨α, β, hN⟩ := SharpExtendAux.normalized hV
  obtain ⟨α', β', -, hW⟩ := ext_normalized (m := m) hV
  have hoW := ext_isOptimal (m := m) hV ho
  rw [extendV_eq, Lstar_quadratic (uniform hW) hoW, Lstar_quadratic hV ho, headTan_mat]
  set u₁ := (headTan ξ).vec with hu₁
  set X₁₁ := ξ.mat.submatrix (Fin.castAdd m) (Fin.castAdd m) with hX₁₁
  set w : Vec (n + m) → Vec (n + m) := fun z => (2 : ℝ) • ξ.vec + act ξ.mat z with hw
  set a : Vec n → Vec n := fun x => (2 : ℝ) • u₁ + act X₁₁ x with ha
  have wh (x : Vec n) (y : Vec m) (i : Fin n) : w (glue (x, y)) (Fin.castAdd m i) =
      a x i + ∑ j, ξ.mat (Fin.castAdd m i) (Fin.natAdd n j) * y j := by
    simp [hw, ha, hu₁, headTan, headV, SharpExtendAux.act_apply, Fin.sum_univ_add, hX₁₁, add_assoc]
  have wt (z : Vec (n + m)) (k : Fin m) : w z (Fin.natAdd n k) =
      2 * tailV n m ξ.vec k + ∑ l, ξ.mat (Fin.natAdd n k) l * z l := by
    simp [hw, tailV, SharpExtendAux.act_apply]
  have hF := (LocalSpectralAux.integrable_form hW ((2 : ℝ) • ξ.vec) ((2 : ℝ) • ξ.vec) ξ.mat ξ.mat)
  have iT (k : Fin m) : Integrable (fun z => w z (Fin.natAdd n k) ^ 2) (stdG (n + m)) := by
    simp_rw [wt, sq]; exact (integral_affine_mul _ _ _ _).1
  have iT' : Integrable (fun z => ∑ k, w z (Fin.natAdd n k) ^ 2) (stdG (n + m)) :=
    integrable_finsetSum _ fun k _ => iT k
  -- the added block
  have eT : ∫ z, ∑ k, w z (Fin.natAdd n k) ^ 2 ∂stdG (n + m) =
      4 * ‖tailV n m ξ.vec‖ ^ 2 + ∑ k, ∑ l, ξ.mat (Fin.natAdd n k) l ^ 2 := by
    rw [integral_finsetSum _ fun k _ => iT k, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [wt, sq]
    rw [(integral_affine_mul _ _ _ _).2]; ring
  -- the original block
  have iS : Integrable (fun z => ∑ i, ∑ j, hess V (headV n m z) i j *
      (w z (Fin.castAdd m i) * w z (Fin.castAdd m j))) (stdG (n + m)) := by
    refine (hF.sub iT').congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, ext_hess hV.contDiff, blk_form]
    exact add_sub_cancel_right _ _
  have iH (i j : Fin n) : Integrable (fun x => hess V x i j) (stdG n) :=
    (integrable_const β).mono' (hN.hess_entry_continuous i j).aestronglyMeasurable
      (.of_forall fun z => hN.hess_entry_bound z i j)
  have eH : ∫ z, (∑ i, ∑ j, hess V (headV n m z) i j *
      (w z (Fin.castAdd m i) * w z (Fin.castAdd m j))) ∂stdG (n + m) =
      ∫ x, inner ℝ (a x) (act (hess V x) (a x)) ∂stdG n +
        ∑ i, ∑ j, ξ.mat (Fin.castAdd m i) (Fin.natAdd n j) ^ 2 := by
    rw [integral_glue iS]
    have e1 (x : Vec n) : ∫ y, (∑ i, ∑ j, hess V (headV n m (glue (x, y))) i j *
        (w (glue (x, y)) (Fin.castAdd m i) * w (glue (x, y)) (Fin.castAdd m j))) ∂stdG m =
        inner ℝ (a x) (act (hess V x) (a x)) + ∑ i, ∑ j, hess V x i j *
          ∑ l, ξ.mat (Fin.castAdd m i) (Fin.natAdd n l) * ξ.mat (Fin.castAdd m j) (Fin.natAdd n l) := by
      have hh (y : Vec m) : headV n m (glue (x, y)) = x := by ext i; simp [headV]
      simp_rw [hh, wh]
      refine (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integral_affine_mul _ _ _ _).1.const_mul _).trans ?_
      refine (Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ =>
        (integral_affine_mul _ _ _ _).1.const_mul _)).trans ?_
      simp_rw [integral_const_mul, (integral_affine_mul _ _ _ _).2, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [SharpExtendAux.inner_vec, SharpExtendAux.act_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]
    refine (integral_add (LocalSpectralAux.integrable_form hN _ _ _ _) (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (iH i j).mul_const _)).trans (congrArg (_ + ·) ?_)
    refine (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (iH i j).mul_const _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (integral_finsetSum _ fun j _ => (iH i j).mul_const _).trans ?_
    simp_rw [integral_mul_const, LocalSpectralAux.integral_hess_entry hN ho, Matrix.one_apply]
    simp [sq]
  have e0 : ∫ z, inner ℝ (w z) (act (hess (SharpExtendAux.ext m V) z) (w z)) ∂stdG (n + m) =
      (∫ z, (∑ i, ∑ j, hess V (headV n m z) i j *
        (w z (Fin.castAdd m i) * w z (Fin.castAdd m j))) ∂stdG (n + m)) +
        ∫ z, ∑ k, w z (Fin.natAdd n k) ^ 2 ∂stdG (n + m) := by
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans (integral_add iS iT')
    simp only [ext_hess hV.contDiff, blk_form]; rfl
  rw [e0, eH, eT, addedSq]
  have h3 : ∑ i : Fin m, ∑ j : Fin n, ξ.mat (Fin.natAdd n i) (Fin.castAdd m j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin m, ξ.mat (Fin.castAdd m i) (Fin.natAdd n j) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mat_symm]
  simp only [frobSq, Fin.sum_univ_add, Finset.sum_add_distrib, h3, Matrix.submatrix_apply, hX₁₁]
  ring

end SharpRatesAux

open SharpRatesAux

/-- Appendix D.4, proof of (ii): the quadratic form and the metric of the extended potential split. -/
theorem extend_split {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (ξ : Tan (n + m)) :
    inner ℝ (Lstar (extendV m V) ξ) ξ =
        inner ℝ (Lstar V (headTan ξ)) (headTan ξ) + addedSq ξ ∧
      ‖ξ‖ ^ 2 = ‖headTan ξ‖ ^ 2 + addedSq ξ := by
  exact ⟨form_split hV ho ξ, norm_split ξ⟩

namespace SharpRatesAux

open SharpExtendAux (blk ext_hess ext_normalized ext_isOptimal uniform)

theorem extendV_assumptions {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    UniformCurvature (extendV m V) ∧ IsOptimal (extendV m V) (0, 1) := by
  obtain ⟨_, _, -, hW⟩ := ext_normalized (m := m) hV
  rw [extendV_eq]
  exact ⟨uniform hW, ext_isOptimal hV ho⟩

/-- `headTan` as a linear map. -/
noncomputable def headL (n m : ℕ) : Tan (n + m) →ₗ[ℝ] Tan n where
  toFun := headTan
  map_add' ξ η := Tan.ext rfl (by simp only [headTan_mat, Tan.mat_add]; rfl)
  map_smul' c ξ := Tan.ext rfl (by simp only [headTan_mat, Tan.mat_smul]; rfl)

/-- Extension by zero as a linear map, the adjoint of `headL`. -/
noncomputable def tanL (n m : ℕ) : Tan n →ₗ[ℝ] Tan (n + m) where
  toFun := SharpExtendAux.tan m
  map_add' ξ η := Tan.ext (SharpExtendAux.inj_add _ _) (by
    simp only [SharpExtendAux.tan_mat, Tan.mat_add]; apply SharpExtendAux.ext_blk <;> simp)
  map_smul' c ξ := Tan.ext (SharpExtendAux.inj_smul _ _) (by
    simp only [SharpExtendAux.tan_mat, Tan.mat_smul]; apply SharpExtendAux.ext_blk <;> simp)

theorem headL_tanL (η : Tan n) : headL n m (tanL n m η) = η := by
  refine Tan.ext ?_ ?_
  · ext i; simp [headL, tanL, headTan, headV, SharpExtendAux.tan]
  · change (headTan (SharpExtendAux.tan m η)).mat = _
    rw [headTan_mat, SharpExtendAux.tan_mat]; ext i j; simp

theorem tanL_inner (η : Tan n) (ξ : Tan (n + m)) :
    inner ℝ (tanL n m η) ξ = inner ℝ η (headL n m ξ) := by
  change inner ℝ (SharpExtendAux.tan m η) ξ = inner ℝ η (headTan ξ)
  rw [Tan.inner_def, Tan.inner_def, headTan_mat, SharpExtendAux.tan_mat]
  congr 1
  · simp [SharpExtendAux.tan, headTan, headV, SharpExtendAux.inner_vec, Fin.sum_univ_add]
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_add]

/-- `ℒ_⋆` of the extension is `ℒ_⋆` of the original potential on the block `(u₁, X₁₁)` and the
identity on its complement. -/
theorem Lstar_extend {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (ξ : Tan (n + m)) : Lstar (extendV m V) ξ =
      ξ + tanL n m (Lstar V (headL n m ξ) - headL n m ξ) := by
  obtain ⟨hW, hoW⟩ := extendV_assumptions (m := m) hV ho
  set S : Tan n →ₗ[ℝ] Tan n := (Lstar V : Tan n →ₗ[ℝ] Tan n) - LinearMap.id with hS
  have hSs : S.IsSymmetric := (Lstar_symmetric hV ho).sub LinearMap.IsSymmetric.id
  set D : Tan (n + m) →ₗ[ℝ] Tan (n + m) := (Lstar (extendV m V) : Tan (n + m) →ₗ[ℝ] Tan (n + m)) -
    LinearMap.id - tanL n m ∘ₗ S ∘ₗ headL n m with hD
  have hs : D.IsSymmetric := by
    refine ((Lstar_symmetric hW hoW).sub LinearMap.IsSymmetric.id).sub fun x y => ?_
    simp only [LinearMap.comp_apply]
    rw [tanL_inner, real_inner_comm _ x, tanL_inner, hSs, real_inner_comm]
  have h0 : D = 0 := by
    refine hs.inner_map_self_eq_zero.1 fun ξ => ?_
    obtain ⟨h1, h2⟩ := extend_split (m := m) hV ho ξ
    change inner ℝ (Lstar (extendV m V) ξ - ξ -
      tanL n m (Lstar V (headL n m ξ) - headL n m ξ)) ξ = 0
    rw [inner_sub_left, inner_sub_left, tanL_inner, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, h1, h2]
    change _ - (inner ℝ (Lstar V (headTan ξ)) (headTan ξ) - ‖headTan ξ‖ ^ 2) = 0
    ring
  have h1 : Lstar (extendV m V) ξ - ξ - tanL n m (Lstar V (headL n m ξ) - headL n m ξ) = 0 :=
    LinearMap.congr_fun h0 ξ
  rw [sub_sub, sub_eq_zero] at h1
  exact h1

theorem eig_iff {d : ℕ} {V : Vec d → ℝ} {c : ℝ} :
    Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c ↔ ∃ ξ, ξ ≠ 0 ∧ Lstar V ξ = c • ξ := by
  refine ⟨fun h => ?_, fun ⟨ξ, h0, h⟩ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := h.exists_hasEigenvector
    exact ⟨ξ, hξ.2, hξ.apply_eq_smul⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h, h0⟩

theorem eig_extend_sub {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {c : ℝ}
    (hc : Module.End.HasEigenvalue (Lstar (extendV m V) : Tan (n + m) →ₗ[ℝ] Tan (n + m)) c) :
    Module.End.HasEigenvalue (Lstar V : Tan n →ₗ[ℝ] Tan n) c ∨ c = 1 := by
  obtain ⟨ξ, h0, h⟩ := eig_iff.1 hc
  rw [Lstar_extend hV ho] at h
  by_cases h1 : headL n m ξ = 0
  · right
    rw [h1, map_zero, sub_zero, map_zero, add_zero] at h
    have h2 : (1 - c) • ξ = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    linarith [(smul_eq_zero.1 h2).resolve_right h0]
  · left
    have h2 := congrArg (headL n m) h
    rw [map_add, headL_tanL, map_smul, add_sub_cancel] at h2
    exact eig_iff.2 ⟨_, h1, h2⟩

theorem eig_extend_sup {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {c : ℝ}
    (hc : Module.End.HasEigenvalue (Lstar V : Tan n →ₗ[ℝ] Tan n) c) :
    Module.End.HasEigenvalue (Lstar (extendV m V) : Tan (n + m) →ₗ[ℝ] Tan (n + m)) c := by
  obtain ⟨ξ, h0, h⟩ := eig_iff.1 hc
  refine eig_iff.2 ⟨tanL n m ξ, fun h1 => h0 ?_, ?_⟩
  · rw [← headL_tanL (m := m) ξ, h1, map_zero]
  · rw [Lstar_extend hV ho, headL_tanL, h, ← map_add, add_sub_cancel, map_smul]

theorem eig_extend_one {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (hm : 0 < m) :
    Module.End.HasEigenvalue (Lstar (extendV m V) : Tan (n + m) →ₗ[ℝ] Tan (n + m)) 1 := by
  set ξ : Tan (n + m) := Tan.mk (EuclideanSpace.single (Fin.natAdd n ⟨0, hm⟩) 1) 0 with hξ
  have h1 : headL n m ξ = 0 := by
    refine Tan.ext ?_ ?_
    · ext i; simp [headL, headTan, headV, hξ, Fin.ext_iff]; omega
    · change (headTan ξ).mat = _
      rw [headTan_mat, hξ, Tan.mat_mk Matrix.transpose_zero]; rfl
  refine eig_iff.2 ⟨ξ, fun h => ?_, ?_⟩
  · have := congrArg (fun ζ : Tan (n + m) => ζ.vec (Fin.natAdd n ⟨0, hm⟩)) h
    simp [hξ] at this
  · rw [Lstar_extend hV ho, h1, map_zero, sub_zero, map_zero, add_zero, one_smul]

theorem le_alphaRel {d : ℕ} [NeZero d] {U : Vec d → ℝ} (hU : UniformCurvature U) {a : ℝ}
    (h : ∀ θ, a • (1 : Mat d) ≤ hess U θ) : a ≤ alphaRel U 1 := by
  obtain ⟨h1, -, -⟩ := curvature_rel hU Matrix.PosDef.one
  have hP := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).inv
  exact le_csSup ⟨_, fun c hc => SharpExtendAux.le_of_smul hP ((hc 0).trans (h1 0).2)⟩
    fun θ => by rw [inv_one]; exact h θ

theorem betaRel_le {d : ℕ} [NeZero d] {U : Vec d → ℝ} (hU : UniformCurvature U) {b : ℝ}
    (h : ∀ θ, hess U θ ≤ b • (1 : Mat d)) : betaRel U 1 ≤ b := by
  obtain ⟨h1, -, -⟩ := curvature_rel hU Matrix.PosDef.one
  have hP := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).inv
  exact csInf_le ⟨_, fun c hc => SharpExtendAux.le_of_smul hP ((h1 0).1.trans (hc 0))⟩
    fun θ => by rw [inv_one]; exact h θ

theorem blk_le {A A' : Mat n} {B B' : Mat m} (h : blk A B ≤ blk A' B') : A ≤ A' := by
  rw [Matrix.le_iff, SharpExtendAux.blk_sub] at h
  rw [Matrix.le_iff]
  convert h.submatrix (Fin.castAdd m) using 1
  ext i j; simp

theorem extend_kappaAff [NeZero n] {V : Vec n → ℝ} (hV : UniformCurvature V) :
    kappaAff (extendV m V) ≤ kappaAff V := by
  have : NeZero (n + m) := ⟨by have := NeZero.pos n; omega⟩
  obtain ⟨_, _, -, hN⟩ := ext_normalized (m := m) hV
  have hW := uniform hN
  obtain ⟨P, hP, hPk⟩ := exists_kappaAff hV
  obtain ⟨h1, h2, h3⟩ := curvature_rel hV hP
  have hG : (blk (alphaRel V P • P⁻¹) (1 : Mat m)).PosDef :=
    SharpExtendAux.posDef_blk (hP.inv.smul h2) Matrix.PosDef.one
  rw [extendV_eq]
  refine (kappaAff_le hW hG.inv).trans ?_
  rw [← hPk, ← div_one (kappaRel V P), kappaRel.eq_def V P]
  refine SharpExtendAux.kappaRel_le hW hG.inv one_pos fun z => ?_
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit)]
  refine SharpExtendAux.ext_bounds hV.contDiff le_rfl ((one_le_div h2).2 h3) (fun θ => ?_) z
  rw [one_smul, smul_smul, div_mul_cancel₀ _ h2.ne']
  exact h1 θ

theorem hess_extend {V : Vec n → ℝ} (hV : ContDiff ℝ 2 V) (z : Vec (n + m)) :
    hess (extendV m V) z = blk (hess V (headV n m z)) 1 := by
  rw [extendV_eq]; exact ext_hess hV z

theorem smul_one_blk (c : ℝ) : c • (1 : Mat (n + m)) = blk (c • 1) (c • 1) := by
  rw [← SharpExtendAux.blk_one, SharpExtendAux.blk_smul]

theorem extend_alpha_beta [NeZero n] {V : Vec n → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) :
    alphaRel (extendV m V) 1 = alphaRel V 1 ∧ betaRel (extendV m V) 1 = betaRel V 1 := by
  have : NeZero (n + m) := ⟨by have := NeZero.pos n; omega⟩
  have hW := (extendV_assumptions (m := m) hV ho).1
  have h1 := (curvature_rel hV Matrix.PosDef.one).1
  have h2 := (curvature_rel hW Matrix.PosDef.one).1
  obtain ⟨h3, -, h4, -⟩ := spectral_comparison hV ho
  obtain ⟨-, h5, h6⟩ := gammaStar_le_one hV ho
  simp only [CurvatureBounds, inv_one] at h1 h2
  have h7 (z : Vec (n + m)) := SharpExtendAux.ext_bounds (m := m) hV.contDiff (h3.trans h5)
    (h6.trans h4) h1 z
  rw [SharpExtendAux.blk_one, ← extendV_eq] at h7
  have h8 (θ : Vec n) := h2 (glue (θ, 0))
  have h9 (θ : Vec n) : headV n m (glue (θ, 0)) = θ := by ext i; simp [headV]
  simp only [hess_extend hV.contDiff, h9, smul_one_blk] at h8
  exact ⟨le_antisymm (le_alphaRel hV fun θ => blk_le (h8 θ).1) (le_alphaRel hW fun z => (h7 z).1),
    le_antisymm (betaRel_le hW fun z => (h7 z).2) (betaRel_le hV fun θ => blk_le (h8 θ).2)⟩

end SharpRatesAux

/-- The extension only adds unit eigenvalues. -/
theorem extend_eigenvalues {V : Vec n → ℝ} (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (hm : 0 < m) :
    {c | Module.End.HasEigenvalue (Lstar (extendV m V) : Tan (n + m) →ₗ[ℝ] Tan (n + m)) c} =
      {c | Module.End.HasEigenvalue (Lstar V : Tan n →ₗ[ℝ] Tan n) c} ∪ {1} := by
  ext c
  refine ⟨fun h => eig_extend_sub hV ho h, ?_⟩
  rintro (h | rfl)
  exacts [eig_extend_sup hV ho h, eig_extend_one hV ho hm]

/-- The extension keeps the assumptions, the optimizer, the extreme eigenvalues and the curvature
constants, and `β_⋆ ≤ κ_aff` still holds with the `κ_aff` of `V` as an upper bound. -/
theorem extend_invariants [NeZero n] (m : ℕ) {V : Vec n → ℝ} (hs : ContDiff ℝ ∞ V)
    (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    ContDiff ℝ ∞ (extendV m V) ∧ UniformCurvature (extendV m V) ∧ IsOptimal (extendV m V) (0, 1) ∧
      gammaStar (extendV m V) = gammaStar V ∧ lambdaStar (extendV m V) = lambdaStar V ∧
      alphaRel (extendV m V) 1 = alphaRel V 1 ∧ betaRel (extendV m V) 1 = betaRel V 1 ∧
      kappaRel (extendV m V) 1 = kappaRel V 1 ∧
      betaRel V 1 ≤ kappaAff (extendV m V) ∧ kappaAff (extendV m V) ≤ kappaAff V := by
  have : NeZero (n + m) := ⟨by have := NeZero.pos n; omega⟩
  obtain ⟨hW, hoW⟩ := extendV_assumptions (m := m) hV ho
  obtain ⟨ha, hb⟩ := extend_alpha_beta (m := m) hV ho
  have g := gammaStar_isLeast hV ho
  have g' := gammaStar_isLeast hW hoW
  have l := lambdaStar_isGreatest hV ho
  have l' := lambdaStar_isGreatest hW hoW
  obtain ⟨-, h1, h2⟩ := gammaStar_le_one hV ho
  refine ⟨?_, hW, hoW, le_antisymm (g'.2 (eig_extend_sup hV ho g.1)) ?_, le_antisymm ?_
    (l'.2 (eig_extend_sup hV ho l.1)), ha, hb, by rw [kappaRel, kappaRel, ha, hb], ?_,
    extend_kappaAff hV⟩
  · rw [extendV_eq]; exact SharpExtendAux.ext_contDiff hs
  · rcases eig_extend_sub hV ho g'.1 with h | h
    exacts [g.2 h, h ▸ h1]
  · rcases eig_extend_sub hV ho l'.1 with h | h
    exacts [l.2 h, h ▸ h2]
  · exact hb ▸ (spectral_comparison hW hoW).2.2.2

/-! ### The bump potential -/

namespace SharpRatesAux

open SharpBumpAux (cur mass sep tv)

/-- `∫ φ` before normalization. -/
noncomputable def bumpInt : ℝ := ∫ w, ShellExampleAux.ph w

theorem bumpInt_bounds : 1 ≤ bumpInt ∧ bumpInt ≤ 2 := by
  have hs : ∀ u ∉ Set.Icc (-1 : ℝ) 1, ShellExampleAux.ph u = 0 := fun u hu =>
    ShellExampleAux.ph_zero (by
      by_contra h
      exact hu (abs_le.1 (not_le.1 h).le))
  have hi : Integrable ShellExampleAux.ph :=
    ShellExampleAux.ph_contDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc hs)
  constructor
  · have h1 := setIntegral_ge_of_const_le (μ := volume) (f := ShellExampleAux.ph) (c := 1)
      (measurableSet_Icc (a := -1 / 2) (b := 1 / 2)) (by simp)
      (fun x hx => (ShellExampleAux.ph_one (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)).ge) hi.integrableOn
    rw [Real.volume_real_Icc_of_le (by norm_num)] at h1
    have h2 := setIntegral_le_integral (s := Set.Icc (-1 / 2 : ℝ) (1 / 2)) hi
      (.of_forall ShellExampleAux.ph_nonneg)
    rw [bumpInt]
    norm_num at h1
    linarith
  · rw [bumpInt, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    have h1 := setIntegral_mono_on hi.integrableOn (integrableOn_const (C := (1 : ℝ)) (by simp))
      (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) fun x _ => ShellExampleAux.ph_le_one x
    refine h1.trans ?_
    simp; norm_num

theorem bump_mean (b : ℝ) :
    ∫ x, shellBump (b * (x - b)) ∂gaussianReal 0 1 = mass b / bumpInt := by
  rw [mass, ← integral_div]; rfl

theorem bumpCurv_eq (b : ℝ) : bumpCurv b = cur b := by
  ext t
  have h := bumpInt_bounds.1
  rw [bumpCurv, bump_mean, cur, mul_div_assoc]
  change _ + _ * (SharpBumpAux.bump b t / bumpInt / (mass b / bumpInt)) = _
  rw [div_div_div_cancel_right₀ (by linarith)]

theorem bumpV_eq (b : ℝ) : bumpV b = sep 1 (bumpPot b) := by
  ext θ; simp [bumpV, sep]

theorem prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, f s) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem smooth_prim {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ x, HasDerivAt F (f x) x) :
    ContDiff ℝ ∞ F :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt,
    by rwa [show deriv F = f from funext fun x => (hF x).deriv]⟩

theorem bumpSlope_deriv (b t : ℝ) : HasDerivAt (bumpSlope b) (cur b t) t := by
  have h := (prim (SharpBumpAux.cur_contDiff b).continuous t).sub_const
    (∫ x, (∫ s in (0 : ℝ)..x, cur b s) ∂gaussianReal 0 1)
  unfold bumpSlope
  rwa [bumpCurv_eq]

theorem bumpPot_deriv (b t : ℝ) : HasDerivAt (bumpPot b) (bumpSlope b t) t :=
  prim (smooth_prim (SharpBumpAux.cur_contDiff b) (bumpSlope_deriv b)).continuous t

theorem bumpSlope_mean (b : ℝ) : ∫ t, bumpSlope b t ∂gaussianReal 0 1 = 0 := by
  unfold bumpSlope
  by_cases h : Integrable (fun t => ∫ s in (0 : ℝ)..t, bumpCurv b s) (gaussianReal 0 1)
  · rw [integral_sub h (integrable_const _)]; simp
  · simp only [integral_undef h, sub_zero]

theorem cur_norm (b t : ℝ) : ‖cur b t‖ ≤ |(b ^ 2)⁻¹| + |1 - (b ^ 2)⁻¹| * (1 / |mass b|) := by
  rw [Real.norm_eq_abs, cur]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_nonneg (SharpBumpAux.bump_nonneg b t)]
  gcongr; exact SharpBumpAux.bump_le_one b t

theorem bumpSlope_integrable (b : ℝ) : Integrable (bumpSlope b) (gaussianReal 0 1) := by
  have h1 : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine ((h1.norm.const_mul (|(b ^ 2)⁻¹| + |1 - (b ^ 2)⁻¹| * (1 / |mass b|))).add
    (integrable_const ‖bumpSlope b 0‖)).mono' (continuous_iff_continuousAt.2 fun t =>
      (bumpSlope_deriv b t).continuousAt).aestronglyMeasurable (.of_forall fun t => ?_)
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (bumpSlope_deriv b x).hasDerivWithinAt) (fun x _ => cur_norm b x)
    (Set.mem_univ 0) (Set.mem_univ t)
  rw [sub_zero] at h2
  have h3 := norm_le_norm_add_norm_sub' (bumpSlope b t) (bumpSlope b 0)
  simp only [Pi.add_apply]
  linarith

theorem cur_le (b : ℝ) (hb : 2 ≤ b) (t : ℝ) : cur b t ≤ cur b b := by
  have h1 := SharpBumpAux.mass_pos (by linarith : 1 ≤ b)
  have h2 : 0 ≤ 1 - (b ^ 2)⁻¹ := by linarith [SharpBumpAux.inv_sq_le hb]
  have h3 : SharpBumpAux.bump b t ≤ SharpBumpAux.bump b b := by
    rw [SharpBumpAux.bump_eq_one (t := b) (by simp)]; exact SharpBumpAux.bump_le_one _ _
  unfold cur; gcongr

/-- Everything about the bump that does not involve estimates. -/
theorem bump_facts {b : ℝ} (hb : 2 ≤ b) :
    ContDiff ℝ ∞ (bumpV b) ∧ UniformCurvature (bumpV b) ∧ IsOptimal (bumpV b) (0, 1) ∧
      alphaRel (bumpV b) 1 = (b ^ 2)⁻¹ ∧ betaRel (bumpV b) 1 = cur b b := by
  have hb1 : 1 ≤ b := by linarith
  have hα : 0 < (b ^ 2)⁻¹ := by positivity
  have hi := SharpBumpAux.inv_sq_le hb
  have hwc := SharpBumpAux.cur_contDiff b
  have hv1 := bumpPot_deriv b
  have hv2 := bumpSlope_deriv b
  have hv : ContDiff ℝ ∞ (bumpPot b) := smooth_prim (smooth_prim hwc hv2) hv1
  have hH (θ : Vec 1) := SharpBumpAux.sep_hess (d := 1) hv1 hv2 θ
  have hlo (t : ℝ) := (SharpBumpAux.cur_bounds hb t).1
  have hN : Normalized (sep 1 (bumpPot b)) (b ^ 2)⁻¹ (cur b b) := by
    refine ⟨by exact_mod_cast contDiff_infty.1 (SharpBumpAux.sep_contDiff hv) 2, hα, hlo b,
      fun θ => ?_⟩
    rw [hH, SharpBumpAux.smul_one_le_diagonal, SharpBumpAux.diagonal_le_smul_one]
    exact ⟨fun i => hlo _, fun i => cur_le b hb _⟩
  have hU := SharpExtendAux.uniform hN
  have ho : IsOptimal (sep 1 (bumpPot b)) (0, 1) := SharpBumpAux.isOptimal_zero_one hN (by linarith)
    (SharpBumpAux.sep_score hv1 hv2 (bumpSlope_mean b))
    (SharpBumpAux.sep_meanHess hv1 hv2 hwc.continuous (SharpBumpAux.cur_mean hb1))
  rw [bumpV_eq]
  have h1 := (curvature_rel hU Matrix.PosDef.one).1
  simp only [CurvatureBounds, inv_one, hH] at h1
  refine ⟨SharpBumpAux.sep_contDiff hv, hU, ho, le_antisymm ?_ (le_alphaRel hU fun θ => (hN.bounds θ).1),
    le_antisymm (betaRel_le hU fun θ => (hN.bounds θ).2) ?_⟩
  · have h2 := SharpBumpAux.smul_one_le_diagonal.1 (h1 (EuclideanSpace.single 0 (b + 1))).1 0
    have h3 : cur b (b + 1) = (b ^ 2)⁻¹ := by
      rw [cur, SharpBumpAux.bump_eq_zero (by rw [add_sub_cancel_left, mul_one]; exact hb1.trans (le_abs_self b))]
      simp
    simpa [h3] using h2
  · simpa using SharpBumpAux.diagonal_le_smul_one.1 (h1 (EuclideanSpace.single 0 b)).2 0

theorem mass_upper {b : ℝ} (hb : 1 ≤ b) : mass b ≤ 6 * (b⁻¹ * Real.exp (-(b ^ 2 / 2))) := by
  have hb0 : 0 < b := by linarith
  have hms : MeasurableSet (Set.Icc (b - 1 / b) (b + 1 / b)) := measurableSet_Icc
  have h1 : mass b ≤ (gaussianReal 0 1).real (Set.Icc (b - 1 / b) (b + 1 / b)) := by
    rw [← integral_indicator_one hms]
    refine integral_mono (SharpBumpAux.bump_integrable b) ((integrable_const (1 : ℝ)).indicator hms)
      fun x => ?_
    by_cases h : x ∈ Set.Icc (b - 1 / b) (b + 1 / b)
    · rw [Set.indicator_of_mem h]; exact SharpBumpAux.bump_le_one b x
    · rw [Set.indicator_of_notMem h, SharpBumpAux.bump_eq_zero]
      by_contra h2
      obtain ⟨h3, h4⟩ := abs_lt.1 (not_le.1 h2)
      refine h ⟨?_, ?_⟩
      · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hb0]; linarith
      · rw [← sub_le_iff_le_add', le_div_iff₀ hb0]; linarith
  refine h1.trans ?_
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg hms fun x _ => gaussianPDFReal_nonneg _ _ _)]
  have h2 := setIntegral_mono_on (μ := volume) (f := gaussianPDFReal 0 1)
    (g := fun _ => 3 * Real.exp (-(b ^ 2 / 2))) (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (by simp)) hms (fun x h => ?_)
  · refine h2.trans (le_of_eq ?_)
    have h3 : 0 < 1 / b := by positivity
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    field_simp; ring
  · rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h3 : (√(2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
    have h4 : b ^ 2 - 2 ≤ x ^ 2 := by
      have h5 : 0 ≤ b - 1 / b := by rw [sub_nonneg, div_le_iff₀ hb0]; nlinarith
      have h6 : (b - 1 / b) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h5 h.1 2
      have h7 : (b - 1 / b) ^ 2 = b ^ 2 - 2 + (1 / b) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (1 / b)]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * Real.exp (1 + -(b ^ 2 / 2)) := by
          gcongr; linarith
      _ = Real.exp 1 * Real.exp (-(b ^ 2 / 2)) := by rw [one_mul, Real.exp_add]
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]

/-- `κ_⋆ = 1 + (b² - 1) / E[φ(b (T - b))]`, with `φ(0) = 1`. -/
theorem bump_kappa {b : ℝ} (hb : 2 ≤ b) : kappaRel (bumpV b) 1 = 1 + (b ^ 2 - 1) / mass b := by
  obtain ⟨-, -, -, h1, h2⟩ := bump_facts hb
  have hm := SharpBumpAux.mass_pos (by linarith : 1 ≤ b)
  rw [kappaRel, h1, h2, cur, SharpBumpAux.bump_eq_one (by simp)]
  have : b ≠ 0 := by linarith
  field_simp

theorem bump_core :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ b : ℝ, 2 ≤ b →
      Comparable c (∫ x, shellBump (b * (x - b)) ∂gaussianReal 0 1)
        (b⁻¹ * Real.exp (-(b ^ 2 / 2))) ∧
      Comparable c (kappaRel (bumpV b) 1) (b ^ 3 * Real.exp (b ^ 2 / 2)) ∧
      Comparable c (gammaStar (bumpV b))⁻¹ (b ^ 2) ∧
      Comparable c (lambdaStar (bumpV b)) (b ^ 2) := by
  obtain ⟨c₁, hc₁, hs⟩ := local_spectral_bounds
  have hc₀ := SharpBumpAux.c₀_pos
  set c₀ := SharpBumpAux.c₀
  set A := 1 + 1 / c₀ with hA
  have hA1 : 1 ≤ A := by have : 0 < 1 / c₀ := by positivity
                         linarith
  have hB : 0 ≤ 2 * c₁ * (1 + A + 4) := by positivity
  refine ⟨16 + 2 * A + 2 * c₁ * (1 + A + 4), by linarith, fun b hb => ?_⟩
  set c := 16 + 2 * A + 2 * c₁ * (1 + A + 4) with hc
  have hb0 : 0 < b := by linarith
  have hb4 : 4 ≤ b ^ 2 := by nlinarith
  have hm := SharpBumpAux.mass_pos (by linarith : 1 ≤ b)
  have hm1 := SharpBumpAux.mass_lower (by linarith : 1 ≤ b)
  have hm2 := mass_upper (by linarith : 1 ≤ b)
  obtain ⟨hI1, hI2⟩ := bumpInt_bounds
  obtain ⟨-, hV, ho, -, -⟩ := bump_facts hb
  have hE := Real.exp_pos (-(b ^ 2 / 2))
  have hE' := Real.exp_pos (b ^ 2 / 2)
  have hEE : Real.exp (b ^ 2 / 2) * Real.exp (-(b ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc0 : 0 < c := by linarith
  -- the condition number
  have k1 : b ^ 3 * Real.exp (b ^ 2 / 2) / 8 ≤ (b ^ 2 - 1) / mass b := by
    rw [div_le_div_iff₀ (by norm_num) hm]
    calc b ^ 3 * Real.exp (b ^ 2 / 2) * mass b
        ≤ b ^ 3 * Real.exp (b ^ 2 / 2) * (6 * (b⁻¹ * Real.exp (-(b ^ 2 / 2)))) := by gcongr
      _ = 6 * b ^ 2 * (Real.exp (b ^ 2 / 2) * Real.exp (-(b ^ 2 / 2))) := by field_simp
      _ ≤ (b ^ 2 - 1) * 8 := by rw [hEE]; linarith
  have k2 : (b ^ 2 - 1) / mass b ≤ 1 / c₀ * (b ^ 3 * Real.exp (b ^ 2 / 2)) := by
    rw [div_le_iff₀ hm]
    calc b ^ 2 - 1 ≤ b ^ 2 := by linarith
      _ = 1 / c₀ * (b ^ 3 * Real.exp (b ^ 2 / 2)) * (c₀ * Real.exp (-(b ^ 2 / 2)) / b) := by
        have : 1 / c₀ * (b ^ 3 * Real.exp (b ^ 2 / 2)) * (c₀ * Real.exp (-(b ^ 2 / 2)) / b) =
          b ^ 2 * (Real.exp (b ^ 2 / 2) * Real.exp (-(b ^ 2 / 2))) := by field_simp
        rw [this, hEE, mul_one]
      _ ≤ _ := by gcongr
  have k3 : 1 ≤ b ^ 3 * Real.exp (b ^ 2 / 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (Real.one_le_exp (by positivity))
  have k4 : kappaRel (bumpV b) 1 ≤ A * (b ^ 3 * Real.exp (b ^ 2 / 2)) := by
    rw [bump_kappa hb, hA, add_mul, one_mul]; linarith
  -- the logarithm of the condition number
  have hk := LocalSharpAux.one_le_kappa hV
  have hL1 : 1 ≤ logKappa (bumpV b) := by
    rw [logKappa, LocalSharpAux.log_exp_mul (by linarith)]; linarith [Real.log_nonneg hk]
  have hL : logKappa (bumpV b) ≤ (1 + A + 4) * b ^ 2 := by
    rw [logKappa, LocalSharpAux.log_exp_mul (by linarith)]
    have h1 := Real.log_le_log (by linarith) k4
    rw [Real.log_mul (by linarith) (by positivity), Real.log_mul (by positivity) hE'.ne',
      Real.log_exp, Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < A)
    have h3 := Real.log_le_sub_one_of_pos hb0
    push_cast at h1
    nlinarith
  have hsq : √(((1 : ℕ) : ℝ) * logKappa (bumpV b)) ≤ logKappa (bumpV b) := by
    rw [Nat.cast_one, one_mul]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hup {x : ℝ} (hx : x ≤ c₁ * (logKappa (bumpV b) + √(((1 : ℕ) : ℝ) * logKappa (bumpV b)))) :
      x ≤ c * b ^ 2 := by
    have h1 : c₁ * (logKappa (bumpV b) + √(((1 : ℕ) : ℝ) * logKappa (bumpV b))) ≤
        c₁ * (2 * ((1 + A + 4) * b ^ 2)) := by gcongr; linarith
    have h2 : 0 ≤ (16 + 2 * A) * b ^ 2 := by positivity
    rw [hc]; linarith
  obtain ⟨s1, s2⟩ := hs 1 (bumpV b) hV ho
  have s1 := hup (s1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le))
  have s2 := hup (s2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le))
  have hγ := (gammaStar_le_one hV ho).1
  -- the two test directions
  have hq {x : ℝ} : inner ℝ (Lstar (bumpV b) (tv x)) (tv x) =
      (∫ z : Vec 1, (2 * x + z 0) ^ 2 * cur b (z 0) ∂stdG 1) / 4 + 1 / 4 := by
    rw [bumpV_eq] at hV ho ⊢
    exact SharpBumpAux.tv_quadratic (bumpPot_deriv b) (bumpSlope_deriv b) hV ho x
  have g1 : gammaStar (bumpV b) * b ^ 2 ≤ 4 := by
    have h1 := (Lstar_rayleigh hV ho (tv (-b / 2))).1
    rw [hq, SharpBumpAux.tv_norm] at h1
    nlinarith [SharpBumpAux.moment_upper hb]
  have g2 : b ^ 2 / 16 ≤ lambdaStar (bumpV b) := by
    have h1 := (Lstar_rayleigh hV ho (tv 0)).2
    rw [hq, SharpBumpAux.tv_norm] at h1
    linarith [SharpBumpAux.moment_lower hb]
  have hdiv {x : ℝ} (hx : 0 ≤ x) : x / c ≤ x / 16 :=
    div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨(hdiv (by positivity)).trans ?_, s1⟩, (hdiv (by positivity)).trans g2, s2⟩
  · rw [bump_mean, div_le_div_iff₀ hc0 (by linarith)]
    have h1 : b⁻¹ * Real.exp (-(b ^ 2 / 2)) ≤ 1 / c₀ * mass b := by
      calc _ = 1 / c₀ * (c₀ * Real.exp (-(b ^ 2 / 2)) / b) := by field_simp
        _ ≤ _ := by gcongr
    calc b⁻¹ * Real.exp (-(b ^ 2 / 2)) * bumpInt ≤ 1 / c₀ * mass b * 2 := by gcongr
      _ ≤ mass b * c := by nlinarith
  · rw [bump_mean]
    refine (div_le_self hm.le hI1).trans (hm2.trans ?_)
    gcongr; linarith
  · refine (hdiv (by linarith)).trans ?_
    rw [bump_kappa hb]; linarith
  · refine k4.trans ?_
    gcongr; linarith
  · rw [le_inv_comm₀ (by positivity) hγ, inv_div, le_div_iff₀ (by positivity)]; linarith

theorem bump_integrable (b a : ℝ) :
    Integrable (fun t => (t - a) ^ 2 * cur b t) (gaussianReal 0 1) := by
  have h1 : Integrable (fun t : ℝ => (t - a) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const a)).integrable_sq
  exact h1.mul_bdd (SharpBumpAux.cur_contDiff b).continuous.aestronglyMeasurable
    (.of_forall (cur_norm b))

end SharpRatesAux

/-- `v'' = bumpCurv b`, `E[v'(T)] = 0` (with `v'(T)` integrable) and `E[v''(T)] = 1`. -/
theorem bump_construction {b : ℝ} (hb : 1 ≤ b) :
    (∀ t, HasDerivAt (bumpPot b) (bumpSlope b t) t) ∧
      (∀ t, HasDerivAt (bumpSlope b) (bumpCurv b t) t) ∧
      Integrable (bumpSlope b) (gaussianReal 0 1) ∧
      ∫ t, bumpSlope b t ∂gaussianReal 0 1 = 0 ∧ ∫ t, bumpCurv b t ∂gaussianReal 0 1 = 1 := by
  rw [bumpCurv_eq]
  exact ⟨bumpPot_deriv b, bumpSlope_deriv b, bumpSlope_integrable b, bumpSlope_mean b, SharpBumpAux.cur_mean hb⟩

/-- The bump potential satisfies the standing assumptions, `a⋆ = (0, 1)`, `α_⋆ = b⁻²`, and `β_⋆` is
the curvature at the centre `t = b` of the bump. -/
theorem bump_potential {b : ℝ} (hb : 2 ≤ b) :
    ContDiff ℝ ∞ (bumpV b) ∧ UniformCurvature (bumpV b) ∧ IsOptimal (bumpV b) (0, 1) ∧
      alphaRel (bumpV b) 1 = (b ^ 2)⁻¹ ∧ betaRel (bumpV b) 1 = bumpCurv b b := by
  rw [bumpCurv_eq]
  exact bump_facts hb

/-- Appendix D.4, proof of (i): the estimates on `E[φ(b (T - b))]`, `κ_⋆`, `γ_⋆`, `Λ_⋆`. -/
theorem bump_estimates :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ b : ℝ, 2 ≤ b →
      Comparable c (∫ x, shellBump (b * (x - b)) ∂gaussianReal 0 1)
        (b⁻¹ * Real.exp (-(b ^ 2 / 2))) ∧
      Comparable c (kappaRel (bumpV b) 1) (b ^ 3 * Real.exp (b ^ 2 / 2)) ∧
      Comparable c (gammaStar (bumpV b))⁻¹ (b ^ 2) ∧
      Comparable c (lambdaStar (bumpV b)) (b ^ 2) := by
  exact bump_core

/-- Appendix D.4, proof of (i): the two Rayleigh quotients of the bump. -/
theorem bump_quotients {b : ℝ} (hb : 2 ≤ b) :
    let ξ : Tan 1 := Tan.mk (EuclideanSpace.single 0 (-b / 2)) 1
    let η : Tan 1 := Tan.mk 0 1
    inner ℝ (Lstar (bumpV b) ξ) ξ = (∫ t, (t - b) ^ 2 * bumpCurv b t ∂gaussianReal 0 1) / 4 + 1 / 4 ∧
      inner ℝ (Lstar (bumpV b) ξ) ξ ≤ 1 ∧ ‖ξ‖ ^ 2 = b ^ 2 / 4 + 1 / 2 ∧
      inner ℝ (Lstar (bumpV b) η) η / ‖η‖ ^ 2 =
        (1 + ∫ t, t ^ 2 * bumpCurv b t ∂gaussianReal 0 1) / 2 ∧
      Comparable 16 (inner ℝ (Lstar (bumpV b) η) η / ‖η‖ ^ 2) (b ^ 2) := by
  intro ξ η
  have e1 : ξ = SharpBumpAux.tv (-b / 2) := rfl
  have e2 : η = SharpBumpAux.tv 0 := Tan.ext (by ext i; simp [η, SharpBumpAux.tv]) rfl
  obtain ⟨-, hV, ho, -, -⟩ := bump_facts hb
  have hc := (SharpBumpAux.cur_contDiff b).continuous
  have hq (x : ℝ) : inner ℝ (Lstar (bumpV b) (SharpBumpAux.tv x)) (SharpBumpAux.tv x) =
      (∫ t, (t - -(2 * x)) ^ 2 * SharpBumpAux.cur b t ∂gaussianReal 0 1) / 4 + 1 / 4 := by
    have h := SharpBumpAux.integral_coord (d := 1) (fun t => (t - -(2 * x)) ^ 2 * SharpBumpAux.cur b t)
      (by fun_prop) 0
    rw [bumpV_eq] at hV ho ⊢
    rw [SharpBumpAux.tv_quadratic (bumpPot_deriv b) (bumpSlope_deriv b) hV ho x, ← h]
    simp only [sub_neg_eq_add, add_comm]
  have m1 : ∫ t, (t - b) ^ 2 * SharpBumpAux.cur b t ∂gaussianReal 0 1 ≤ 3 := by
    have h := SharpBumpAux.integral_coord (d := 1) (fun t => (2 * (-b / 2) + t) ^ 2 * SharpBumpAux.cur b t)
      (by fun_prop) 0
    have h' := SharpBumpAux.moment_upper hb
    rw [h] at h'
    refine le_trans (le_of_eq ?_) h'
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only; ring
  have m2 : 3 * b ^ 2 / 16 ≤ ∫ t, t ^ 2 * SharpBumpAux.cur b t ∂gaussianReal 0 1 := by
    have h := SharpBumpAux.integral_coord (d := 1) (fun t => (2 * 0 + t) ^ 2 * SharpBumpAux.cur b t)
      (by fun_prop) 0
    have h' := SharpBumpAux.moment_lower hb
    rw [h] at h'
    simpa using h'
  have m3 : ∫ t, t ^ 2 * SharpBumpAux.cur b t ∂gaussianReal 0 1 ≤ 6 + 2 * b ^ 2 := by
    have i1 := bump_integrable b b
    have i2 := bump_integrable b 0
    have i3 : Integrable (SharpBumpAux.cur b) (gaussianReal 0 1) := by
      by_contra h
      have := SharpBumpAux.cur_mean (by linarith : 1 ≤ b)
      rw [integral_undef h] at this
      exact zero_ne_one this
    have h := integral_mono i2 ((i1.const_mul 2).add (i3.const_mul (2 * b ^ 2))) fun t => ?_
    · simp only [Pi.add_apply] at h
      rw [integral_add (i1.const_mul 2) (i3.const_mul _), integral_const_mul, integral_const_mul,
        SharpBumpAux.cur_mean (by linarith)] at h
      simp only [sub_zero] at h
      linarith
    · have h0 : 0 ≤ SharpBumpAux.cur b t := le_trans (by positivity) (SharpBumpAux.cur_bounds hb t).1
      simp only [Pi.add_apply, sub_zero]
      nlinarith [mul_nonneg (sq_nonneg (t - 2 * b)) h0]
  have q1 : inner ℝ (Lstar (bumpV b) ξ) ξ =
      (∫ t, (t - b) ^ 2 * bumpCurv b t ∂gaussianReal 0 1) / 4 + 1 / 4 := by
    rw [e1, hq, bumpCurv_eq, show -(2 * (-b / 2)) = b by ring]
  have q2 : inner ℝ (Lstar (bumpV b) η) η / ‖η‖ ^ 2 =
      (1 + ∫ t, t ^ 2 * bumpCurv b t ∂gaussianReal 0 1) / 2 := by
    rw [e2, hq, SharpBumpAux.tv_norm, bumpCurv_eq]
    simp only [mul_zero, neg_zero, sub_zero]
    ring
  refine ⟨q1, ?_, ?_, q2, ?_⟩
  · rw [q1, bumpCurv_eq]; linarith
  · rw [e1, SharpBumpAux.tv_norm]; ring
  · rw [q2, bumpCurv_eq]
    constructor
    · linarith
    · nlinarith

/-! ### Theorem 6.5 -/

namespace SharpRatesAux

theorem comp_mono {c c' x y : ℝ} (h : Comparable c x y) (hc : 0 < c) (hcc : c ≤ c') (hy : 0 ≤ y) :
    Comparable c' x y :=
  ⟨(div_le_div_of_nonneg_left hy hc hcc).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right hcc hy)⟩

theorem comp_low {c x y : ℝ} (h : Comparable c x y) (hc : 0 < c) : y ≤ c * x := by
  have := h.1
  rwa [div_le_iff₀ hc, mul_comm] at this

theorem comp_of {c x y : ℝ} (hc : 0 < c) (h1 : y ≤ c * x) (h2 : x ≤ c * y) : Comparable c x y :=
  ⟨by rw [div_le_iff₀ hc]; linarith, h2⟩

theorem logK_pos {K : ℝ} (hK : 1 ≤ K) : 1 ≤ Real.log (Real.exp 1 * K) := by
  rw [LocalSharpAux.log_exp_mul (by linarith)]; linarith [Real.log_nonneg hK]

theorem dimScale_pos {K : ℝ} (hK : 1 ≤ K) (d : ℕ) : 1 ≤ dimScale K d :=
  (logK_pos hK).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem _root_.FisherRaoGVI.DimensionRates.mono {c c' K : ℝ} {V : Vec d → ℝ}
    (h : DimensionRates c K V) (hc : 1 ≤ c) (hcc : c ≤ c') (hK : 1 ≤ K) : DimensionRates c' K V := by
  have h1 : 0 < c := by linarith
  have h2 : 0 ≤ dimScale K d := zero_le_one.trans (dimScale_pos hK d)
  exact ⟨h.smooth, h.curvature, h.optimal, h.kappa_le, comp_mono h.gamma h1 hcc h2,
    comp_mono h.lambda h1 hcc h2, comp_mono h.log_kappa h1 hcc (zero_le_one.trans (logK_pos hK))⟩

/-- Lower bounds by the scale and `κ_⋆ ≤ K` give the conclusions of Theorem 6.5 (i). -/
theorem dimensionRates_of (c₁ : ℝ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (K : ℝ) (d : ℕ) [NeZero d] (V : Vec d → ℝ), ContDiff ℝ ∞ V →
      UniformCurvature V → IsOptimal V (0, 1) → kappaRel V 1 ≤ K →
      dimScale K d ≤ c₁ * (gammaStar V)⁻¹ → dimScale K d ≤ c₁ * lambdaStar V →
        DimensionRates c K V := by
  obtain ⟨c, hc, h⟩ := LocalSharpAux.finish c₁ hc₁
  refine ⟨c, hc, fun K d _ V hs hV ho hk h1 h2 => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h K d V hV ho hk h1 h2
  exact ⟨hs, hV, ho, hk, h3, h4, h5⟩

end SharpRatesAux

open SharpRatesAux

/-- Theorem 6.5 (i) for the bump: with `b = √(log K)` and `d - 1` standard Gaussian coordinates, for
every `d ≤ C L_K`; also `κ_⋆ ≍ (log K)^{3/2} √K`. -/
theorem bump_rates (C : ℝ) :
    ∃ c K₀ : ℝ, 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ m : ℕ,
      ((1 + m : ℕ) : ℝ) ≤ C * Real.log (Real.exp 1 * K) →
        DimensionRates c K (extendV m (bumpV √(Real.log K))) ∧
        Comparable c (kappaRel (extendV m (bumpV √(Real.log K))) 1)
          (Real.log K ^ (3 / 2 : ℝ) * √K) := by
  obtain ⟨c₂, hc₂, hB⟩ := bump_estimates
  set B := |C| + 1 with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith [abs_nonneg C]
  obtain ⟨c, hc, hfin⟩ := dimensionRates_of (2 * (1 + B) * c₂) (by nlinarith)
  refine ⟨c + c₂, Real.exp ((48 * c₂) ^ 2), by linarith, Real.one_le_exp (sq_nonneg _),
    fun K hK m hm => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  have hK1 : 1 ≤ K := (Real.one_le_exp (sq_nonneg _)).trans hK
  have hl : (48 * c₂) ^ 2 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  have hb : 48 * c₂ ≤ √(Real.log K) := Real.le_sqrt_of_sq_le hl
  have hl0 : 0 ≤ Real.log K := (sq_nonneg _).trans hl
  have hsq : √(Real.log K) ^ 2 = Real.log K := Real.sq_sqrt hl0
  have hsK : √K = Real.exp (√(Real.log K) ^ 2 / 2) := by rw [Real.exp_half, hsq, Real.exp_log hK0]
  have hpow : Real.log K ^ (3 / 2 : ℝ) = √(Real.log K) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl0]; norm_num
  have hKK : √K * √K = K := Real.mul_self_sqrt hK0.le
  have hL : Real.log (Real.exp 1 * K) = 1 + √(Real.log K) ^ 2 := by
    rw [LocalSharpAux.log_exp_mul hK0, hsq]
  rw [hpow, hsK]
  rw [hsK] at hKK
  rw [hL] at hm
  generalize √(Real.log K) = b at *
  have hb2 : 2 ≤ b := by linarith
  obtain ⟨-, hκ, hγ, hΛ⟩ := hB b hb2
  obtain ⟨hs, hV, ho, -, -⟩ := bump_potential hb2
  obtain ⟨hs', hV', ho', e1, e2, -, -, e3, -, -⟩ := extend_invariants m hs hV ho
  rw [e3]
  refine ⟨DimensionRates.mono (c := c) ?_ hc (by linarith) hK1,
    comp_mono hκ (by linarith) (by linarith) (by positivity)⟩
  have hNZ : NeZero (1 + m) := ⟨by omega⟩
  have hLb : 1 + b ^ 2 ≤ 2 * b ^ 2 := by nlinarith
  have hscale : dimScale K (1 + m) ≤ 2 * (1 + B) * b ^ 2 := by
    rw [dimScale, hL]
    have h1 : √(((1 + m : ℕ) : ℝ) * (1 + b ^ 2)) ≤ B * (1 + b ^ 2) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 : C ≤ B := by rw [hBdef]; linarith [le_abs_self C]
      calc ((1 + m : ℕ) : ℝ) * (1 + b ^ 2) ≤ C * (1 + b ^ 2) * (1 + b ^ 2) := by gcongr
        _ ≤ B * (1 + b ^ 2) * (1 + b ^ 2) := by gcongr
        _ ≤ B * (B * (1 + b ^ 2) * (1 + b ^ 2)) := le_mul_of_one_le_left (by positivity) hB1
        _ = _ := by ring
    nlinarith
  refine hfin K (1 + m) _ hs' hV' ho' ?_ ?_ ?_
  · rw [e3]
    refine hκ.2.trans ?_
    have h7 : (b ^ 2 / 2) ^ 3 / 6 ≤ Real.exp (b ^ 2 / 2) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (x := b ^ 2 / 2) (by positivity) 3
    have h8 : c₂ * b ^ 3 ≤ Real.exp (b ^ 2 / 2) := by
      refine le_trans ?_ h7
      have h9 : 48 * c₂ ≤ b ^ 3 := hb.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h10 : 0 ≤ b ^ 3 := by positivity
      calc c₂ * b ^ 3 = 48 * c₂ * b ^ 3 / 48 := by ring
        _ ≤ b ^ 3 * b ^ 3 / 48 := by gcongr
        _ = _ := by ring
    calc c₂ * (b ^ 3 * Real.exp (b ^ 2 / 2)) = c₂ * b ^ 3 * Real.exp (b ^ 2 / 2) := by ring
      _ ≤ Real.exp (b ^ 2 / 2) * Real.exp (b ^ 2 / 2) := by gcongr
      _ = K := hKK
  · rw [e1, mul_assoc]
    exact hscale.trans (mul_le_mul_of_nonneg_left (comp_low hγ (by linarith)) (by positivity))
  · rw [e2, mul_assoc]
    exact hscale.trans (mul_le_mul_of_nonneg_left (comp_low hΛ (by linarith)) (by positivity))

namespace SharpRatesAux

/-- `k ℓ^{3/2} e^ℓ ≤ K^{1-3δ/4} (log K)^{3/2}` for `ℓ = (δ/4) log K`. -/
theorem shell_kappa_arith {δ t K k : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hK : 0 < K) (ht : t = Real.log K)
    (ht0 : 0 ≤ t) (hk : k ≤ K ^ (1 - δ)) :
    k * (δ / 4 * t) ^ (3 / 2 : ℝ) * Real.exp (δ / 4 * t) ≤
      K ^ (1 - 3 * δ / 4) * t ^ (3 / 2 : ℝ) := by
  have e1 : Real.exp (δ / 4 * t) = K ^ (δ / 4) := by
    rw [Real.rpow_def_of_pos hK, ← ht, mul_comm]
  have e2 : K ^ (1 - 3 * δ / 4) = K ^ (1 - δ) * K ^ (δ / 4) := by
    rw [← Real.rpow_add hK]; ring_nf
  have e3 : (δ / 4 * t) ^ (3 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left ht0 (by linarith)) (by norm_num)
  rw [e1, e2]
  calc k * (δ / 4 * t) ^ (3 / 2 : ℝ) * K ^ (δ / 4)
      ≤ K ^ (1 - δ) * t ^ (3 / 2 : ℝ) * K ^ (δ / 4) := by gcongr
    _ = _ := by ring

/-- `c K^{1-3δ/4} (log K)^{3/2} ≤ K` for large `K`. -/
theorem shell_K_arith {δ t K c : ℝ} (hδ : 0 < δ) (hK : 0 < K) (ht : t = Real.log K)
    (hc : 0 ≤ c) (ht1 : 1 ≤ t) (h15 : 15 * c / δ ^ 3 ≤ t) :
    c * (K ^ (1 - 3 * δ / 4) * t ^ (3 / 2 : ℝ)) ≤ K := by
  have e4 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have e5 : K = K ^ (1 - 3 * δ / 4) * Real.exp (3 * δ / 4 * t) := by
    rw [show Real.exp (3 * δ / 4 * t) = K ^ (3 * δ / 4) by
      rw [Real.rpow_def_of_pos hK, ← ht, mul_comm], ← Real.rpow_add hK]; simp
  have e6 : (3 * δ / 4 * t) ^ 3 / 6 ≤ Real.exp (3 * δ / 4 * t) := by
    simpa [Nat.factorial] using
      Real.pow_div_factorial_le_exp (x := 3 * δ / 4 * t) (by positivity) 3
  have e7 : c * t ^ 2 ≤ (3 * δ / 4 * t) ^ 3 / 6 := by
    rw [div_le_iff₀ (by positivity)] at h15
    have h2 := mul_le_mul_of_nonneg_right h15 (sq_nonneg t)
    have h3 : (3 * δ / 4 * t) ^ 3 / 6 = 27 / 384 * (t * δ ^ 3 * t ^ 2) := by ring
    have h4 : 0 ≤ c * t ^ 2 := by positivity
    rw [h3]; linarith
  calc c * (K ^ (1 - 3 * δ / 4) * t ^ (3 / 2 : ℝ))
      ≤ c * (K ^ (1 - 3 * δ / 4) * t ^ 2) := by gcongr
    _ = K ^ (1 - 3 * δ / 4) * (c * t ^ 2) := by ring
    _ ≤ K ^ (1 - 3 * δ / 4) * Real.exp (3 * δ / 4 * t) := by gcongr; linarith
    _ = K := e5.symm

/-- `√(d L_K) ≤ (4/δ) √(k ℓ)` for `d = k + 1`, `L_K = 1 + t` and `ℓ = (δ/4) t`. -/
theorem shell_dL_arith {δ t k : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    √((k + 1) * (1 + t)) ≤ 4 / δ * √(k * (δ / 4 * t)) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h3 : (4 / δ) ^ 2 * (k * (δ / 4 * t)) = 4 / δ * (k * t) := by field_simp
  have h4 : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
  have h5 : (k + 1) * (1 + t) ≤ (2 * k) * (2 * t) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ k * t)
  rw [h3]; linarith

end SharpRatesAux

/-- Theorem 6.5 (i) for the shell: `d = k + 1` between `C_δ L_K` and `K^{1-δ}`, `ℓ = (δ/4) log K`;
also `h ≍ √(d L_K)` and `κ_⋆ ≲ K^{1-3δ/4} (log K)^{3/2}`. -/
theorem shell_rates {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C c K₀ : ℝ, 0 < C ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ k : ℕ,
      C * Real.log (Real.exp 1 * K) ≤ ((k + 1 : ℕ) : ℝ) → ((k + 1 : ℕ) : ℝ) ≤ K ^ (1 - δ) →
        ∃ h σ : ℝ, 0 < h ∧ shellDev k h = δ / 4 * Real.log K ∧ ShellTuned k h σ ∧
          Comparable c h √((k + 1 : ℕ) * Real.log (Real.exp 1 * K)) ∧
          DimensionRates c K (shellV k h σ) ∧
          kappaRel (shellV k h σ) 1 ≤ c * (K ^ (1 - 3 * δ / 4) * Real.log K ^ (3 / 2 : ℝ)) := by
  obtain ⟨ε, c₃, hε, hc₃, hS⟩ := shell_family
  have h8 : 8 ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
  obtain ⟨c, hc, hfin⟩ := dimensionRates_of (8 / δ * c₃ ^ 2) (by nlinarith)
  have hC : 0 < 1 / ε := by positivity
  have hA : 0 < 4 / δ := by positivity
  have hB : 0 < 15 * c₃ / δ ^ 3 := by positivity
  have hc4 : c₃ ≤ 4 / δ * c₃ :=
    le_mul_of_one_le_left (by linarith) (by rw [le_div_iff₀ hδ]; linarith)
  refine ⟨1 + 1 / ε + c₃, c + 4 / δ * c₃, Real.exp (4 / δ + 15 * c₃ / δ ^ 3), by positivity, by linarith,
    Real.one_le_exp (by positivity), fun K hK k hk1 hk2 => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  have hK1 : 1 ≤ K := (Real.one_le_exp (by positivity)).trans hK
  have ht := (Real.le_log_iff_exp_le hK0).2 hK
  rw [LocalSharpAux.log_exp_mul hK0] at hk1
  obtain ⟨t, htdef⟩ : ∃ t, t = Real.log K := ⟨_, rfl⟩
  rw [← htdef] at ht hk1 ⊢
  have ht1 : 4 ≤ δ * t := by
    have : 4 / δ ≤ t := by linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have ht0 : 4 ≤ t := by nlinarith
  push_cast at hk1 hk2
  have hkL : (1 / ε + c₃) * (1 + t) ≤ k := by nlinarith
  have hkε : 1 / ε * t ≤ k := by nlinarith
  have hkc : c₃ * (1 + t) ≤ k := by nlinarith
  have hkc' : c₃ ≤ k := by nlinarith
  have hkt : 1 + t ≤ k := by nlinarith
  obtain ⟨h, σ, h0, hdev, E⟩ := hS k (δ / 4 * t) hkc' (by linarith) (by
    have : t ≤ ε * k := by
      have := mul_le_mul_of_nonneg_left hkε hε.le
      rwa [← mul_assoc, mul_one_div_cancel hε.ne', one_mul] at this
    nlinarith)
  have hκ : kappaRel (shellV k h σ) 1 ≤ c₃ * (K ^ (1 - 3 * δ / 4) * t ^ (3 / 2 : ℝ)) := by
    exact E.kappa.2.trans (mul_le_mul_of_nonneg_left (shell_kappa_arith hδ hδ' hK0 htdef (by linarith)
      (by linarith)) (by linarith))
  have hκK : kappaRel (shellV k h σ) 1 ≤ K :=
    hκ.trans (shell_K_arith hδ hK0 htdef (by linarith) (by linarith) (by linarith))
  have hr := Real.sqrt_nonneg (k * (δ / 4 * t))
  have hdL := shell_dL_arith hδ hδ' (by linarith : 1 ≤ t) (by linarith : (1 : ℝ) ≤ k)
  have hscale : dimScale K (k + 1) ≤ 8 / δ * √(k * (δ / 4 * t)) := by
    rw [dimScale, LocalSharpAux.log_exp_mul hK0, ← htdef]
    push_cast
    have h1 : 1 + t ≤ √(((k : ℝ) + 1) * (1 + t)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h7 : 8 / δ = 2 * (4 / δ) := by ring
    rw [h7]; linarith
  have hh : √(k * (δ / 4 * t)) ≤ c₃ * h := comp_low E.h_scale (by linarith)
  have key {x : ℝ} (hx : Comparable c₃ x h) : dimScale K (k + 1) ≤ 8 / δ * c₃ ^ 2 * x := by
    have h1 := comp_low hx (by linarith)
    calc _ ≤ 8 / δ * (c₃ * (c₃ * x)) := hscale.trans (by gcongr; exact hh.trans (by gcongr))
      _ = _ := by ring
  have hhd : Comparable (c + 4 / δ * c₃) h √((k + 1 : ℕ) * Real.log (Real.exp 1 * K)) := by
    rw [LocalSharpAux.log_exp_mul hK0, ← htdef]
    push_cast
    refine comp_of (by positivity) ?_ (E.h_scale.2.trans ?_)
    · calc _ ≤ 4 / δ * (c₃ * h) := hdL.trans (by gcongr)
        _ = 4 / δ * c₃ * h := by ring
        _ ≤ _ := by gcongr; linarith
    · have h1 : δ / 4 * t ≤ 1 + t := by nlinarith
      exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (mul_le_mul (by linarith) h1 (by positivity)
        (by positivity))) (Real.sqrt_nonneg _) (by positivity)
  refine ⟨h, σ, h0, hdev, E.tuned, hhd, (hfin K (k + 1) _ E.smooth E.curvature E.optimal hκK
    (key E.gamma) (key E.lambda)).mono hc (by linarith) hK1, hκ.trans ?_⟩
  gcongr; linarith

/-- Theorem 6.5 (i) for the potentials of Appendix D.4. The constants depend only on `δ`. -/
theorem sharp_dimension {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C c K₀ : ℝ, 0 < C ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      (∀ m : ℕ, ((1 + m : ℕ) : ℝ) ≤ C * Real.log (Real.exp 1 * K) →
        DimensionRates c K (extendV m (bumpV √(Real.log K)))) ∧
      ∀ k : ℕ, C * Real.log (Real.exp 1 * K) ≤ ((k + 1 : ℕ) : ℝ) →
        ((k + 1 : ℕ) : ℝ) ≤ K ^ (1 - δ) →
          ∃ h σ : ℝ, 0 < h ∧ shellDev k h = δ / 4 * Real.log K ∧ ShellTuned k h σ ∧
            DimensionRates c K (shellV k h σ) := by
  obtain ⟨C, c₁, K₁, hC, hc₁, hK₁, h1⟩ := shell_rates hδ hδ'
  obtain ⟨c₂, K₂, hc₂, hK₂, h2⟩ := bump_rates C
  refine ⟨C, c₁ + c₂, max K₁ K₂, hC, by linarith, le_max_of_le_left hK₁, fun K hK =>
    ⟨fun m hm => ?_, fun k hk hk' => ?_⟩⟩
  · have hK' := (le_max_right _ _).trans hK
    exact (h2 K hK' m hm).1.mono hc₂ (by linarith) (hK₂.trans hK')
  · have hK' := (le_max_left _ _).trans hK
    obtain ⟨h, σ, h0, hd, ht, -, hr, -⟩ := h1 K hK' k hk hk'
    exact ⟨h, σ, h0, hd, ht, hr.mono hc₁ (by linarith) (hK₁.trans hK')⟩

/-- Theorem 6.5 (i). -/
theorem local_sharp_dimension {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c K₀ : ℝ, 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ K ^ (1 - δ) →
      ∃ V : Vec d → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧ IsOptimal V (0, 1) ∧
        kappaRel V 1 ≤ K ∧
        Comparable c (gammaStar V)⁻¹
          (Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K))) ∧
        Comparable c (lambdaStar V)
          (Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K))) ∧
        Comparable c (logKappa V) (Real.log (Real.exp 1 * K)) := by
  obtain ⟨C, c, K₀, -, hc, hK₀, h⟩ := sharp_dimension hδ hδ'
  refine ⟨c, K₀, hc, hK₀, fun K hK d hd hdK => ?_⟩
  suffices h' : ∃ V : Vec d → ℝ, DimensionRates c K V by
    obtain ⟨V, r⟩ := h'
    exact ⟨V, r.smooth, r.curvature, r.optimal, r.kappa_le, r.gamma, r.lambda, r.log_kappa⟩
  rcases le_total (d : ℝ) (C * Real.log (Real.exp 1 * K)) with h1 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, d = 1 + m := ⟨d - 1, by have := NeZero.pos d; omega⟩
    exact ⟨_, (h K hK).1 m h1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
    obtain ⟨_, _, -, -, -, r⟩ := (h K hK).2 k h1 hdK
    exact ⟨_, r⟩

/-- Theorem 6.5 (ii) for the potentials of Appendix D.4: `ℓ = 1`, `k = ⌊aK⌋`, and any number `m` of
additional standard Gaussian coordinates, so that `d = k + 1 + m` is any integer `≥ k + 1`. -/
theorem sharp_conditioning :
    ∃ a cdim c K₀ : ℝ, 0 < a ∧ 0 < cdim ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ((⌊a * K⌋₊ + 1 : ℕ) : ℝ) ≤ cdim * K ∧
      ∃ h σ : ℝ, 0 < h ∧ shellDev ⌊a * K⌋₊ h = 1 ∧ ShellTuned ⌊a * K⌋₊ h σ ∧
        Comparable c (tailProb ⌊a * K⌋₊ h) 1 ∧ Comparable c h √K ∧
        ∀ m : ℕ, ConditioningRates c K (extendV m (shellV ⌊a * K⌋₊ h σ)) := by
  obtain ⟨ε, c₃, hε, hc₃, hS⟩ := shell_family
  have hc0 : 0 < c₃ := by linarith
  obtain ⟨q, hqdef⟩ : ∃ q, q = 3 * c₃ ^ 3 := ⟨_, rfl⟩
  have hp2 : c₃ ≤ c₃ ^ 2 := le_self_pow₀ hc₃ (by norm_num)
  have hp3 : c₃ ^ 2 ≤ c₃ ^ 3 := pow_le_pow_right₀ hc₃ (by norm_num)
  have hq : 3 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hq4 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hq2 : q ≤ q ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hqq : 2 * q * c₃ ≤ 2 * q ^ 4 := by nlinarith
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hε' : 0 < 1 / ε := by positivity
  refine ⟨q⁻¹, 2 * q⁻¹, 2 * q ^ 4, 2 * q * (c₃ + 1 / ε + 1), by positivity, by positivity,
    by linarith, by nlinarith, fun K hK => ?_⟩
  -- `k = ⌊K / q⌋`
  have h0 : 2 * (c₃ + 1 / ε + 1) ≤ q⁻¹ * K := by
    rw [inv_mul_eq_div, le_div_iff₀ hq0]; linarith
  have hk1 : (⌊q⁻¹ * K⌋₊ : ℝ) ≤ q⁻¹ * K := Nat.floor_le (by linarith)
  have hk2 : q⁻¹ * K < ⌊q⁻¹ * K⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊q⁻¹ * K⌋₊ = k at *
  have hK1 : q * k ≤ K := by rwa [inv_mul_eq_div, le_div_iff₀ hq0, mul_comm] at hk1
  have hK2 : K ≤ 2 * q * k := by
    have : q⁻¹ * K ≤ 2 * k := by linarith
    rw [inv_mul_eq_div, div_le_iff₀ hq0] at this; linarith
  have hkc : c₃ + 1 / ε ≤ k := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkK : (k : ℝ) ≤ K := by nlinarith
  refine ⟨by push_cast; linarith, ?_⟩
  obtain ⟨h, σ, hh, hdev, E⟩ := hS k 1 (by linarith) le_rfl (by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 / ε ≤ k) hε.le
    rwa [mul_one_div_cancel hε.ne'] at this)
  have Eh := E.h_scale
  have Eκ := E.kappa
  have Ep := E.tail_scale
  rw [mul_one] at Eh
  rw [Real.one_rpow, mul_one] at Eκ
  rw [Real.sqrt_one, div_one] at Ep
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hee : 1 ≤ 3 * Real.exp (-1) := by
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-1)]
  have hr := Real.sqrt_nonneg (k : ℝ)
  have hh1 : √k ≤ c₃ * h := comp_low Eh hc0
  have hh2 : h ≤ c₃ * √k := Eh.2
  have hp : Real.exp (-1) ≤ c₃ * tailProb k h := comp_low Ep hc0
  have hp0 : 0 < tailProb k h := pos_of_mul_pos_right ((Real.exp_pos _).trans_le hp) hc0.le
  have hpe : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hcq : c₃ ≤ 2 * q ^ 4 := by linarith
  refine ⟨h, σ, hh, hdev, E.tuned, comp_of (by positivity) ?_ ?_, comp_of (by positivity) ?_ ?_,
    fun m => ?_⟩
  · calc (1 : ℝ) ≤ 3 * (c₃ * tailProb k h) := by linarith
      _ = 3 * c₃ * tailProb k h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp0.le
  · refine Ep.2.trans (mul_le_mul hcq hpe (Real.exp_pos _).le (by positivity))
  · have h1 : √K ≤ 2 * q * √k := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hK2.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt hk0]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) hk0
    calc √K ≤ 2 * q * (c₃ * h) := h1.trans (by gcongr)
      _ = 2 * q * c₃ * h := by ring
      _ ≤ _ := by gcongr
  · exact hh2.trans (mul_le_mul hcq (Real.sqrt_le_sqrt hkK) hr (by positivity))
  · obtain ⟨hs, hV, ho, e1, e2, -, e3, e4, h5, h6⟩ :=
      extend_invariants m E.smooth E.curvature E.optimal
    have hNZ : NeZero (k + 1 + m) := ⟨by omega⟩
    generalize extendV m (shellV k h σ) = W at *
    have hc2 : c₃ ^ 2 ≤ q := by linarith
    have hκ1 : kappaRel W 1 ≤ q * k := by
      rw [e4]
      calc _ ≤ c₃ * (k * 3) := Eκ.2.trans (by gcongr)
        _ = 3 * c₃ * k := by ring
        _ ≤ _ := by gcongr; linarith
    have hκ2 : (k : ℝ) ≤ q ^ 2 * kappaRel W 1 := by
      have h1 := comp_low Eκ hc0
      have h2 := LocalSharpAux.one_le_kappa hV
      calc (k : ℝ) ≤ k * Real.exp 1 := le_mul_of_one_le_right hk0 he1
        _ ≤ c₃ * kappaRel W 1 := by rw [e4]; exact h1
        _ ≤ _ := by gcongr; linarith
    have hup {x : ℝ} (hx : x ≤ c₃ * h) : x ≤ q * √k := by
      calc x ≤ c₃ * (c₃ * √k) := hx.trans (by gcongr)
        _ = c₃ ^ 2 * √k := by ring
        _ ≤ _ := by gcongr
    have hlo {x : ℝ} (hx0 : 0 ≤ x) (hx : h ≤ c₃ * x) : √k ≤ q * x := by
      calc √k ≤ c₃ * (c₃ * x) := hh1.trans (by gcongr)
        _ = c₃ ^ 2 * x := by ring
        _ ≤ _ := by gcongr
    have hka : kappaAff W ≤ q * √k := by
      refine h6.trans (E.kappa_aff.2.trans ?_)
      have h1 : h / tailProb k h ≤ 3 * c₃ * h := by
        rw [div_le_iff₀ hp0]
        calc h = h * 1 := (mul_one h).symm
          _ ≤ h * (3 * (c₃ * tailProb k h)) := by gcongr; linarith
          _ = _ := by ring
      calc c₃ * (h / tailProb k h) ≤ c₃ * (3 * c₃ * (c₃ * √k)) := by gcongr; exact h1.trans (by gcongr)
        _ = _ := by rw [hqdef]; ring
    obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
    obtain ⟨-, -, s3, s4⟩ := spectral_comparison hV ho
    have key := fun x => LocalSharpAux.cond_arith (x := x) (by linarith : 1 ≤ q) hk0 hκ1 hκ2
    have hΛ : h ≤ c₃ * lambdaStar W := by rw [e2]; exact comp_low E.lambda hc0
    refine ⟨hs, hV, ho, hκ1.trans hK1, key _ (inv_pos.2 g0).le (hlo (inv_pos.2 g0).le ?_) (hup ?_),
      key _ (by linarith) (hlo (by linarith) hΛ) (hup (e2 ▸ E.lambda.2)),
      key _ (by linarith) (hlo (by linarith) (hΛ.trans (by gcongr))) (s4.trans hka),
      LocalSharpAux.cond_arith' (by linarith) hk0 (by linarith) hκ2 hka (kappa_comparison hV ho).2,
      LocalSharpAux.cond_arith'' (by linarith) (by linarith [LocalSharpAux.one_le_kappa hV])
        (hκ1.trans hK1) hK2 hκ2⟩
    · rw [e1]; exact comp_low E.gamma hc0
    · rw [e1]; exact E.gamma.2

/-- Theorem 6.5 (ii). -/
theorem local_sharp_conditioning :
    ∃ cdim c K₀ : ℝ, 0 < cdim ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (d : ℕ) [NeZero d],
      cdim * K ≤ d → ∃ V : Vec d → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧ IsOptimal V (0, 1) ∧
        kappaRel V 1 ≤ K ∧ Comparable c (gammaStar V)⁻¹ √(kappaRel V 1) ∧
        Comparable c (lambdaStar V) √(kappaRel V 1) ∧
        Comparable c (betaRel V 1) √(kappaRel V 1) ∧
        Comparable c (kappaRel V 1) (kappaAff V ^ 2) ∧ Comparable c (kappaRel V 1) K := by
  obtain ⟨a, cdim, c, K₀, -, hcd, hc, hK₀, h⟩ := sharp_conditioning
  refine ⟨cdim, c, K₀, hcd, hc, hK₀, fun K hK d _ hd => ?_⟩
  obtain ⟨h1, _, _, -, -, -, -, -, r⟩ := h K hK
  obtain ⟨m, rfl⟩ : ∃ m, d = ⌊a * K⌋₊ + 1 + m :=
    ⟨d - (⌊a * K⌋₊ + 1), by have : ⌊a * K⌋₊ + 1 ≤ d := by exact_mod_cast h1.trans hd
                            omega⟩
  have r := r m
  exact ⟨_, r.smooth, r.curvature, r.optimal, r.kappa_le, r.gamma, r.lambda, r.beta, r.kappa_aff,
    r.kappa⟩

/-- Appendix D.4, the alternative family: `k ℓ^{3/2} e^ℓ = k^{1/(1-δ)}`, `d = k + 1`. -/
theorem shell_power_family {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c k₀ : ℝ, 1 ≤ c ∧ ∀ k : ℕ, k₀ ≤ k → ∃ l h σ : ℝ, 1 ≤ l ∧
      k * l ^ (3 / 2 : ℝ) * Real.exp l = (k : ℝ) ^ (1 / (1 - δ)) ∧ Comparable c l (Real.log k) ∧
      0 < h ∧ shellDev k h = l ∧ ShellTuned k h σ ∧
      ContDiff ℝ ∞ (shellV k h σ) ∧ UniformCurvature (shellV k h σ) ∧
      IsOptimal (shellV k h σ) (0, 1) ∧
      Comparable c ((k + 1 : ℕ) : ℝ) (kappaRel (shellV k h σ) 1 ^ (1 - δ)) ∧
      Comparable c (gammaStar (shellV k h σ))⁻¹ (logKappa (shellV k h σ) +
        √((k + 1 : ℕ) * logKappa (shellV k h σ))) ∧
      Comparable c (lambdaStar (shellV k h σ)) (logKappa (shellV k h σ) +
        √((k + 1 : ℕ) * logKappa (shellV k h σ))) := by
  obtain ⟨ε', c₃, hε', hc₃, hS⟩ := shell_family
  obtain ⟨c₀, hc₀, hU⟩ := local_spectral_bounds
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min ε' 1 := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min hε' one_pos
  have hε1 : ε ≤ 1 := hεdef ▸ min_le_right _ _
  have hεε : ε ≤ ε' := hεdef ▸ min_le_left _ _
  have h1δ : 0 < 1 - δ := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = δ / (1 - δ) := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ div_pos hδ h1δ
  have hs1 : 1 / (1 - δ) = 1 + s := by rw [hsdef]; field_simp; ring
  obtain ⟨M, hMdef⟩ : ∃ M, M = 1 + c₃ + (1 + s) * (5 / 2 / s) := ⟨_, rfl⟩
  have hM : 1 ≤ M := by rw [hMdef]; have : 0 < (1 + s) * (5 / 2 / s) := by positivity
                        linarith
  have p1 : 0 < 5 / 2 / s := by positivity
  have p2 : 0 ≤ 3 * M * c₃ ^ 2 := by positivity
  have p3 : 0 < 1 / s := by positivity
  refine ⟨c₀ + 3 * M * c₃ ^ 2 + 2 * c₃ + 5 / 2 / s + s, Real.exp (1 / s) + (2 * s / ε) ^ 2 + c₃,
    by linarith, fun k hk => ?_⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = c₀ + 3 * M * c₃ ^ 2 + 2 * c₃ + 5 / 2 / s + s := ⟨_, rfl⟩
  rw [← hcdef]
  have hc0 : 0 < c := by linarith
  have q1 := sq_nonneg (2 * s / ε)
  have hk1 : Real.exp (1 / s) ≤ k := by linarith
  have hk2 : (2 * s / ε) ^ 2 ≤ k := by linarith [Real.exp_pos (1 / s)]
  have hk3 : c₃ ≤ k := by linarith [Real.exp_pos (1 / s)]
  have hk0 : (0 : ℝ) < k := by linarith
  have hk11 : (1 : ℝ) ≤ k := by linarith
  have hlog : 1 ≤ s * Real.log k := by
    have := (Real.le_log_iff_exp_le hk0).2 hk1
    rwa [div_le_iff₀ hs, mul_comm] at this
  have hlogk : s * Real.log k ≤ ε * k := by
    have h1 : Real.log k ≤ 2 * √k := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hk0)
      rw [Real.log_sqrt hk0.le] at h2; linarith
    have h3 : 2 * s / ε ≤ √k := Real.le_sqrt_of_sq_le hk2
    rw [div_le_iff₀ hε] at h3
    calc s * Real.log k ≤ 2 * s * √k := by nlinarith
      _ ≤ √k * ε * √k := by gcongr
      _ = ε * (√k * √k) := by ring
      _ = ε * k := by rw [Real.mul_self_sqrt hk0.le]
  -- the choice of `ℓ`
  have hexp : Real.exp (s * Real.log k) = (k : ℝ) ^ s := by rw [Real.rpow_def_of_pos hk0, mul_comm]
  obtain ⟨l, ⟨hl1, hl2⟩, hl⟩ : ∃ l ∈ Set.Icc 1 (s * Real.log k),
      l ^ (3 / 2 : ℝ) * Real.exp l = (k : ℝ) ^ s := by
    have hcont : ContinuousOn (fun l : ℝ => l ^ (3 / 2 : ℝ) * Real.exp l)
        (Set.Icc 1 (s * Real.log k)) :=
      ((Real.continuous_rpow_const (by norm_num)).mul Real.continuous_exp).continuousOn
    refine intermediate_value_Icc hlog hcont ⟨?_, ?_⟩
    · simp only [Real.one_rpow, one_mul]
      rw [← hexp]; exact Real.exp_le_exp.2 hlog
    · rw [hexp]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hlog (by norm_num))
  have hl0 : 0 < l := by linarith
  have hl3 : Real.log k ≤ 5 / 2 / s * l := by
    have h1 := congrArg Real.log hl
    rw [Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp, Real.log_rpow hl0,
      Real.log_rpow hk0] at h1
    have h2 := Real.log_le_sub_one_of_pos hl0
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
  have hlk : l ≤ k := hl2.trans (hlogk.trans (mul_le_of_le_one_left hk0.le hε1))
  have hpow : k * l ^ (3 / 2 : ℝ) * Real.exp l = (k : ℝ) ^ (1 / (1 - δ)) := by
    rw [mul_assoc, hl, hs1, Real.rpow_add hk0, Real.rpow_one]
  obtain ⟨h, σ, hh, hdev, E⟩ := hS k l hk3 hl1 (hl2.trans (hlogk.trans (by gcongr)))
  have Eκ := E.kappa
  rw [hpow] at Eκ
  refine ⟨l, h, σ, hl1, hpow, comp_of hc0 (hl3.trans (by gcongr; linarith))
    (hl2.trans (by have := Real.log_nonneg hk11; gcongr; linarith)), hh, hdev, E.tuned, E.smooth,
    E.curvature, E.optimal, ?_, ?_⟩
  · -- `d ≍ κ_⋆^{1-δ}`
    have hκ := LocalSharpAux.one_le_kappa E.curvature
    have hkk : ((k : ℝ) ^ (1 / (1 - δ))) ^ (1 - δ) = k := by
      rw [← Real.rpow_mul hk0.le, one_div_mul_cancel h1δ.ne', Real.rpow_one]
    have hcδ : c₃ ^ (1 - δ) ≤ c₃ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hc₃ (by linarith : 1 - δ ≤ 1)
    have h1 := Real.rpow_le_rpow (by linarith) Eκ.2 h1δ.le
    have h2 := Real.rpow_le_rpow (by positivity) (comp_low Eκ (by linarith)) h1δ.le
    rw [Real.mul_rpow (by linarith) (by positivity), hkk] at h1
    rw [Real.mul_rpow (by linarith) (by linarith), hkk] at h2
    have hκ' : 0 ≤ kappaRel (shellV k h σ) 1 ^ (1 - δ) := by positivity
    push_cast
    refine comp_of hc0 ?_ ?_
    · calc _ ≤ c₃ * (k : ℝ) := h1.trans (by gcongr)
        _ ≤ c * (k + 1) := by gcongr <;> linarith
    · calc (k : ℝ) + 1 ≤ 2 * k := by linarith
        _ ≤ 2 * (c₃ * kappaRel (shellV k h σ) 1 ^ (1 - δ)) := by
          have := h2.trans (mul_le_mul_of_nonneg_right hcδ hκ'); linarith
        _ = 2 * c₃ * kappaRel (shellV k h σ) 1 ^ (1 - δ) := by ring
        _ ≤ _ := by gcongr; linarith
  · -- the spectral estimates
    have hκ := LocalSharpAux.one_le_kappa E.curvature
    obtain ⟨u1, u2⟩ := hU (k + 1) _ E.curvature E.optimal
    have u1 := u1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le)
    have u2 := u2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le)
    have hL0 : 1 ≤ logKappa (shellV k h σ) := by
      rw [logKappa, LocalSharpAux.log_exp_mul (by linarith)]; linarith [Real.log_nonneg hκ]
    have hL : logKappa (shellV k h σ) ≤ M * l := by
      rw [logKappa, LocalSharpAux.log_exp_mul (by linarith)]
      have h1 := Real.log_le_log (by linarith) Eκ.2
      rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hk0, hs1] at h1
      have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < c₃)
      have h3 : (1 + s) * Real.log k ≤ (1 + s) * (5 / 2 / s) * l := by
        rw [mul_assoc]; gcongr
      have h4 : c₃ ≤ c₃ * l := le_mul_of_one_le_right (by linarith) hl1
      rw [hMdef, add_mul, add_mul]; linarith
    generalize logKappa (shellV k h σ) = L at *
    have hr := Real.sqrt_nonneg ((k : ℝ) * l)
    have hlr : l ≤ √(k * l) := Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
    have hT : L + √((k + 1 : ℕ) * L) ≤ 3 * M * √(k * l) := by
      have h1 : √((k + 1 : ℕ) * L) ≤ 2 * M * √(k * l) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        calc ((k : ℝ) + 1) * L ≤ (2 * k) * (M * l) := by gcongr; linarith
          _ = 2 * M * (k * l) := by ring
          _ ≤ (2 * M) ^ 2 * (k * l) := by
            gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
      have h2 : L ≤ M * √(k * l) := hL.trans (by gcongr)
      linarith
    have hT0 : 0 ≤ L + √((k + 1 : ℕ) * L) := by positivity
    have hlow {x : ℝ} (hx0 : 0 ≤ x) (hx : Comparable c₃ x h) : L + √((k + 1 : ℕ) * L) ≤ c * x := by
      calc _ ≤ 3 * M * (c₃ * (c₃ * x)) := hT.trans (by
            gcongr
            exact (comp_low E.h_scale (by linarith)).trans (by gcongr; exact comp_low hx (by linarith)))
        _ = 3 * M * c₃ ^ 2 * x := by ring
        _ ≤ _ := by gcongr; linarith
    obtain ⟨g0, -, g1⟩ := gammaStar_le_one E.curvature E.optimal
    exact ⟨comp_of hc0 (hlow (inv_pos.2 g0).le E.gamma) (u1.trans (by gcongr; linarith)),
      comp_of hc0 (hlow (by linarith) E.lambda) (u2.trans (by gcongr; linarith))⟩

/-! ### Corollary 6.6 and Remark 6.7 -/

/-- Proof of Corollary 6.6: the Riemannian spectral radius, its minimizer and the best deficit. -/
theorem riemannian_optimal_step [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) :
    (∀ s : ℝ, 0 < s → specRad (linUpdate .riemannian V s) =
      max |1 - s * gammaStar V| |1 - s * lambdaStar V|) ∧
    specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V))) = bestRate .riemannian V ∧
    1 - bestRate .riemannian V = 2 * gammaStar V / (lambdaStar V + gammaStar V) := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  have hg := gammaStar_isLeast hV ho
  have hl := lambdaStar_isGreatest hV ho
  have h1 (s : ℝ) (hs : 0 < s) : specRad (linUpdate .riemannian V s) =
      max |1 - s * gammaStar V| |1 - s * lambdaStar V| := by
    refine le_antisymm (csSup_le ⟨_, _, LocalDeficitAux.sub_eigen hg.1, rfl⟩ ?_)
      (max_le (LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen hg.1))
        (LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen hl.1)))
    rintro r ⟨c, hc, rfl⟩
    have hc' := LocalDeficitAux.eigen_sub hs.ne' hc
    have h2 := (div_le_iff₀ hs).1 (hl.2 hc')
    have h3 := (le_div_iff₀ hs).1 (hg.2 hc')
    refine abs_le.2 ⟨?_, ?_⟩
    · have := (neg_le_abs (1 - s * lambdaStar V)).trans (le_max_right |1 - s * gammaStar V| _)
      linarith
    · have := (le_abs_self (1 - s * gammaStar V)).trans (le_max_left _ |1 - s * lambdaStar V|)
      linarith
  have hsum : 0 < lambdaStar V + gammaStar V := by linarith
  have h2 : specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V))) =
      1 - 2 * gammaStar V / (lambdaStar V + gammaStar V) := by
    rw [h1 _ (by positivity)]
    have e1 : 1 - 2 / (lambdaStar V + gammaStar V) * gammaStar V =
        (lambdaStar V - gammaStar V) / (lambdaStar V + gammaStar V) := by field_simp; ring
    have e2 : 1 - 2 / (lambdaStar V + gammaStar V) * lambdaStar V =
        -((lambdaStar V - gammaStar V) / (lambdaStar V + gammaStar V)) := by field_simp; ring
    have h3 : 0 ≤ (lambdaStar V - gammaStar V) / (lambdaStar V + gammaStar V) :=
      div_nonneg (by linarith) hsum.le
    rw [e1, e2, abs_neg, max_self, abs_of_nonneg h3]
    field_simp; ring
  have hmin : IsLeast {r | ∃ s, 0 < s ∧ specRad (linUpdate .riemannian V s) < 1 ∧
      r = specRad (linUpdate .riemannian V s)}
      (specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V)))) := by
    refine ⟨⟨_, by positivity, ?_, rfl⟩, ?_⟩
    · rw [h2]; have : 0 < 2 * gammaStar V / (lambdaStar V + gammaStar V) := by positivity
      linarith
    · rintro r ⟨s, hs, -, rfl⟩
      rw [h2, h1 s hs, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hsum]
      have h4 := (le_abs_self (1 - s * gammaStar V)).trans (le_max_left _ |1 - s * lambdaStar V|)
      have h5 := (neg_le_abs (1 - s * lambdaStar V)).trans (le_max_right |1 - s * gammaStar V| _)
      generalize max |1 - s * gammaStar V| |1 - s * lambdaStar V| = M at *
      nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ lambdaStar V),
        mul_le_mul_of_nonneg_right h5 g0.le]
  have h3 : specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V))) =
      bestRate .riemannian V := hmin.csInf_eq.symm
  exact ⟨h1, h3, by rw [← h3, h2]; ring⟩

/-- Proof of Corollary 6.6 for the Bregman update: `λ_max(ℒ^{KL}) ≥ Λ_⋆ / (1 + Δt)`, every step has
deficit at most `Δt γ_KL ≤ Δt γ_⋆`, and `Δt = Λ_⋆⁻¹` has deficit at least `γ_⋆ / (Λ_⋆ + 1)`. -/
theorem bregman_deficit [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) :
    (∀ s : ℝ, 0 < s →
      (∃ c, Module.End.HasEigenvalue (LKL V s) c ∧ lambdaStar V / (1 + s) ≤ c) ∧
      1 - specRad (linUpdate .bregman V s) ≤ s * gammaKL V s ∧ gammaKL V s ≤ gammaStar V) ∧
    gammaStar V / (lambdaStar V + 1) ≤ 1 - specRad (linUpdate .bregman V (lambdaStar V)⁻¹) := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  have hΛ : 0 < lambdaStar V := by linarith
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨-, ⟨c, hc, h1⟩, ⟨c', hc', h2⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho .bregman hs
    obtain ⟨h3, -, -⟩ := LKL_spectrum hV ho hs
    refine ⟨⟨c', hc', (div_le_iff₀ (by linarith)).2 h2⟩, ?_, (h3.2 hc).trans h1⟩
    have := (le_abs_self _).trans (LocalDeficitAux.abs_le_specRad
      (LocalDeficitAux.sub_eigen (τ := s) h3.1))
    change _ ≤ specRad (linUpdate .bregman V s) at this
    linarith
  · have hs : 0 < (lambdaStar V)⁻¹ := inv_pos.2 hΛ
    obtain ⟨h1, ⟨c, hc, -⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho .bregman hs
    rw [le_sub_comm]
    refine csSup_le ⟨_, _, LocalDeficitAux.sub_eigen hc, rfl⟩ ?_
    rintro r ⟨c, hc, rfl⟩
    obtain ⟨h2, h3⟩ := h1 _ (LocalDeficitAux.eigen_sub hs.ne' hc)
    rw [div_inv_eq_mul] at h2 h3
    have h4 : 0 ≤ c := by
      by_contra h
      nlinarith
    rw [abs_of_nonneg h4, le_sub_comm, div_le_iff₀ (by linarith)]
    calc gammaStar V ≤ (1 - c) * lambdaStar V * (1 + (lambdaStar V)⁻¹) := h2
      _ = _ := by field_simp

namespace SharpRatesAux

/-- The Rayleigh quotient of the linearized update bounds its spectral radius. -/
theorem quotient_le_specRad [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) (u : Update) {s : ℝ} (hs : 0 < s) {ξ : Tan d} (hξ : ξ ≠ 0) :
    |1 - s * (inner ℝ (Lstar V ξ) ξ / updateNorm u s ξ ^ 2)| ≤ specRad (linUpdate u V s) := by
  obtain ⟨S, h1, h2, h3, h4, -⟩ := LocalDeficitAux.exists_isometry hV ho u hs
  obtain ⟨c₁, c₂, hc₁, hc₂, h5, h6⟩ := LocalDeficitAux.exists_eigenvalues S h1 hξ
  have hp : 0 < ‖S ξ‖ ^ 2 := by have : 0 < ‖S ξ‖ := norm_pos_iff.2 (by simpa using hξ)
                                positivity
  rw [h3, ← le_div_iff₀ hp] at h5
  rw [h3, ← div_le_iff₀ hp] at h6
  rw [h2]
  have a1 := (le_abs_self _).trans (LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen (τ := s) hc₁))
  have a2 := (neg_le_abs _).trans (LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen (τ := s) hc₂))
  have a3 := mul_le_mul_of_nonneg_left h5 hs.le
  have a4 := mul_le_mul_of_nonneg_left h6 hs.le
  unfold linUpdate
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem updateNorm_continuous (u : Update) (ξ : Tan d) : Continuous fun s => updateNorm u s ξ := by
  cases u
  · exact continuous_const
  · simp only [updateNorm, normW, innerW]; fun_prop

theorem specRad_lsc [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) (u : Update) {a b : ℝ} (ha : 0 < a) :
    LowerSemicontinuousOn (fun s => specRad (linUpdate u V s)) (Set.Icc a b) := by
  intro s hs y hy
  have hs0 : 0 < s := ha.trans_le hs.1
  obtain ⟨-, ⟨c, hc, -⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho u hs0
  have hne : {r | ∃ c, Module.End.HasEigenvalue (linUpdate u V s) c ∧ r = |c|}.Nonempty :=
    ⟨_, _, LocalDeficitAux.sub_eigen (τ := s) hc, rfl⟩
  obtain ⟨r, ⟨c, hc, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hy
  obtain ⟨ξ, hξ⟩ := (LocalDeficitAux.eigen_sub hs0.ne' hc).exists_hasEigenvector
  obtain ⟨S, -, h2, h3, -⟩ := LocalDeficitAux.exists_isometry hV ho u hs0
  have hp : updateNorm u s ξ ≠ 0 := by rw [h2]; simpa using hξ.2
  have hcont : ContinuousAt
      (fun s => |1 - s * (inner ℝ (Lstar V ξ) ξ / updateNorm u s ξ ^ 2)|) s :=
    (continuousAt_const.sub (continuousAt_id.mul (continuousAt_const.div
      ((updateNorm_continuous u ξ).continuousAt.pow 2) (pow_ne_zero 2 hp)))).abs
  have hval : 1 - s * (inner ℝ (Lstar V ξ) ξ / updateNorm u s ξ ^ 2) = c := by
    have e := h3 ξ
    rw [hξ.apply_eq_smul, map_smul, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial,
      ← h2] at e
    rw [← e]; field_simp; ring
  have := hcont.eventually_const_lt (u := y) (by simp only [hval]; exact hr)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with t ht hta
  exact ht.trans_le (quotient_le_specRad hV ho u (ha.trans_le hta.1) hξ.2)

end SharpRatesAux

/-- The infimum of the spectral radius over stable steps is attained. -/
theorem bestRate_attained [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) (u : Update) :
    ∃ s : ℝ, 0 < s ∧ specRad (linUpdate u V s) < 1 ∧ specRad (linUpdate u V s) = bestRate u V := by
  obtain ⟨g0, g2, g1⟩ := gammaStar_le_one hV ho
  have hΛ : 0 < lambdaStar V := by linarith
  have hr := LocalDeficitAux.ratio_pos hV ho
  have hgood := LocalDeficitAux.specRad_good hV ho u
  have hmem : (lambdaStar V)⁻¹ ∈ Set.Icc ((lambdaStar V)⁻¹ / 2) (8 / lambdaStar V) := by
    have := inv_pos.2 hΛ
    constructor
    · linarith
    · rw [div_eq_mul_inv]; linarith
  obtain ⟨s, hs, hmin⟩ := (specRad_lsc hV ho u (by positivity)).exists_isMinOn ⟨_, hmem⟩ isCompact_Icc
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have h1 : specRad (linUpdate u V s) ≤ specRad (linUpdate u V (lambdaStar V)⁻¹) := hmin hmem
  have h2 : specRad (linUpdate u V s) < 1 := by linarith
  have hleast : IsLeast {r | ∃ t, 0 < t ∧ specRad (linUpdate u V t) < 1 ∧
      r = specRad (linUpdate u V t)} (specRad (linUpdate u V s)) := by
    refine ⟨⟨s, hs0, h2, rfl⟩, ?_⟩
    rintro r ⟨t, ht, ht1, rfl⟩
    by_cases h3 : (lambdaStar V)⁻¹ / 2 ≤ t
    · exact hmin ⟨h3, LocalDeficitAux.stable_le hV ho u ht ht1⟩
    · have h4 := LocalDeficitAux.le_specRad hV ho u ht
      have h5 := mul_le_mul_of_nonneg_right (not_le.1 h3).le g0.le
      have h6 : (lambdaStar V)⁻¹ / 2 * gammaStar V = gammaStar V / lambdaStar V / 2 := by ring
      linarith
  exact ⟨s, hs0, h2, hleast.csInf_eq.symm⟩

namespace SharpRatesAux

/-- `γ_⋆⁻¹ ≍ Λ_⋆ ≍ T` gives the conclusions of Corollary 6.6 and Remark 6.7 at scale `T`. -/
theorem steps_of_sharp (c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ c : ℝ, c₀ ≤ c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → ∀ T : ℝ, c ≤ T → Comparable c₀ (gammaStar V)⁻¹ T →
        Comparable c₀ (lambdaStar V) T → SharpSteps c V T := by
  obtain ⟨c₂, hc₂, hbest⟩ := iteration_count_best
  have h0 : c₀ ≤ c₀ + c₂ * c₀ ^ 2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨c, hc, hcount⟩ := SharpCorollariesAux.counts_of_sharp (c₀ + c₂ * c₀ ^ 2) (hc₀.trans h0)
  refine ⟨c, h0.trans hc, fun d _ V hV ho T hT hg hl => ?_⟩
  have hc0 : 0 < c₀ := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  refine ⟨hcount d V hV ho T hT (comp_mono hg hc0 h0 hT0.le) (comp_mono hl hc0 h0 hT0.le),
    bestRate_attained hV ho, fun u s hs hsb ε hε hε1 N hN => ?_, (riemannian_optimal_step hV ho).2⟩
  obtain ⟨s', -, h1, h2⟩ := bestRate_attained hV ho u
  refine (hbest d V hV ho u).2 s hs (by linarith) ε hε hε1 N (le_trans ?_ hN)
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hχ : lambdaStar V / gammaStar V ≤ c₀ ^ 2 * T ^ 2 := by
    rw [div_eq_mul_inv]
    calc _ ≤ c₀ * T * (c₀ * T) := mul_le_mul hl.2 hg.2 (inv_pos.2 g0).le (by positivity)
      _ = _ := by ring
  calc c₂ * (lambdaStar V / gammaStar V * Real.log (1 / ε))
      ≤ c₂ * (c₀ ^ 2 * T ^ 2 * Real.log (1 / ε)) := by gcongr
    _ = c₂ * c₀ ^ 2 * (T ^ 2 * Real.log (1 / ε)) := by ring
    _ ≤ _ := by gcongr; linarith

theorem steps_of_dimension (c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ c K₀ : ℝ, c₀ ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ),
      DimensionRates c₀ K V → DimensionRates c K V ∧ SharpSteps c V (dimScale K d) := by
  obtain ⟨c, hc, h⟩ := steps_of_sharp c₀ hc₀
  refine ⟨c, Real.exp c, hc, Real.one_le_exp (by linarith), fun K hK d _ V r => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos c).trans_le hK
  have h1 : c ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  refine ⟨r.mono hc₀ hc ((Real.one_le_exp (by linarith)).trans hK),
    h d V r.curvature r.optimal _ ?_ r.gamma r.lambda⟩
  rw [dimScale, LocalSharpAux.log_exp_mul hK0]
  linarith [Real.sqrt_nonneg (d * (1 + Real.log K))]

theorem steps_of_conditioning (c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ c K₀ : ℝ, c₀ ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ),
      ConditioningRates c₀ K V → ConditioningRates c K V ∧ SharpSteps c V √(kappaRel V 1) ∧
        SharpSteps c V (kappaAff V) := by
  have hc₀0 : 0 < c₀ := by linarith
  have hcc : c₀ ≤ c₀ ^ 2 := le_self_pow₀ hc₀ (by norm_num)
  obtain ⟨c, hc, h⟩ := steps_of_sharp (c₀ ^ 2) (hc₀.trans hcc)
  refine ⟨c, c₀ * c ^ 2, hcc.trans hc, by nlinarith, fun K hK d _ V r => ?_⟩
  have hc0 : 0 < c := by linarith
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ c₀ * c ^ 2).trans hK
  have hr0 := Real.sqrt_nonneg (kappaRel V 1)
  have hka1 := one_le_kappaAff r.curvature
  have hκ1 := LocalSharpAux.one_le_kappa r.curvature
  have hcc' : c₀ ≤ c := hcc.trans hc
  have h1 : c ≤ √(kappaRel V 1) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ r.kappa.1)
    rw [le_div_iff₀ hc₀0]; linarith
  have h2 : √(kappaRel V 1) ≤ kappaAff V :=
    Real.sqrt_le_iff.2 ⟨by linarith, (kappa_comparison r.curvature r.optimal).2⟩
  have h3 : kappaAff V ≤ c₀ * √(kappaRel V 1) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact (comp_low r.kappa_aff hc₀0).trans (mul_le_mul_of_nonneg_right hcc (by linarith))
  have hswap {x : ℝ} (hx : Comparable c₀ x √(kappaRel V 1)) : Comparable (c₀ ^ 2) x (kappaAff V) := by
    refine comp_of (by positivity) ?_ (hx.2.trans (mul_le_mul hcc h2 hr0 (by positivity)))
    calc kappaAff V ≤ c₀ * (c₀ * x) := h3.trans (by gcongr; exact comp_low hx hc₀0)
      _ = _ := by ring
  have up {x : ℝ} (hx : Comparable c₀ x √(kappaRel V 1)) := comp_mono hx hc₀0 hcc hr0
  exact ⟨⟨r.smooth, r.curvature, r.optimal, r.kappa_le, comp_mono r.gamma hc₀0 hcc' hr0,
    comp_mono r.lambda hc₀0 hcc' hr0, comp_mono r.beta hc₀0 hcc' hr0,
    comp_mono r.kappa_aff hc₀0 hcc' (sq_nonneg _), comp_mono r.kappa hc₀0 hcc' hK0⟩,
    h d V r.curvature r.optimal _ h1 (up r.gamma) (up r.lambda),
    h d V r.curvature r.optimal _ (h1.trans h2) (hswap r.gamma) (hswap r.lambda)⟩

theorem unstable {c s T : ℝ} {V : Vec d → ℝ} (h : SharpSteps c V T) (hs : 0 < s) (hT0 : 0 < T)
    (hT : c / s < T) (u : Update) : 1 ≤ specRad (linUpdate u V s) := by
  by_contra hlt
  have h1 := (h.counts u).step s hs (not_le.1 hlt)
  rw [le_div_iff₀ hT0] at h1
  rw [div_lt_iff₀ hs] at hT
  linarith

end SharpRatesAux

/-- Corollary 6.6 and Remark 6.7 for the examples of Theorem 6.5 (i), at scale `L_K + √(d L_K)`. -/
theorem sharp_steps_dimension {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C c K₀ : ℝ, 0 < C ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      (∀ m : ℕ, ((1 + m : ℕ) : ℝ) ≤ C * Real.log (Real.exp 1 * K) →
        DimensionRates c K (extendV m (bumpV √(Real.log K))) ∧
        SharpSteps c (extendV m (bumpV √(Real.log K))) (dimScale K (1 + m))) ∧
      ∀ k : ℕ, C * Real.log (Real.exp 1 * K) ≤ ((k + 1 : ℕ) : ℝ) →
        ((k + 1 : ℕ) : ℝ) ≤ K ^ (1 - δ) →
          ∃ h σ : ℝ, 0 < h ∧ shellDev k h = δ / 4 * Real.log K ∧ ShellTuned k h σ ∧
            DimensionRates c K (shellV k h σ) ∧
            SharpSteps c (shellV k h σ) (dimScale K (k + 1)) := by
  obtain ⟨C, c₀, K₁, hC, hc₀, hK₁, h⟩ := sharp_dimension hδ hδ'
  obtain ⟨c, K₂, hc, -, H⟩ := steps_of_dimension c₀ hc₀
  refine ⟨C, c, max K₁ K₂, hC, hc₀.trans hc, le_max_of_le_left hK₁, fun K hK => ?_⟩
  obtain ⟨h1, h2⟩ := h K ((le_max_left _ _).trans hK)
  have H := H K ((le_max_right _ _).trans hK)
  refine ⟨fun m hm => ?_, fun k hk hk' => ?_⟩
  · have : NeZero (1 + m) := ⟨by omega⟩
    exact H (1 + m) _ (h1 m hm)
  · obtain ⟨h, σ, h0, hd, ht, r⟩ := h2 k hk hk'
    exact ⟨h, σ, h0, hd, ht, H (k + 1) _ r⟩

/-- Corollary 6.6 and Remark 6.7 for the examples of Theorem 6.5 (ii), at scale `√κ_⋆` and at scale
`κ_aff`. -/
theorem sharp_steps_conditioning :
    ∃ a cdim c K₀ : ℝ, 0 < a ∧ 0 < cdim ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ((⌊a * K⌋₊ + 1 : ℕ) : ℝ) ≤ cdim * K ∧
      ∃ h σ : ℝ, 0 < h ∧ shellDev ⌊a * K⌋₊ h = 1 ∧ ShellTuned ⌊a * K⌋₊ h σ ∧
        ∀ m : ℕ, ConditioningRates c K (extendV m (shellV ⌊a * K⌋₊ h σ)) ∧
          SharpSteps c (extendV m (shellV ⌊a * K⌋₊ h σ))
            √(kappaRel (extendV m (shellV ⌊a * K⌋₊ h σ)) 1) ∧
          SharpSteps c (extendV m (shellV ⌊a * K⌋₊ h σ))
            (kappaAff (extendV m (shellV ⌊a * K⌋₊ h σ))) := by
  obtain ⟨a, cdim, c₀, K₁, ha, hcd, hc₀, hK₁, h⟩ := sharp_conditioning
  obtain ⟨c, K₂, hc, -, H⟩ := steps_of_conditioning c₀ hc₀
  refine ⟨a, cdim, c, max K₁ K₂, ha, hcd, hc₀.trans hc, le_max_of_le_left hK₁, fun K hK => ?_⟩
  obtain ⟨h1, h, σ, h0, hd, ht, -, -, r⟩ := h K ((le_max_left _ _).trans hK)
  refine ⟨h1, h, σ, h0, hd, ht, fun m => ?_⟩
  have : NeZero (⌊a * K⌋₊ + 1 + m) := ⟨by omega⟩
  exact H K ((le_max_right _ _).trans hK) _ _ (r m)

/-- Remark 6.7 in the first range: a fixed step `s` is unstable for all examples with large `K`. -/
theorem no_uniform_step_dimension {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C c : ℝ, 0 < C ∧ 1 ≤ c ∧ ∀ s : ℝ, 0 < s → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      (∀ m : ℕ, ((1 + m : ℕ) : ℝ) ≤ C * Real.log (Real.exp 1 * K) →
        DimensionRates c K (extendV m (bumpV √(Real.log K))) ∧
        ∀ u : Update, 1 ≤ specRad (linUpdate u (extendV m (bumpV √(Real.log K))) s)) ∧
      ∀ k : ℕ, C * Real.log (Real.exp 1 * K) ≤ ((k + 1 : ℕ) : ℝ) →
        ((k + 1 : ℕ) : ℝ) ≤ K ^ (1 - δ) →
          ∃ h σ : ℝ, 0 < h ∧ shellDev k h = δ / 4 * Real.log K ∧ ShellTuned k h σ ∧
            DimensionRates c K (shellV k h σ) ∧
            ∀ u : Update, 1 ≤ specRad (linUpdate u (shellV k h σ) s) := by
  obtain ⟨C, c, K₁, hC, hc, hK₁, H⟩ := sharp_steps_dimension hδ hδ'
  refine ⟨C, c, hC, hc, fun s hs => ⟨max K₁ (Real.exp (c / s)), le_max_of_le_left hK₁, fun K hK => ?_⟩⟩
  have hK1 := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have h1 : c / s ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 ((le_max_right _ _).trans hK)
  have hT (d : ℕ) : c / s < dimScale K d := by
    rw [dimScale, LocalSharpAux.log_exp_mul hK0]
    linarith [Real.sqrt_nonneg (d * (1 + Real.log K))]
  have hT0 (d : ℕ) : 0 < dimScale K d := lt_trans (by positivity) (hT d)
  obtain ⟨h2, h3⟩ := H K hK1
  refine ⟨fun m hm => ⟨(h2 m hm).1, unstable (h2 m hm).2 hs (hT0 _) (hT _)⟩, fun k hk hk' => ?_⟩
  obtain ⟨h, σ, h0, hd, ht, r, r'⟩ := h3 k hk hk'
  exact ⟨h, σ, h0, hd, ht, r, unstable r' hs (hT0 _) (hT _)⟩

/-- Remark 6.7 in the second range. -/
theorem no_uniform_step_conditioning :
    ∃ a c : ℝ, 0 < a ∧ 1 ≤ c ∧ ∀ s : ℝ, 0 < s → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ h σ : ℝ, 0 < h ∧ shellDev ⌊a * K⌋₊ h = 1 ∧ ShellTuned ⌊a * K⌋₊ h σ ∧
        ∀ m : ℕ, ConditioningRates c K (extendV m (shellV ⌊a * K⌋₊ h σ)) ∧
          ∀ u : Update, 1 ≤ specRad (linUpdate u (extendV m (shellV ⌊a * K⌋₊ h σ)) s) := by
  obtain ⟨a, _, c, K₁, ha, -, hc, hK₁, H⟩ := sharp_steps_conditioning
  have hc0 : 0 < c := by linarith
  refine ⟨a, c, ha, hc, fun s hs => ⟨max K₁ (c * (c / s + 1) ^ 2), le_max_of_le_left hK₁,
    fun K hK => ?_⟩⟩
  obtain ⟨-, h, σ, h0, hd, ht, r⟩ := H K ((le_max_left _ _).trans hK)
  refine ⟨h, σ, h0, hd, ht, fun m => ⟨(r m).1, ?_⟩⟩
  have h1 : 0 < c / s := by positivity
  have h2 : c / s + 1 ≤ √(kappaRel (extendV m (shellV ⌊a * K⌋₊ h σ)) 1) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (r m).1.kappa.1)
    rw [le_div_iff₀ hc0]; linarith [(le_max_right _ _).trans hK]
  exact unstable (r m).2.1 hs (by linarith) (by linarith)

/-- Corollary 6.6 and Remark 6.7 in the first range of Theorem 6.5. -/
theorem sharp_counts_dimension {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c K₀ : ℝ, 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ K ^ (1 - δ) →
      ∃ V : Vec d → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧ IsOptimal V (0, 1) ∧
        kappaRel V 1 ≤ K ∧ ∀ u : Update, SharpCounts c u V
          (Real.log (Real.exp 1 * K) + √(d * Real.log (Real.exp 1 * K))) := by
  obtain ⟨C, c, K₀, -, hc, hK₀, h⟩ := sharp_steps_dimension hδ hδ'
  refine ⟨c, K₀, hc, hK₀, fun K hK d hd hdK => ?_⟩
  suffices h' : ∃ V : Vec d → ℝ, DimensionRates c K V ∧ SharpSteps c V (dimScale K d) by
    obtain ⟨V, r, r'⟩ := h'
    exact ⟨V, r.smooth, r.curvature, r.optimal, r.kappa_le, r'.counts⟩
  rcases le_total (d : ℝ) (C * Real.log (Real.exp 1 * K)) with h1 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, d = 1 + m := ⟨d - 1, by have := NeZero.pos d; omega⟩
    exact ⟨_, (h K hK).1 m h1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
    obtain ⟨_, _, -, -, -, r⟩ := (h K hK).2 k h1 hdK
    exact ⟨_, r⟩

/-- Corollary 6.6 and Remark 6.7 in the second range, where the scale is `√κ_⋆ ≍ κ_aff`. -/
theorem sharp_counts_conditioning :
    ∃ cdim c K₀ : ℝ, 0 < cdim ∧ 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (d : ℕ) [NeZero d],
      cdim * K ≤ d → ∃ V : Vec d → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧ IsOptimal V (0, 1) ∧
        kappaRel V 1 ≤ K ∧ Comparable c (kappaRel V 1) K ∧
        ∀ u : Update, SharpCounts c u V √(kappaRel V 1) ∧ SharpCounts c u V (kappaAff V) := by
  obtain ⟨a, cdim, c, K₀, -, hcd, hc, hK₀, h⟩ := sharp_steps_conditioning
  refine ⟨cdim, c, K₀, hcd, hc, hK₀, fun K hK d _ hd => ?_⟩
  obtain ⟨h1, _, _, -, -, -, r⟩ := h K hK
  obtain ⟨m, rfl⟩ : ∃ m, d = ⌊a * K⌋₊ + 1 + m :=
    ⟨d - (⌊a * K⌋₊ + 1), by have : ⌊a * K⌋₊ + 1 ≤ d := by exact_mod_cast h1.trans hd
                            omega⟩
  obtain ⟨r, r1, r2⟩ := r m
  exact ⟨_, r.smooth, r.curvature, r.optimal, r.kappa_le, r.kappa,
    fun u => ⟨r1.counts u, r2.counts u⟩⟩

/-- Remark 6.7: in every dimension `d = 1 + m`, a fixed step is unstable for the bump examples with
large `K`. -/
theorem no_uniform_step_bump (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ u : Update,
      1 ≤ specRad (linUpdate u (extendV m (bumpV √(Real.log K))) s) := by
  have : NeZero (1 + m) := ⟨by omega⟩
  obtain ⟨c₀, K₁, hc₀, hK₁, h⟩ := bump_rates ((1 + m : ℕ) : ℝ)
  obtain ⟨c, K₂, hc, -, H⟩ := steps_of_dimension c₀ hc₀
  refine ⟨max (max K₁ K₂) (Real.exp (c / s)), fun K hK u => ?_⟩
  have hK' := (le_max_left _ _).trans hK
  have hK1 := (le_max_left _ _).trans hK'
  have hK0 : 0 < K := by linarith
  have hlog := logK_pos (hK₁.trans hK1)
  have r := (H K ((le_max_right _ _).trans hK') (1 + m) _
    (h K hK1 m (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog)).1).2
  have h1 : c / s ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 ((le_max_right _ _).trans hK)
  have hT : c / s < dimScale K (1 + m) := by
    rw [dimScale, LocalSharpAux.log_exp_mul hK0]
    linarith [Real.sqrt_nonneg (((1 + m : ℕ) : ℝ) * (1 + Real.log K))]
  exact unstable r hs (by linarith [dimScale_pos (hK₁.trans hK1) (1 + m)]) hT u

/-- Remark 6.7: no step is stable for all smooth targets, in any dimension. -/
theorem no_uniform_step (d : ℕ) [NeZero d] (u : Update) {h : ℝ} (hh : 0 < h) :
    ∃ V : Vec d → ℝ, ContDiff ℝ ∞ V ∧ UniformCurvature V ∧ IsOptimal V (0, 1) ∧
      1 ≤ specRad (linUpdate u V h) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = 1 + m := ⟨d - 1, by have := NeZero.pos d; omega⟩
  obtain ⟨K₀, H⟩ := no_uniform_step_bump m hh
  have hb : 2 ≤ √(Real.log (max K₀ (Real.exp 4))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.le_log_iff_exp_le (lt_max_of_lt_right (Real.exp_pos 4))]
    norm_num
  obtain ⟨hs, hV, ho, -, -⟩ := bump_potential hb
  obtain ⟨hs', hV', ho', -⟩ := extend_invariants m hs hV ho
  exact ⟨_, hs', hV', ho', H _ (le_max_left _ _) u⟩

end FisherRaoGVI
