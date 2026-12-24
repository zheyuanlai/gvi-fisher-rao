module

public import FisherRaoGVI.Poincare
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Affine
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

/-! # Section 5: Monte Carlo estimators and Proposition 5.1 -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ}

/-- The two estimators of the mean update in (5.1). -/
inductive Estimator
  | plain
  | stl

/-- The law of a batch of `B` independent standard Gaussian vectors. -/
def batch (d B : ℕ) : Measure (Fin B → Vec d) := Measure.pi fun _ => stdG d

/-- The sample `X = m + C^{1/2} ξ`. -/
def samplePt (a : Param d) (z : Vec d) : Vec d := a.1 + act (CFC.sqrt a.2) z

/-- One term of the sum defining `ĝ`, without the sign. -/
def scoreTerm (e : Estimator) (V : Vec d → ℝ) (a : Param d) (z : Vec d) : Vec d :=
  match e with
  | .plain => gradient V (samplePt a z)
  | .stl => gradient V (samplePt a z) - act (CFC.sqrt a.2)⁻¹ z

/-- `ĝ_plain` and `ĝ_STL` in (5.1). -/
def scoreHat (e : Estimator) (V : Vec d → ℝ) (a : Param d) (ξ : Fin B → Vec d) : Vec d :=
  -((B : ℝ)⁻¹ • ∑ j, scoreTerm e V a (ξ j))

/-- `Ĥ` in (5.1). -/
def hessHat (V : Vec d → ℝ) (a : Param d) (ξ : Fin B → Vec d) : Mat d :=
  (B : ℝ)⁻¹ • ∑ j, hess V (samplePt a (ξ j))

/-- `(-C g, C H C - C)`, the Fisher–Rao gradient (2.5) with supplied `g` and `H`. -/
def gradOf (a : Param d) (g : Vec d) (H : Mat d) : Param d := (-act a.2 g, a.2 * H * a.2 - a.2)

/-- The sampling variance `𝖵(a)`. -/
def samplingVar (e : Estimator) (V : Vec d → ℝ) (B : ℕ) (a : Param d) : ℝ :=
  ∫ ξ : Fin B → Vec d,
    metricSq a (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).1
      (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).2
    ∂batch d B

/-- The Hessian variation `Ψ(a)`. -/
def hessVar (V : Vec d → ℝ) (a : Param d) : ℝ :=
  ∫ θ, frobSq (CFC.sqrt a.2 * (hess V θ - meanHess V a) * CFC.sqrt a.2) ∂law a

namespace SamplingAux

theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by simp [act]
theorem act_one (v : Vec d) : act (1 : Mat d) v = v := by simp [act]
theorem act_sub (A : Mat d) (v w : Vec d) : act A (v - w) = act A v - act A w := by simp [act]
theorem act_neg (A : Mat d) (v : Vec d) : act A (-v) = -act A v := by simp [act]
theorem act_smul (A : Mat d) (c : ℝ) (v : Vec d) : act A (c • v) = c • act A v := by simp [act]
theorem act_sum {ι : Type*} (A : Mat d) (s : Finset ι) (f : ι → Vec d) :
    act A (∑ i ∈ s, f i) = ∑ i ∈ s, act A (f i) := by simp [act]
theorem inner_act (A : Mat d) (u v : Vec d) : inner ℝ u (act A v) = inner ℝ (act Aᵀ u) v := by
  rw [real_inner_comm v]
  simp only [act, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

theorem isUnit_det_sqrt {C : Mat d} (hC : C.PosDef) : IsUnit (CFC.sqrt C).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef hC).isUnit

theorem sqrt_transpose {C : Mat d} (hC : C.PosDef) : (CFC.sqrt C)ᵀ = CFC.sqrt C :=
  posDef_isSymm (sqrt_posDef hC)

theorem normSq_eq {C : Mat d} (hC : C.PosDef) (g : Vec d) :
    inner ℝ g (act C g) = ∑ i, act (CFC.sqrt C) g i ^ 2 := by
  conv_lhs => rw [← sqrt_mul_sqrt hC]
  rw [act_mul, inner_act, sqrt_transpose hC, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]

theorem conj_inv {C : Mat d} (hC : C.PosDef) (H : Mat d) :
    (CFC.sqrt C)⁻¹ * (C * H * C) * (CFC.sqrt C)⁻¹ = CFC.sqrt C * H * CFC.sqrt C := by
  have hu := isUnit_det_sqrt hC
  have hRR := sqrt_mul_sqrt hC
  generalize CFC.sqrt C = R at *
  subst hRR
  rw [show R⁻¹ * (R * R * H * (R * R)) * R⁻¹ = (R⁻¹ * R) * (R * H * R) * (R * R⁻¹) by
    simp only [mul_assoc], Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, one_mul,
    mul_one]

theorem inner_mean {C : Mat d} (hC : C.PosDef) (g : Vec d) :
    inner ℝ (-act C g) (act C⁻¹ (-act C g)) = inner ℝ g (act C g) := by
  have hu : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit
  rw [act_neg, ← act_mul, Matrix.nonsing_inv_mul _ hu, act_one, inner_neg_neg, real_inner_comm]

theorem frobSq_neg (M : Mat d) : frobSq (-M) = frobSq M := by simp [frobSq]

theorem metricSq_sub {a : Param d} (ha : a.2.PosDef) (g₁ g₂ : Vec d) (H₁ H₂ : Mat d) :
    metricSq a (gradOf a g₁ H₁ - gradOf a g₂ H₂).1 (gradOf a g₁ H₁ - gradOf a g₂ H₂).2 =
      ∑ i, act (CFC.sqrt a.2) (g₁ - g₂) i ^ 2 +
        frobSq (CFC.sqrt a.2 * (H₁ - H₂) * CFC.sqrt a.2) / 2 := by
  have h1 : (gradOf a g₁ H₁ - gradOf a g₂ H₂).1 = -act a.2 (g₁ - g₂) := by
    simp only [gradOf, Prod.fst_sub, act_sub]; abel
  have h2 : (gradOf a g₁ H₁ - gradOf a g₂ H₂).2 = a.2 * (H₁ - H₂) * a.2 := by
    simp only [gradOf, Prod.snd_sub, mul_sub, sub_mul]; abel
  rw [metricSq, h1, h2, inner_mean ha, normSq_eq ha, conj_inv ha]

instance (d B : ℕ) : IsProbabilityMeasure (batch d B) := by unfold batch; infer_instance

theorem memLp_eval {f : Vec d → ℝ} (hf : MemLp f 2 (stdG d)) (k : Fin B) :
    MemLp (fun ξ : Fin B → Vec d => f (ξ k)) 2 (batch d B) :=
  hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin B => stdG d) k)

theorem memLp_avg {f : Vec d → ℝ} (hf : MemLp f 2 (stdG d)) (c : ℝ) :
    MemLp (fun ξ : Fin B → Vec d => (B : ℝ)⁻¹ * ∑ k, f (ξ k) - c) 2 (batch d B) :=
  ((memLp_finsetSum _ fun k _ => memLp_eval hf k).const_mul _).sub (memLp_const c)

/-- Averaging `B` independent samples divides the variance by `B`. -/
theorem integral_avg_sq {f : Vec d → ℝ} (hf : MemLp f 2 (stdG d)) (hB : 0 < B) :
    ∫ ξ : Fin B → Vec d, ((B : ℝ)⁻¹ * ∑ k, f (ξ k) - ∫ z, f z ∂stdG d) ^ 2 ∂batch d B =
      (B : ℝ)⁻¹ * ∫ z, (f z - ∫ w, f w ∂stdG d) ^ 2 ∂stdG d := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have hv := variance_sum_pi (μ := fun _ : Fin B => stdG d) (X := fun _ => f) fun _ => hf
  have hs : (∑ k : Fin B, fun ξ : Fin B → Vec d => f (ξ k)) = fun ξ => ∑ k, f (ξ k) := by
    ext ξ; simp
  have hsm : MemLp (fun ξ : Fin B → Vec d => ∑ k, f (ξ k)) 2 (batch d B) :=
    memLp_finsetSum _ fun k _ => memLp_eval hf k
  have hm : ∫ ξ : Fin B → Vec d, (B : ℝ)⁻¹ * ∑ k, f (ξ k) ∂batch d B = ∫ z, f z ∂stdG d := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (memLp_eval hf k).integrable one_le_two]
    have : ∀ k : Fin B, ∫ ξ : Fin B → Vec d, f (ξ k) ∂batch d B = ∫ z, f z ∂stdG d := fun k =>
      integral_comp_eval hf.1
    simp [this, hB']
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have h2 := variance_const_mul (B : ℝ)⁻¹ (fun ξ : Fin B → Vec d => ∑ k, f (ξ k)) (batch d B)
  rw [variance_eq_integral (hsm.const_mul _).aestronglyMeasurable.aemeasurable, hm] at h2
  rw [h2, batch, hv, variance_eq_integral hf.1.aemeasurable]
  field_simp

end SamplingAux

namespace SamplingAux

theorem integrable_sub_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) : Integrable (fun x => (f x - c) ^ 2) μ :=
  (hf.sub (memLp_const c)).integrable_sq

section potential

variable {U : Vec d → ℝ} {K : ℝ}

theorem gradient_entry (U : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    gradient U x i = fderiv ℝ U x (EuclideanSpace.single i 1) := by
  have : inner ℝ (gradient U x) (EuclideanSpace.single i 1) =
      fderiv ℝ U x (EuclideanSpace.single i 1) := by
    simp only [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← this, EuclideanSpace.inner_single_right]
  simp

theorem gradient_entry_contDiff (hU : ContDiff ℝ 2 U) (i : Fin d) :
    ContDiff ℝ 1 fun x => gradient U x i := by
  simp only [gradient_entry]
  exact (hU.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem hess_continuous (hU : ContDiff ℝ 2 U) (i j : Fin d) :
    Continuous fun z => hess U z i j := by
  have := (hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact (this.clm_apply continuous_const).clm_apply continuous_const

/-- The whitened centred term: `∇U(z) - δ z` entry by entry, `δ = 0` for plain, `δ = 1` for STL. -/
def term (U : Vec d → ℝ) (δ : ℝ) (i : Fin d) (z : Vec d) : ℝ := gradient U z i - δ * z i

theorem term_contDiff (hU : ContDiff ℝ 2 U) (δ : ℝ) (i : Fin d) : ContDiff ℝ 1 (term U δ i) :=
  (gradient_entry_contDiff hU i).sub
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i : Vec d →L[ℝ] ℝ).contDiff)

theorem fderiv_term (hU : ContDiff ℝ 2 U) (δ : ℝ) (i j : Fin d) (z : Vec d) :
    fderiv ℝ (term U δ i) z (EuclideanSpace.single j 1) =
      hess U z j i - δ * (1 : Mat d) j i := by
  have h1 : HasFDerivAt (fun z => fderiv ℝ U z (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ U) z).flip (EuclideanSpace.single i 1)) z := by
    simpa using ((hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      z).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) z)
  have h2 : HasFDerivAt (fun z : Vec d => δ * z i) (δ • (EuclideanSpace.proj (𝕜 := ℝ) i : Vec d →L[ℝ] ℝ)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Vec d →L[ℝ] ℝ).hasFDerivAt.const_mul δ
  have h3 := (h1.sub h2).congr_of_eventuallyEq (f₁ := term U δ i)
    (.of_forall fun x => by simp [term, gradient_entry])
  rw [h3.fderiv]
  simp [hess, Matrix.one_apply, eq_comm]

theorem fderiv_term_bound (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) (δ : ℝ)
    (i : Fin d) : ∃ K', ∀ z, ‖fderiv ℝ (term U δ i) z‖ ≤ K' := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 i i)
  refine ⟨_, fun z => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.opNorm_le
    (M := K + |δ|) (by positivity) fun j => ?_⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [fderiv_term hU, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add (hK _ _ _) ?_)
  rw [abs_mul, Matrix.one_apply]
  split_ifs <;> simp

theorem memLp_term (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) (δ : ℝ)
    (i : Fin d) : MemLp (term U δ i) 2 (stdG d) := by
  obtain ⟨K', h⟩ := fderiv_term_bound hU hK δ i
  exact (memLp_two_iff_integrable_sq (term_contDiff hU δ i).continuous.aestronglyMeasurable).2
    (integrable_sq_of_fderiv_bound (term_contDiff hU δ i) h)

theorem memLp_hess (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) (i j : Fin d) :
    MemLp (fun z => hess U z i j) 2 (stdG d) :=
  MemLp.of_bound (hess_continuous hU i j).aestronglyMeasurable K (.of_forall fun z => hK z i j)

theorem memLp_entry (i : Fin d) : MemLp (fun z : Vec d => z i) 2 (stdG d) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa [sq] using integrable_entry_mul i i)

theorem integral_term (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) (δ : ℝ)
    (i : Fin d) : ∫ z, term U δ i z ∂stdG d = ∫ z, gradient U z i ∂stdG d := by
  have h : Integrable (fun z => gradient U z i) (stdG d) :=
    ((memLp_term hU hK 0 i).integrable one_le_two).congr (.of_forall fun z => by simp [term])
  simp only [term]
  rw [integral_sub h ((integrable_entry i).const_mul δ), integral_const_mul, integral_entry]
  simp

theorem integrable_gradient (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) :
    Integrable (gradient U) (stdG d) := by
  refine Integrable.of_eval_piLp fun i => ?_
  exact ((memLp_term hU hK 0 i).integrable one_le_two).congr
    (.of_forall fun z => by simp [term])

theorem integral_gradient_eval (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K)
    (i : Fin d) : (∫ z, gradient U z ∂stdG d) i = ∫ z, gradient U z i ∂stdG d :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : Vec d →L[ℝ] ℝ).integral_comp_comm
    (integrable_gradient hU hK)).symm

/-- Bias and variance. -/
theorem integral_sub_const_sq {f : Vec d → ℝ} (hf : MemLp f 2 (stdG d)) (c : ℝ) :
    ∫ z, (f z - c) ^ 2 ∂stdG d =
      ∫ z, (f z - ∫ w, f w ∂stdG d) ^ 2 ∂stdG d + ((∫ w, f w ∂stdG d) - c) ^ 2 := by
  set m := ∫ w, f w ∂stdG d with hm
  have h1 := integrable_sub_sq hf m
  have h2 : Integrable (fun z => 2 * (m - c) * (f z - m)) (stdG d) :=
    ((hf.sub (memLp_const m)).integrable one_le_two).const_mul _
  have h3 : ∫ z, 2 * (m - c) * (f z - m) ∂stdG d = 0 := by
    rw [integral_const_mul, integral_sub (hf.integrable one_le_two) (integrable_const _), ← hm]
    simp
  calc _ = ∫ z, ((f z - m) ^ 2 + 2 * (m - c) * (f z - m) + (m - c) ^ 2) ∂stdG d := by
        congr 1; ext z; ring
    _ = _ := by
        refine (integral_add (h1.add h2) (integrable_const _)).trans ?_
        refine congrArg₂ (· + ·) ((integral_add h1 h2).trans ?_) (by simp)
        rw [h3, add_zero]

/-- The mean part, by the Poincaré inequality in each coordinate. -/
theorem sum_term_le (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) (δ : ℝ) :
    ∑ i, ∫ z, (term U δ i z - ∫ w, term U δ i w ∂stdG d) ^ 2 ∂stdG d ≤
      (∑ i, ∑ j, ∫ z, (hess U z i j - ∫ w, hess U w i j ∂stdG d) ^ 2 ∂stdG d) +
        ∑ i, ∑ j, ((∫ w, hess U w i j ∂stdG d) - δ * (1 : Mat d) i j) ^ 2 := by
  rw [Finset.sum_comm (f := fun i j => ∫ z, (hess U z i j - ∫ w, hess U w i j ∂stdG d) ^ 2 ∂stdG d),
    Finset.sum_comm (f := fun i j => ((∫ w, hess U w i j ∂stdG d) - δ * (1 : Mat d) i j) ^ 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨K', h⟩ := fderiv_term_bound hU hK δ i
  refine (gaussian_poincare (term_contDiff hU δ i) h).trans (le_of_eq ?_)
  simp only [fderiv_term hU]
  rw [integral_finsetSum _ fun j _ => integrable_sub_sq (memLp_hess hU hK j i) _,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => integral_sub_const_sq (memLp_hess hU hK j i) _

/-- Plain minus STL, one coordinate. -/
theorem term_sub (hU : ContDiff ℝ 2 U) (hK : ∀ z i j, |hess U z i j| ≤ K) (i : Fin d) :
    ∫ z, (term U 0 i z - ∫ w, term U 0 i w ∂stdG d) ^ 2 ∂stdG d -
      ∫ z, (term U 1 i z - ∫ w, term U 1 i w ∂stdG d) ^ 2 ∂stdG d =
      2 * ∫ z, hess U z i i ∂stdG d - 1 := by
  obtain ⟨K', h⟩ := fderiv_term_bound hU hK 0 i
  have hs := stein (term_contDiff hU 0 i) h i
  simp only [fderiv_term hU, zero_mul, sub_zero] at hs
  rw [integral_term hU hK 0, integral_term hU hK 1]
  set m := ∫ w, gradient U w i ∂stdG d
  have i1 : Integrable (fun z => term U 0 i z * z i) (stdG d) :=
    (memLp_term hU hK 0 i).integrable_mul (memLp_entry i)
  have i2 := integrable_entry_mul (d := d) i i
  have i3 := integrable_entry (d := d) i
  rw [← integral_sub (integrable_sub_sq (memLp_term hU hK 0 i) m)
    (integrable_sub_sq (memLp_term hU hK 1 i) m)]
  calc _ = ∫ z : Vec d, (2 * (term U 0 i z * z i) - 2 * m * z i - z i * z i) ∂stdG d := by
        congr 1; ext z; simp only [term]; ring
    _ = _ := by
        refine (integral_sub ((i1.const_mul 2).sub (i3.const_mul _)) i2).trans ?_
        refine congrArg₂ (· - ·) ((integral_sub (i1.const_mul 2) (i3.const_mul _)).trans ?_)
          (by rw [integral_entry_mul, if_pos rfl])
        rw [integral_const_mul, integral_const_mul, integral_entry, hs, mul_zero, sub_zero]

end potential

end SamplingAux

namespace SamplingAux

/-- The potential in the whitened coordinates `z ↦ m + C^{1/2} z`. -/
def whiten (V : Vec d → ℝ) (a : Param d) : Vec d → ℝ := pullV V (CFC.sqrt a.2) a.1

/-- The coefficient of the Gaussian score in the estimator. -/
def coef : Estimator → ℝ
  | .plain => 0
  | .stl => 1

theorem integrable_coord {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : Integrable f (stdG d)) (k : Fin B) :
    Integrable (fun ξ : Fin B → Vec d => f (ξ k)) (batch d B) :=
  integrable_comp_eval (μ := fun _ : Fin B => stdG d) hf

theorem integral_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec d → E}
    (hf : Integrable f (stdG d)) (k : Fin B) :
    ∫ ξ : Fin B → Vec d, f (ξ k) ∂batch d B = ∫ z, f z ∂stdG d :=
  integral_comp_eval (μ := fun _ : Fin B => stdG d) hf.1

theorem normalized (h : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := h.bounds
  exact ⟨α, β, h.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩

theorem law_zero_one : law ((0 : Vec d), (1 : Mat d)) = stdG d := multivariateGaussian_zero_one

instance (a : Param d) : IsProbabilityMeasure (law a) := by unfold law; infer_instance

theorem sqrt_conj {C : Mat d} (hC : C.PosDef) : (CFC.sqrt C)⁻¹ * C * ((CFC.sqrt C)⁻¹)ᵀ = 1 := by
  have hu := isUnit_det_sqrt hC
  have hRR := sqrt_mul_sqrt hC
  rw [Matrix.transpose_nonsing_inv, sqrt_transpose hC]
  generalize CFC.sqrt C = R at *
  subst hRR
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_nonsing_inv _ hu]

theorem pullA_self {a : Param d} (ha : a.2.PosDef) : pullA (CFC.sqrt a.2) a.1 a = (0, 1) := by
  rw [pullA, sqrt_conj ha, sub_self]
  simp [act]

theorem law_eq {a : Param d} (ha : a.2.PosDef) : law a = (stdG d).map (samplePt a) := by
  have := law_pullA (b := a.1) (isUnit_det_sqrt ha) ha
  rw [pullA_self ha, law_zero_one] at this
  exact this.symm

theorem samplePt_continuous (a : Param d) : Continuous (samplePt a) :=
  continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2)).continuous

theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {a : Param d} (ha : a.2.PosDef) {f : Vec d → E}
    (hf : Continuous f) : ∫ θ, f θ ∂law a = ∫ z, f (samplePt a z) ∂stdG d := by
  borelize E
  rw [law_eq ha, integral_map (samplePt_continuous a).aemeasurable hf.aestronglyMeasurable]

theorem whiten_contDiff (hV : UniformCurvature V) (a : Param d) : ContDiff ℝ 2 (whiten V a) :=
  hV.contDiff.comp
    (contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2) : Vec d →L[ℝ] Vec d).contDiff)

theorem hess_whiten (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (z : Vec d) :
    hess (whiten V a) z = CFC.sqrt a.2 * hess V (samplePt a z) * CFC.sqrt a.2 := by
  rw [whiten, hess_pullV hV.contDiff, sqrt_transpose ha, samplePt]

theorem gradient_whiten (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (z : Vec d) :
    gradient (whiten V a) z = act (CFC.sqrt a.2) (gradient V (samplePt a z)) := by
  rw [whiten, gradient_pullV hV.contDiff, sqrt_transpose ha, samplePt]

theorem whiten_bound (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    ∃ K, ∀ z i j, |hess (whiten V a) z i j| ≤ K := by
  obtain ⟨α, β, h⟩ := normalized hV
  set R := CFC.sqrt a.2 with hR
  obtain ⟨K, hK⟩ := Finite.exists_le
    fun p : Fin d × Fin d => ∑ l, (∑ k, |R p.1 k| * β) * |R l p.2|
  refine ⟨K, fun z i j => le_trans ?_ (hK (i, j))⟩
  rw [hess_whiten hV ha, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, Matrix.mul_apply]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.hess_entry_bound _ _ _) (abs_nonneg _)

theorem meanHess_whiten (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (i j : Fin d) :
    (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) i j =
      ∫ z, hess (whiten V a) z i j ∂stdG d := by
  have := meanHess_pull (b := a.1) (isUnit_det_sqrt ha) hV ha
  rw [pullA_self ha, sqrt_transpose ha] at this
  rw [← this, meanHess, law_zero_one]
  rfl

theorem score_whiten (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (e : Estimator)
    (i : Fin d) : act (CFC.sqrt a.2) (score V a) i =
      -∫ z, term (whiten V a) (coef e) i z ∂stdG d := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  have hU := whiten_contDiff hV a
  have := score_pull (b := a.1) (isUnit_det_sqrt ha) hV ha
  rw [pullA_self ha, sqrt_transpose ha] at this
  rw [← this, score, law_zero_one, integral_term hU hK, ← integral_gradient_eval hU hK]
  rfl

theorem act_scoreTerm (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (e : Estimator)
    (z : Vec d) (i : Fin d) :
    act (CFC.sqrt a.2) (scoreTerm e V a z) i = term (whiten V a) (coef e) i z := by
  rw [term, gradient_whiten hV ha]
  cases e with
  | plain => simp [scoreTerm, coef]
  | stl =>
    rw [scoreTerm, act_sub, ← act_mul, Matrix.mul_nonsing_inv _ (isUnit_det_sqrt ha), act_one]
    simp [coef]

theorem act_scoreHat (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (e : Estimator)
    (ξ : Fin B → Vec d) (i : Fin d) :
    act (CFC.sqrt a.2) (scoreHat e V a ξ - score V a) i =
      -((B : ℝ)⁻¹ * ∑ k, term (whiten V a) (coef e) i (ξ k) -
        ∫ z, term (whiten V a) (coef e) i z ∂stdG d) := by
  rw [act_sub, PiLp.sub_apply, score_whiten hV ha e, scoreHat, act_neg, act_smul, act_sum]
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    act_scoreTerm hV ha]
  ring

theorem conj_hessHat (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (ξ : Fin B → Vec d) (i j : Fin d) :
    (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2) i j =
      (B : ℝ)⁻¹ * ∑ k, hess (whiten V a) (ξ k) i j -
        ∫ z, hess (whiten V a) z i j ∂stdG d := by
  rw [mul_sub, sub_mul, Matrix.sub_apply, meanHess_whiten hV ha, hessHat, mul_smul_comm,
    smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  simp only [hess_whiten hV ha]

theorem integrand_eq (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (e : Estimator)
    (ξ : Fin B → Vec d) :
    metricSq a (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).1
      (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).2 =
    ∑ i, ((B : ℝ)⁻¹ * ∑ k, term (whiten V a) (coef e) i (ξ k) -
        ∫ z, term (whiten V a) (coef e) i z ∂stdG d) ^ 2 +
      frobSq (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2) / 2 := by
  rw [metricSq_sub ha]
  simp only [act_scoreHat hV ha, neg_sq]

theorem hessVar_eq (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    hessVar V a = ∑ i, ∑ j, ∫ z, (hess (whiten V a) z i j -
      ∫ w, hess (whiten V a) w i j ∂stdG d) ^ 2 ∂stdG d := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  have hU := whiten_contDiff hV a
  obtain ⟨α, β, h⟩ := normalized hV
  have hc : Continuous fun θ => hess V θ :=
    continuous_pi fun i => continuous_pi fun j => h.hess_entry_continuous i j
  have hi : ∀ i j, Integrable (fun z => (hess (whiten V a) z i j -
      ∫ w, hess (whiten V a) w i j ∂stdG d) ^ 2) (stdG d) := fun i j =>
    integrable_sub_sq (memLp_hess hU hK i j) _
  rw [hessVar, integral_law ha (by
    simp only [frobSq]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => Continuous.pow ?_ 2
    exact ((continuous_const.mul (hc.sub continuous_const)).mul continuous_const).matrix_elem i j)]
  simp only [frobSq, mul_sub, sub_mul, Matrix.sub_apply, meanHess_whiten hV ha,
    ← hess_whiten hV ha]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem integrable_cov (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) :
    Integrable (fun ξ : Fin B → Vec d =>
      frobSq (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2) / 2) (batch d B) := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  simp only [frobSq, conj_hessHat hV ha]
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (memLp_avg (memLp_hess (whiten_contDiff hV a) hK i j) _).integrable_sq).div_const 2

theorem integrable_mean (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (δ : ℝ)
    (i : Fin d) :
    Integrable (fun ξ : Fin B → Vec d => ((B : ℝ)⁻¹ * ∑ k, term (whiten V a) δ i (ξ k) -
        ∫ z, term (whiten V a) δ i z ∂stdG d) ^ 2) (batch d B) := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  exact (memLp_avg (memLp_term (whiten_contDiff hV a) hK δ i) _).integrable_sq

/-- The sum of the coordinate variances of the whitened mean term. -/
def meanVar (V : Vec d → ℝ) (a : Param d) (δ : ℝ) : ℝ :=
  ∑ i, ∫ z, (term (whiten V a) δ i z - ∫ w, term (whiten V a) δ i w ∂stdG d) ^ 2 ∂stdG d

theorem scoreTerm_eq (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (e : Estimator)
    (z : Vec d) : scoreTerm e V a z =
      act (CFC.sqrt a.2)⁻¹ (gradient (whiten V a) z - coef e • z) := by
  have : act (CFC.sqrt a.2) (scoreTerm e V a z) = gradient (whiten V a) z - coef e • z := by
    ext i
    rw [act_scoreTerm hV ha, term]
    simp
  rw [← this, ← act_mul, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt ha), act_one]

theorem scoreTerm_mean (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (e : Estimator) :
    Integrable (scoreTerm e V a) (stdG d) ∧ ∫ z, scoreTerm e V a z ∂stdG d = -score V a := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  have hU := whiten_contDiff hV a
  have hid : Integrable (fun z : Vec d => z) (stdG d) :=
    Integrable.of_eval_piLp fun i => integrable_entry i
  have hi : Integrable (fun z => gradient (whiten V a) z - coef e • z) (stdG d) :=
    (integrable_gradient hU hK).sub (hid.smul (coef e))
  have hs : Integrable (scoreTerm e V a) (stdG d) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2)⁻¹).integrable_comp hi).congr
      (.of_forall fun z => (scoreTerm_eq hV ha e z).symm)
  refine ⟨hs, ?_⟩
  have hinj : ∀ v w : Vec d, act (CFC.sqrt a.2) v = act (CFC.sqrt a.2) w → v = w := fun v w h => by
    have := congrArg (act (CFC.sqrt a.2)⁻¹) h
    rwa [← act_mul, ← act_mul, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt ha), act_one,
      act_one] at this
  refine hinj _ _ ?_
  ext i
  rw [act_neg, PiLp.neg_apply, score_whiten hV ha e, neg_neg]
  simp only [← act_scoreTerm hV ha]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i : Vec d →L[ℝ] ℝ).comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2))).integral_comp_comm hs).symm

end SamplingAux

open SamplingAux

/-- The metric norm of the exact gradient agrees with (2.5). -/
theorem metricSq_grad {a : Param d} (ha : a.2.PosDef) :
    metricSq a (gradOf a (score V a) (meanHess V a)).1 (gradOf a (score V a) (meanHess V a)).2 =
      gradNormSq V a := by
  have h3 := sqrt_conj ha
  rw [Matrix.transpose_nonsing_inv, sqrt_transpose ha] at h3
  rw [metricSq, gradNormSq, gradOf, inner_mean ha, mul_sub, sub_mul, conj_inv ha, h3,
    ← frobSq_neg, neg_sub]

theorem samplingVar_integrable (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d => metricSq a
      (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).1
      (gradOf a (scoreHat e V a ξ) (hessHat V a ξ) - gradOf a (score V a) (meanHess V a)).2)
      (batch d B) := by
  simp only [integrand_eq hV ha]
  exact (integrable_finsetSum _ fun i _ => integrable_mean hV ha _ i).add (integrable_cov hV ha)

theorem hessVar_integrable (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (W : Mat d) :
    Integrable (fun θ => frobSq (W * (hess V θ - meanHess V a) * W)) (law a) := by
  obtain ⟨α, β, h⟩ := normalized hV
  have hm : ∀ i j, MemLp (fun θ => (hess V θ - meanHess V a) i j) 2 (law a) := fun i j =>
    (MemLp.of_bound (h.hess_entry_continuous i j).aestronglyMeasurable β
      (.of_forall fun θ => h.hess_entry_bound θ i j)).sub (memLp_const (meanHess V a i j))
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => MemLp.integrable_sq ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact memLp_finsetSum _ fun l _ => memLp_finsetSum _ fun k _ =>
    ((hm k l).const_mul (W i k)).mul_const (W l j)

/-- Both mean estimators are unbiased. -/
theorem scoreHat_unbiased (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B)
    (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d => scoreHat e V a ξ) (batch d B) ∧
      ∫ ξ : Fin B → Vec d, scoreHat e V a ξ ∂batch d B = score V a := by
  obtain ⟨hs, hm⟩ := scoreTerm_mean hV ha e
  have hi : ∀ k : Fin B, Integrable (fun ξ : Fin B → Vec d => scoreTerm e V a (ξ k)) (batch d B) :=
    fun k => integrable_coord hs k
  have he : ∀ k : Fin B, ∫ ξ : Fin B → Vec d, scoreTerm e V a (ξ k) ∂batch d B = -score V a :=
    fun k => (integral_coord hs k).trans hm
  refine ⟨((integrable_finsetSum _ fun k _ => hi k).smul (B : ℝ)⁻¹).neg, ?_⟩
  have hB' : (B : ℝ) ≠ 0 := by positivity
  simp only [scoreHat]
  rw [integral_neg, integral_smul, integral_finsetSum _ fun k _ => hi k]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, neg_neg]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB', one_smul]

theorem hessHat_unbiased (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B)
    (i j : Fin d) :
    Integrable (fun ξ : Fin B → Vec d => hessHat V a ξ i j) (batch d B) ∧
      ∫ ξ : Fin B → Vec d, hessHat V a ξ i j ∂batch d B = meanHess V a i j := by
  obtain ⟨α, β, h⟩ := normalized hV
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have hs : Integrable (fun z => hess V (samplePt a z) i j) (stdG d) :=
    Integrable.of_bound ((h.hess_entry_continuous i j).comp
      (samplePt_continuous a)).aestronglyMeasurable β (.of_forall fun z => h.hess_entry_bound _ i j)
  have hi : ∀ k : Fin B,
      Integrable (fun ξ : Fin B → Vec d => hess V (samplePt a (ξ k)) i j) (batch d B) :=
    fun k => integrable_coord hs k
  have he : ∀ k : Fin B, ∫ ξ : Fin B → Vec d, hess V (samplePt a (ξ k)) i j ∂batch d B =
      meanHess V a i j := fun k =>
    (integral_coord hs k).trans (integral_law ha (h.hess_entry_continuous i j)).symm
  simp only [hessHat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine ⟨(integrable_finsetSum _ fun k _ => hi k).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
  simp [he, hB']

/-- The curvature bounds hold for every sample realization. -/
theorem hessHat_bounds {P : Mat d} {α β : ℝ} (h : CurvatureBounds V P α β) (hB : 0 < B)
    (a : Param d) (ξ : Fin B → Vec d) :
    α • P⁻¹ ≤ hessHat V a ξ ∧ hessHat V a ξ ≤ β • P⁻¹ := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have hc : ∀ M : Mat d, M = (B : ℝ)⁻¹ • ∑ _k : Fin B, M := fun M => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hB', one_smul]
  have hm : ∀ M N : Fin B → Mat d, (∀ k, M k ≤ N k) →
      (B : ℝ)⁻¹ • ∑ k, M k ≤ (B : ℝ)⁻¹ • ∑ k, N k := fun M N hMN => by
    rw [Matrix.le_iff, ← smul_sub, ← Finset.sum_sub_distrib]
    exact (Matrix.posSemidef_sum _ fun k _ => Matrix.le_iff.1 (hMN k)).smul (by positivity)
  constructor
  · rw [hc (α • P⁻¹)]
    exact hm _ _ fun k => (h _).1
  · rw [hc (β • P⁻¹)]
    exact hm _ _ fun k => (h _).2

/-- The covariance component contributes exactly `Ψ(a) / (2B)`. -/
theorem covariance_variance (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) :
    ∫ ξ : Fin B → Vec d,
      frobSq (CFC.sqrt a.2 * (hessHat V a ξ - meanHess V a) * CFC.sqrt a.2) / 2 ∂batch d B =
      hessVar V a / (2 * B) := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  have hU := whiten_contDiff hV a
  have hi : ∀ i j, Integrable (fun ξ : Fin B → Vec d =>
      ((B : ℝ)⁻¹ * ∑ k, hess (whiten V a) (ξ k) i j -
        ∫ z, hess (whiten V a) z i j ∂stdG d) ^ 2) (batch d B) := fun i j =>
    (memLp_avg (memLp_hess hU hK i j) _).integrable_sq
  simp only [frobSq, conj_hessHat hV ha]
  rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j,
    integral_avg_sq (memLp_hess hU hK _ _) hB, ← Finset.mul_sum]
  rw [← hessVar_eq hV ha]
  field_simp

namespace SamplingAux

/-- The variance splits into its mean part and its covariance part. -/
theorem samplingVar_eq (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B)
    (e : Estimator) :
    samplingVar e V B a = (B : ℝ)⁻¹ * meanVar V a (coef e) + hessVar V a / (2 * B) := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  rw [samplingVar]
  simp only [integrand_eq hV ha]
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_mean hV ha _ i)
    (integrable_cov hV ha), covariance_variance hV ha hB,
    integral_finsetSum _ fun i _ => integrable_mean hV ha _ i, meanVar, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    integral_avg_sq (memLp_term (whiten_contDiff hV a) hK _ i) hB

theorem meanVar_nonneg (V : Vec d → ℝ) (a : Param d) (δ : ℝ) : 0 ≤ meanVar V a δ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem meanVar_le (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (δ : ℝ) :
    meanVar V a δ ≤ hessVar V a +
      frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - δ • 1) := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  rw [hessVar_eq hV ha, frobSq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, meanHess_whiten hV ha]
  exact sum_term_le (whiten_contDiff hV a) hK δ

end SamplingAux

/-- Proposition 5.1, plain estimator. -/
theorem samplingVar_plain_le (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) :
    samplingVar .plain V B a ≤
      (B : ℝ)⁻¹ * (frobSq (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + 3 / 2 * hessVar V a) := by
  have h := mul_le_mul_of_nonneg_left (meanVar_le hV ha 0) (by positivity : (0 : ℝ) ≤ (B : ℝ)⁻¹)
  rw [zero_smul, sub_zero] at h
  rw [samplingVar_eq hV ha hB, coef]
  refine (add_le_add_left h _).trans (le_of_eq ?_)
  field_simp
  ring

/-- Proposition 5.1, STL estimator. -/
theorem samplingVar_stl_le (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) :
    samplingVar .stl V B a ≤
      (B : ℝ)⁻¹ * (frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) + 3 / 2 * hessVar V a) := by
  have h := mul_le_mul_of_nonneg_left (meanVar_le hV ha 1) (by positivity : (0 : ℝ) ≤ (B : ℝ)⁻¹)
  rw [one_smul, ← frobSq_neg, neg_sub] at h
  rw [samplingVar_eq hV ha hB, coef]
  refine (add_le_add_left h _).trans (le_of_eq ?_)
  field_simp
  ring

/-- Proposition 5.1, the variance identity. -/
theorem samplingVar_sub (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef) (hB : 0 < B) :
    samplingVar .plain V B a - samplingVar .stl V B a =
      (2 * (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2).trace - d) / B := by
  obtain ⟨K, hK⟩ := whiten_bound hV ha
  have h : meanVar V a 0 - meanVar V a 1 =
      2 * (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2).trace - d := by
    rw [meanVar, meanVar, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => term_sub (whiten_contDiff hV a) hK i,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.trace]
    simp [meanHess_whiten hV ha]
  rw [samplingVar_eq hV ha hB, samplingVar_eq hV ha hB, coef, coef, ← h]
  field_simp
  ring

/-- The lower bound behind the two-sided estimate at equilibrium. -/
theorem hessVar_le_samplingVar (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) (e : Estimator) : hessVar V a / (2 * B) ≤ samplingVar e V B a := by
  rw [samplingVar_eq hV ha hB]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (meanVar_nonneg V a _))

end FisherRaoGVI
