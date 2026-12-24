module

public import FisherRaoGVI.Taylor
public import FisherRaoGVI.Stein
public import FisherRaoGVI.Spectral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! # Two-sided expansion of the expected potential and of the energy -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

namespace ExpansionAux

theorem act_apply (M : Mat d) (v : Vec d) (i : Fin d) : act M v i = ∑ j, M i j * v j := rfl

theorem act_continuous (M : Mat d) : Continuous (act M) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous

theorem act_add (M N : Mat d) (v : Vec d) : act (M + N) v = act M v + act N v := by
  simp [act]

theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {f : Vec d → E} (hf : Continuous f) (m : Vec d) (S : Mat d) :
    ∫ θ, f θ ∂law (m, S * Sᵀ) = ∫ z, f (m + act S z) ∂stdG d := by
  borelize E
  rw [law_factor, integral_map]
  · exact (continuous_const.add (act_continuous S)).aemeasurable
  · exact hf.aestronglyMeasurable

theorem gradient_continuous (h : Normalized V α β) : Continuous (gradient V) :=
  h.gradient_lipschitz.continuous

theorem fderiv_gradient_entry (h : Normalized V α β) (θ v : Vec d) (i : Fin d) :
    fderiv ℝ (fun x => gradient V x i) θ v = ∑ j, hess V θ i j * v j := by
  obtain ⟨L, hL, e⟩ := h.gradient_entry_hasFDerivAt θ v i
  rw [hL.fderiv, e]

scoped instance isProbabilityMeasure_law (a : Param d) : IsProbabilityMeasure (law a) := by
  unfold law; infer_instance

theorem integrable_hess (h : Normalized V α β) (i j : Fin d) (μ : Measure (Vec d))
    [IsFiniteMeasure μ] : Integrable (fun θ => hess V θ i j) μ :=
  Integrable.of_bound (h.hess_entry_continuous i j).aestronglyMeasurable β
    (.of_forall fun θ => h.hess_entry_bound θ i j)

theorem memLp_id : MemLp (fun z : Vec d => z) 2 (stdG d) :=
  (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 integrable_norm_sq

theorem memLp_affine (u : Vec d) (D : Mat d) : MemLp (fun z => u + act D z) 2 (stdG d) :=
  (memLp_const u).add ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).comp_memLp' memLp_id)

theorem memLp_gradient (h : Normalized V α β) (m : Vec d) (S : Mat d) :
    MemLp (fun z => gradient V (m + act S z)) 2 (stdG d) := by
  have hg : MemLp (fun z => ‖gradient V 0‖ + (Real.toNNReal β : ℝ) * ‖m + act S z‖) 2 (stdG d) :=
    (memLp_const ‖gradient V 0‖).add ((memLp_affine m S).norm.const_mul (Real.toNNReal β : ℝ))
  refine hg.of_le_mul (c := 1) ?_ (.of_forall fun z => ?_)
  · exact ((gradient_continuous h).comp
      (continuous_const.add (act_continuous S))).aestronglyMeasurable
  · have := h.gradient_lipschitz.dist_le_mul (m + act S z) 0
    rw [dist_eq_norm, dist_zero_right] at this
    have h2 := norm_le_norm_add_norm_sub' (gradient V (m + act S z)) (gradient V 0)
    rw [one_mul]
    exact (h2.trans (by linarith)).trans (le_abs_self _)

theorem integrable_inner {f g : Vec d → Vec d} (hf : MemLp f 2 (stdG d))
    (hg : MemLp g 2 (stdG d)) : Integrable (fun z => inner ℝ (f z) (g z)) (stdG d) :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.1.inner hg.1)
    (.of_forall fun z => norm_inner_le_norm (f z) (g z))

theorem integrable_pairing (h : Normalized V α β) (m u : Vec d) (S D : Mat d) :
    Integrable (fun z => inner ℝ (gradient V (m + act S z)) (u + act D z)) (stdG d) :=
  integrable_inner (memLp_gradient h m S) (memLp_affine u D)

theorem integrable_affine_sq (u : Vec d) (D : Mat d) :
    Integrable (fun z => ‖u + act D z‖ ^ 2) (stdG d) := (memLp_affine u D).integrable_norm_pow'

theorem integrable_V (h : Normalized V α β) (m : Vec d) (S : Mat d) :
    Integrable (fun z => V (m + act S z)) (stdG d) := by
  have hp : Integrable (fun z => inner ℝ (gradient V m) (0 + act S z)) (stdG d) :=
    integrable_inner (memLp_const _) (memLp_affine 0 S)
  have hs := integrable_affine_sq (0 : Vec d) S
  refine integrable_of_le_of_le
    (h.contDiff.continuous.comp (continuous_const.add (act_continuous S))).aestronglyMeasurable
    (.of_forall fun z => ?_) (.of_forall fun z => ?_)
    (((integrable_const (V m)).add hp).add (hs.const_mul (α / 2)))
    (((integrable_const (V m)).add hp).add (hs.const_mul (β / 2)))
  · simpa using h.taylor_lower m (m + act S z)
  · simpa using h.taylor_upper m (m + act S z)

end ExpansionAux

open ExpansionAux

theorem meanHess_isSymm (h : Normalized V α β) (a : Param d) : (meanHess V a).IsSymm := by
  ext i j
  exact integral_congr_ae (.of_forall fun θ => (h.hess_isSymm θ).apply i j)

namespace ExpansionAux

theorem inner_act_meanHess (h : Normalized V α β) (a : Param d) (v : Vec d) :
    inner ℝ v (act (meanHess V a) v) = ∫ θ, inner ℝ v (act (hess V θ) v) ∂law a := by
  simp only [PiLp.inner_apply, act_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_finsetSum]
    · simp [integral_mul_const, meanHess]
    · exact fun j _ => (integrable_hess h i j _).mul_const _
  · exact fun i _ => (integrable_finsetSum _ fun j _ =>
      (integrable_hess h i j _).mul_const _).mul_const _

theorem integrable_quad (h : Normalized V α β) (a : Param d) (v : Vec d) :
    Integrable (fun θ => inner ℝ v (act (hess V θ) v)) (law a) := by
  simp only [PiLp.inner_apply, act_apply, RCLike.inner_apply, conj_trivial]
  exact integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
      (integrable_hess h i j _).mul_const _).mul_const _

end ExpansionAux

/-- `α I ≼ H(a) ≼ β I`. -/
theorem meanHess_bounds (h : Normalized V α β) (a : Param d) :
    α • (1 : Mat d) ≤ meanHess V a ∧ meanHess V a ≤ β • (1 : Mat d) := by
  rw [smul_one_le_iff (meanHess_isSymm h a), le_smul_one_iff (meanHess_isSymm h a)]
  constructor <;> intro v <;> rw [inner_act_meanHess h]
  · have := integral_mono (integrable_const (α * ‖v‖ ^ 2)) (integrable_quad h a v)
      fun θ => (smul_one_le_iff (h.hess_isSymm θ)).1 (h.bounds θ).1 v
    simpa using this
  · have := integral_mono (integrable_quad h a v) (integrable_const (β * ‖v‖ ^ 2))
      fun θ => (le_smul_one_iff (h.hess_isSymm θ)).1 (h.bounds θ).2 v
    simpa using this

namespace ExpansionAux

/-- Stein's identity for the `i`-th gradient entry along `z ↦ m + S z`. -/
theorem stein_gradient (h : Normalized V α β) (m : Vec d) (S : Mat d) (i j : Fin d) :
    ∫ z : Vec d, gradient V (m + act S z) i * z j ∂stdG d =
      (meanHess V (m, S * Sᵀ) * S) i j := by
  have hA : ∀ z, HasFDerivAt (fun z => m + act S z) (Matrix.toEuclideanCLM (𝕜 := ℝ) S) z :=
    fun z => (Matrix.toEuclideanCLM (𝕜 := ℝ) S).hasFDerivAt.const_add m
  have hcd := h.gradient_entry_contDiff i
  have hD : ∀ z v, fderiv ℝ (fun z => gradient V (m + act S z) i) z v =
      ∑ k, hess V (m + act S z) i k * act S v k := fun z v => by
    have := ((hcd.differentiable one_ne_zero (m + act S z)).hasFDerivAt.comp z (hA z)).fderiv
    rw [← fderiv_gradient_entry h]
    exact congrArg (· v) this
  have hlip : ∀ z, ‖fderiv ℝ (fun z => gradient V (m + act S z) i) z‖ ≤
      (Real.toNNReal β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖₊ : NNReal) := fun z => by
    refine norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul fun x y => ?_)
    have h1 := h.gradient_lipschitz.dist_le_mul (m + act S x) (m + act S y)
    have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) S).lipschitz.dist_le_mul x y
    rw [dist_add_left] at h1
    rw [NNReal.coe_mul, mul_assoc]
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)))
    simp only [dist_eq_norm]
    exact PiLp.norm_apply_le (gradient V (m + act S x) - gradient V (m + act S y)) i
  have hs := stein (f := fun z => gradient V (m + act S z) i)
    (hcd.comp (contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff)) hlip j
  rw [hs]
  simp_rw [hD]
  rw [integral_finsetSum]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const]
    congr 1
    · exact (integral_law (h.hess_entry_continuous i k) m S).symm
    · simp [act_apply]
  · exact fun k _ => (Integrable.of_bound ((h.hess_entry_continuous i k).comp
      (continuous_const.add (act_continuous S))).aestronglyMeasurable β
      (.of_forall fun θ => h.hess_entry_bound _ i k)).mul_const _

end ExpansionAux

/-- Bonnet and Price in integrated form: for `X = m + S Z`,
`E⟪∇V(X), u + D Z⟫ = -⟪g, u⟫ + tr(Dᵀ H S)`. -/
theorem integral_gradient_pairing (h : Normalized V α β) (m u : Vec d) (S D : Mat d) :
    ∫ z : Vec d, inner ℝ (gradient V (m + act S z)) (u + act D z) ∂stdG d =
      -inner ℝ (score V (m, S * Sᵀ)) u + (Dᵀ * meanHess V (m, S * Sᵀ) * S).trace := by
  have hG := memLp_gradient h m S
  have hDz : MemLp (fun z => act D z) 2 (stdG d) := by simpa using memLp_affine 0 D
  simp_rw [inner_add_right]
  rw [integral_add (integrable_inner hG (memLp_const u)) (integrable_inner hG hDz)]
  congr 1
  · rw [score, integral_law (gradient_continuous h), inner_neg_left, neg_neg, real_inner_comm,
      ← integral_inner (hG.integrable one_le_two)]
    simp_rw [real_inner_comm u]
  · have hint : ∀ i j, Integrable (fun z : Vec d => gradient V (m + act S z) i * z j) (stdG d) :=
      fun i j => ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' memLp_id)
    have e : ∀ z : Vec d, inner ℝ (gradient V (m + act S z)) (act D z) =
        ∑ i, ∑ j, D i j * (gradient V (m + act S z) i * z j) := fun z => by
      simp only [PiLp.inner_apply, act_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    refine (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint i j).const_mul (D i j)).trans ?_
    have key : ∀ i, ∫ z : Vec d, ∑ j, D i j * (gradient V (m + act S z) i * z j) ∂stdG d =
        ∑ j, D i j * (meanHess V (m, S * Sᵀ) * S) i j := fun i =>
      (integral_finsetSum _ fun j _ => (hint i j).const_mul (D i j)).trans
        (Finset.sum_congr rfl fun j _ =>
          (integral_const_mul _ _).trans (congrArg _ (stein_gradient h m S i j)))
    rw [Finset.sum_congr rfl fun i _ => key i, Matrix.mul_assoc, Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]

namespace ExpansionAux

theorem shift_eq (m u z : Vec d) (S D : Mat d) :
    m + u + act (S + D) z - (m + act S z) = u + act D z := by
  rw [act_add]; abel

/-- The expectation of the second-order Taylor polynomial of `V` at `m + S Z`. -/
theorem integral_expansion (h : Normalized V α β) (c : ℝ) (m u : Vec d) (S D : Mat d) :
    ∫ z, (V (m + act S z) + inner ℝ (gradient V (m + act S z)) (u + act D z)
      + c / 2 * ‖u + act D z‖ ^ 2) ∂stdG d = ∫ θ, V θ ∂law (m, S * Sᵀ)
      - inner ℝ (score V (m, S * Sᵀ)) u + (Dᵀ * meanHess V (m, S * Sᵀ) * S).trace
      + c / 2 * (‖u‖ ^ 2 + frobSq D) := by
  refine (integral_add ((integrable_V h m S).add (integrable_pairing h m u S D))
    ((integrable_affine_sq u D).const_mul (c / 2))).trans ?_
  rw [integral_add' (integrable_V h m S) (integrable_pairing h m u S D), integral_const_mul, integral_norm_sq_affine,
    integral_gradient_pairing h, integral_law h.contDiff.continuous]
  ring

end ExpansionAux

theorem expected_upper (h : Normalized V α β) (m u : Vec d) (S D : Mat d) :
    ∫ θ, V θ ∂law (m + u, (S + D) * (S + D)ᵀ) ≤ ∫ θ, V θ ∂law (m, S * Sᵀ)
      - inner ℝ (score V (m, S * Sᵀ)) u + (Dᵀ * meanHess V (m, S * Sᵀ) * S).trace
      + β / 2 * (‖u‖ ^ 2 + frobSq D) := by
  rw [← integral_expansion h, integral_law h.contDiff.continuous]
  refine integral_mono (integrable_V h _ _) (((integrable_V h m S).add
    (integrable_pairing h m u S D)).add ((integrable_affine_sq u D).const_mul _)) fun z => ?_
  simpa only [shift_eq] using h.taylor_upper (m + act S z) (m + u + act (S + D) z)

theorem expected_lower (h : Normalized V α β) (m u : Vec d) (S D : Mat d) :
    ∫ θ, V θ ∂law (m, S * Sᵀ)
      - inner ℝ (score V (m, S * Sᵀ)) u + (Dᵀ * meanHess V (m, S * Sᵀ) * S).trace
      + α / 2 * (‖u‖ ^ 2 + frobSq D) ≤ ∫ θ, V θ ∂law (m + u, (S + D) * (S + D)ᵀ) := by
  rw [← integral_expansion h, integral_law h.contDiff.continuous]
  refine integral_mono (((integrable_V h m S).add
    (integrable_pairing h m u S D)).add ((integrable_affine_sq u D).const_mul _))
    (integrable_V h _ _) fun z => ?_
  simpa only [shift_eq] using h.taylor_lower (m + act S z) (m + u + act (S + D) z)

end FisherRaoGVI
