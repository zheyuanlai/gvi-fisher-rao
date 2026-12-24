module

public import FisherRaoGVI.Stein
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

/-! # The Gaussian Poincaré inequality for `C¹` functions with bounded derivative -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace FisherRaoGVI

variable {d : ℕ}

namespace PoincareAux

theorem growth {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) (z : Vec d) : |f z| ≤ |f 0| + K * ‖z‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hK x) (Set.mem_univ 0)
    (Set.mem_univ z)
  simp only [Real.norm_eq_abs, sub_zero] at this
  linarith [abs_sub_abs_le_abs_sub (f z) (f 0)]

/-- Continuous functions of quadratic growth are integrable for the product Gaussian. -/
theorem integrable_quad {G : Vec d × Vec d → ℝ} (hG : Continuous G) {C : ℝ}
    (h : ∀ p, |G p| ≤ C * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :
    Integrable G ((stdG d).prod (stdG d)) := by
  refine Integrable.mono' (g := fun p => C * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ?_
    hG.aestronglyMeasurable (.of_forall h)
  exact (((integrable_const 1).add (integrable_norm_sq.comp_fst _)).add
    (integrable_norm_sq.comp_snd _)).const_mul C

theorem integral_comp_rotation {G : Vec d × Vec d → ℝ} (hG : Continuous G) (θ : ℝ) :
    ∫ p, G (ContinuousLinearMap.rotation θ p) ∂(stdG d).prod (stdG d) =
      ∫ p, G p ∂(stdG d).prod (stdG d) := by
  have h := IsGaussian.map_rotation_eq_self (μ := stdG d) integral_id_stdGaussian θ
  conv_rhs => rw [← h]
  exact (integral_map (by fun_prop) hG.aestronglyMeasurable).symm

/-- The Gaussian interpolation. -/
noncomputable def phi (f : Vec d → ℝ) (θ : ℝ) : ℝ :=
  ∫ p, f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2) ∂(stdG d).prod (stdG d)

theorem norm_comb_le (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (x y : Vec d) :
    ‖c • x + s • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem bound_aux {A K a b x y : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ (A + K) * (1 + a + b)) (hy : |y| ≤ (A + K) * (1 + a + b)) :
    |x * y| ≤ 3 * (A + K) ^ 2 * (1 + a ^ 2 + b ^ 2) := by
  rw [abs_mul]
  calc |x| * |y| ≤ ((A + K) * (1 + a + b)) * ((A + K) * (1 + a + b)) :=
        mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ = (A + K) ^ 2 * (1 + a + b) ^ 2 := by ring
    _ ≤ (A + K) ^ 2 * (3 * (1 + a ^ 2 + b ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]
    _ = _ := by ring

theorem f_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) (p : Vec d × Vec d) {u : Vec d} (hu : ‖u‖ ≤ ‖p.1‖ + ‖p.2‖) :
    |f u| ≤ (|f 0| + K) * (1 + ‖p.1‖ + ‖p.2‖) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have h1 := growth hf hK u
  have h2 := mul_le_mul_of_nonneg_left hu hK0
  have h3 := mul_nonneg (abs_nonneg (f 0)) (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
  nlinarith

theorem df_le {f : Vec d → ℝ} {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) (p : Vec d × Vec d) (u : Vec d) {w : Vec d}
    (hw : ‖w‖ ≤ ‖p.1‖ + ‖p.2‖) :
    |fderiv ℝ f u w| ≤ (|f 0| + K) * (1 + ‖p.1‖ + ‖p.2‖) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have h1 := (fderiv ℝ f u).le_of_opNorm_le (hK u) w
  rw [Real.norm_eq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left hw hK0
  have h3 := mul_nonneg (abs_nonneg (f 0)) (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
  nlinarith [abs_nonneg (f 0)]

theorem hasDerivAt_phi {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) (θ : ℝ) :
    HasDerivAt (phi f) (∫ p, f p.1 * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
      (-Real.sin θ • p.1 + Real.cos θ • p.2) ∂(stdG d).prod (stdG d)) θ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hc : Continuous f := hf.continuous
  have hc' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hn (p : Vec d × Vec d) : ‖p.1‖ ≤ ‖p.1‖ + ‖p.2‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hU (θ : ℝ) (p : Vec d × Vec d) :
      ‖Real.cos θ • p.1 + Real.sin θ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ :=
    norm_comb_le _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) _ _
  have hW (θ : ℝ) (p : Vec d × Vec d) :
      ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ :=
    norm_comb_le _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ) _ _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun θ (p : Vec d × Vec d) => f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2))
    (F' := fun θ (p : Vec d × Vec d) => f p.1 * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
      (-Real.sin θ • p.1 + Real.cos θ • p.2))
    (bound := fun p : Vec d × Vec d => 3 * (|f 0| + K) ^ 2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    Filter.univ_mem (.of_forall fun θ => ?_) ?_ ?_ (.of_forall fun p θ _ => ?_) ?_
    (.of_forall fun p θ _ => ?_)).2
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact integrable_quad (by fun_prop) fun p => bound_aux (abs_nonneg _) hK0 (norm_nonneg _)
      (norm_nonneg _) (f_le hf hK p (hn p)) (f_le hf hK p (hU θ p))
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact bound_aux (abs_nonneg _) hK0 (norm_nonneg _)
      (norm_nonneg _) (f_le hf hK p (hn p)) (df_le hK p _ (hW θ p))
  · exact integrable_quad (by fun_prop) fun p => (abs_of_nonneg (by positivity)).le
  · refine HasDerivAt.const_mul (f p.1) ?_
    have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ • p.1 + Real.sin θ • p.2)
        (-Real.sin θ • p.1 + Real.cos θ • p.2) θ :=
      ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ h1

/-- Change of variables in the derivative. -/
theorem deriv_rot {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ) :
    ∫ p, f p.1 * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
      (-Real.sin θ • p.1 + Real.cos θ • p.2) ∂(stdG d).prod (stdG d) =
    ∫ q, f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * fderiv ℝ f q.1 q.2
      ∂(stdG d).prod (stdG d) := by
  have hc : Continuous f := hf.continuous
  have hc' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  rw [← integral_comp_rotation (G := fun q : Vec d × Vec d =>
    f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * fderiv ℝ f q.1 q.2) (by fun_prop) θ]
  congr 1; ext p
  simp only [ContinuousLinearMap.rotation_apply]
  congr 2
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (-p.1 i) * Real.cos_sq_add_sin_sq θ

/-- Stein's identity in the second variable. -/
theorem stein_snd {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) (c s : ℝ) (u : Vec d) (j : Fin d) :
    ∫ w : Vec d, f (c • u + s • w) * w j ∂stdG d =
      ∫ w : Vec d, s * fderiv ℝ f (c • u + s • w) (EuclideanSpace.single j 1) ∂stdG d := by
  have hd (w : Vec d) : HasFDerivAt (fun w : Vec d => f (c • u + s • w))
      (s • fderiv ℝ f (c • u + s • w)) w := by
    have h1 : HasFDerivAt (fun w : Vec d => c • u + s • w)
        (s • ContinuousLinearMap.id ℝ (Vec d)) w :=
      ((hasFDerivAt_id w).const_smul s).const_add (c • u)
    refine ((hf.differentiable one_ne_zero _).hasFDerivAt.comp w h1).congr_fderiv ?_
    ext v; simp
  have := stein (f := fun w : Vec d => f (c • u + s • w)) (hf.comp (by fun_prop))
    (K := |s| * K) (fun w => ?_) j
  · rw [this]; congr 1; ext w; rw [(hd w).fderiv]; simp
  · rw [(hd w).fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)

theorem deriv_ge {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    -Real.sin θ * ∫ z, ∑ j, fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2 ∂stdG d ≤
      ∫ q, f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * fderiv ℝ f q.1 q.2
        ∂(stdG d).prod (stdG d) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hc : Continuous f := hf.continuous
  have hc' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hb (j : Fin d) (z : Vec d) : |fderiv ℝ f z (EuclideanSpace.single j 1)| ≤ K := by
    simpa using (fderiv ℝ f z).le_of_opNorm_le (hK z) (EuclideanSpace.single j 1)
  have hsq (j : Fin d) (z : Vec d) : |fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2| ≤ K ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb j z) 2
  have hI (j : Fin d) :
      Integrable (fun z => fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2) (stdG d) :=
    (integrable_const (K ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall (hsq j))
  have hexp (q : Vec d × Vec d) :
      f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * fderiv ℝ f q.1 q.2 =
      ∑ j, f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * q.2 j *
        fderiv ℝ f q.1 (EuclideanSpace.single j 1) := by
    have : q.2 = ∑ j, q.2 j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    calc _ = f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) *
          fderiv ℝ f q.1 (∑ j, q.2 j • EuclideanSpace.single j (1 : ℝ)) := by rw [← this]
      _ = _ := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_assoc]
  have hU (q : Vec d × Vec d) :
      ‖Real.cos θ • q.1 + (-Real.sin θ) • q.2‖ ≤ ‖q.1‖ + ‖q.2‖ :=
    norm_comb_le _ _ (Real.abs_cos_le_one θ) (by rw [abs_neg]; exact Real.abs_sin_le_one θ) _ _
  have hI1 (j : Fin d) : Integrable (fun q : Vec d × Vec d =>
      f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * q.2 j *
        fderiv ℝ f q.1 (EuclideanSpace.single j 1)) ((stdG d).prod (stdG d)) := by
    refine integrable_quad (C := 3 * (|f 0| + (K + 1)) ^ 2 * K) (by fun_prop) fun q => ?_
    rw [abs_mul]
    have hj : |q.2 j| ≤ ‖q.2‖ := PiLp.norm_apply_le q.2 j
    have h1 := f_le hf (fun z => (hK z).trans (le_add_of_nonneg_right zero_le_one)) q (hU q)
    have h2 : |q.2 j| ≤ (|f 0| + (K + 1)) * (1 + ‖q.1‖ + ‖q.2‖) := by
      have := mul_nonneg (add_nonneg (abs_nonneg (f 0)) hK0)
        (add_nonneg (add_nonneg zero_le_one (norm_nonneg q.1)) (norm_nonneg q.2))
      nlinarith [norm_nonneg q.1]
    have h3 := bound_aux (abs_nonneg (f 0)) (by positivity) (norm_nonneg q.1) (norm_nonneg q.2)
      h1 h2
    calc _ ≤ (3 * (|f 0| + (K + 1)) ^ 2 * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) * K :=
          mul_le_mul h3 (hb j _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hI2 (j : Fin d) : Integrable (fun q : Vec d × Vec d =>
      -Real.sin θ * fderiv ℝ f (Real.cos θ • q.1 + (-Real.sin θ) • q.2)
        (EuclideanSpace.single j 1) * fderiv ℝ f q.1 (EuclideanSpace.single j 1))
      ((stdG d).prod (stdG d)) := by
    refine (integrable_const (1 * K * K)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have := Real.abs_sin_le_one θ
    have := hb j (Real.cos θ • q.1 + (-Real.sin θ) • q.2)
    have := hb j q.1
    gcongr
  have hI3 (j : Fin d) : Integrable (fun q : Vec d × Vec d =>
      fderiv ℝ f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) (EuclideanSpace.single j 1) ^ 2)
      ((stdG d).prod (stdG d)) :=
    (integrable_const (K ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun q => hsq j _)
  have hI4 (j : Fin d) : Integrable (fun q : Vec d × Vec d =>
      fderiv ℝ f q.1 (EuclideanSpace.single j 1) ^ 2) ((stdG d).prod (stdG d)) :=
    (hI j).comp_fst _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ => hI j, integral_finsetSum _ fun j _ => hI1 j, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e1 : ∫ q : Vec d × Vec d, fderiv ℝ f q.1 (EuclideanSpace.single j 1) ^ 2
      ∂(stdG d).prod (stdG d) = ∫ z, fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2 ∂stdG d := by
    rw [integral_fun_fst (fun z => fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2)]; simp
  have e2 : ∫ q : Vec d × Vec d,
      fderiv ℝ f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) (EuclideanSpace.single j 1) ^ 2
      ∂(stdG d).prod (stdG d) = ∫ z, fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2 ∂stdG d := by
    rw [← e1, ← integral_comp_rotation (G := fun q : Vec d × Vec d =>
      fderiv ℝ f q.1 (EuclideanSpace.single j 1) ^ 2) (by fun_prop) (-θ)]
    simp [ContinuousLinearMap.rotation_apply]
  calc -Real.sin θ * ∫ z, fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2 ∂stdG d
      = ∫ q : Vec d × Vec d, -Real.sin θ / 2 *
          (fderiv ℝ f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) (EuclideanSpace.single j 1) ^ 2 +
            fderiv ℝ f q.1 (EuclideanSpace.single j 1) ^ 2) ∂(stdG d).prod (stdG d) := by
        rw [integral_const_mul, integral_add (hI3 j) (hI4 j), e1, e2]; ring
    _ ≤ ∫ q : Vec d × Vec d, -Real.sin θ *
          fderiv ℝ f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) (EuclideanSpace.single j 1) *
            fderiv ℝ f q.1 (EuclideanSpace.single j 1) ∂(stdG d).prod (stdG d) := by
        refine integral_mono (((hI3 j).add (hI4 j)).const_mul _) (hI2 j) fun q => ?_
        nlinarith [mul_nonneg hθ (sq_nonneg
          (fderiv ℝ f (Real.cos θ • q.1 + (-Real.sin θ) • q.2) (EuclideanSpace.single j 1) -
            fderiv ℝ f q.1 (EuclideanSpace.single j 1)))]
    _ = _ := by
        rw [integral_prod _ (hI2 j), integral_prod _ (hI1 j)]
        congr 1; ext u
        dsimp only
        rw [integral_mul_const, integral_mul_const, stein_snd hf hK]

end PoincareAux

open PoincareAux in
theorem integrable_sq_of_fderiv_bound {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) : Integrable (fun z => f z ^ 2) (stdG d) := by
  have hc : Continuous f := hf.continuous
  refine (((integrable_const (2 * |f 0| ^ 2)).add
    (integrable_norm_sq.const_mul (2 * K ^ 2)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => ?_)
  have h := pow_le_pow_left₀ (abs_nonneg _) (growth hf hK z) 2
  rw [Real.norm_eq_abs, abs_pow]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f 0| - K * ‖z‖)]

open PoincareAux in
theorem gaussian_poincare {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ f z‖ ≤ K) :
    ∫ z, (f z - ∫ w, f w ∂stdG d) ^ 2 ∂stdG d ≤
      ∫ z, ∑ j, fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2 ∂stdG d := by
  have hc : Continuous f := hf.continuous
  have hI2 := integrable_sq_of_fderiv_bound hf hK
  have hI1 : Integrable f (stdG d) :=
    ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 hI2).integrable one_le_two
  set D := ∫ z, ∑ j, fderiv ℝ f z (EuclideanSpace.single j 1) ^ 2 ∂stdG d with hD
  set m := ∫ w, f w ∂stdG d with hm
  have h0 : phi f 0 = ∫ z, f z ^ 2 ∂stdG d := by
    simp only [phi, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, ← sq]
    rw [integral_fun_fst (fun z => f z ^ 2)]; simp
  have h1 : phi f (Real.pi / 2) = m ^ 2 := by
    simp only [phi, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]
    rw [integral_prod_mul, sq]
  have hψ (θ : ℝ) := (hasDerivAt_phi hf hK θ).sub ((Real.hasDerivAt_cos θ).mul_const D)
  have hmono : MonotoneOn (fun θ => phi f θ - Real.cos θ * D) (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ _ => (hψ θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hψ θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hs : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    refine le_of_le_of_eq ?_ (hψ θ).deriv.symm
    rw [deriv_rot hf]
    linarith [deriv_ge hf hK hs]
  have hle := hmono (Set.left_mem_Icc.2 (by positivity)) (Set.right_mem_Icc.2 (by positivity))
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  simp only [h0, h1, Real.cos_zero, Real.cos_pi_div_two, one_mul, zero_mul, sub_zero] at hle
  have hvar : ∫ z, (f z - m) ^ 2 ∂stdG d = (∫ z, f z ^ 2 ∂stdG d) - m ^ 2 := by
    calc _ = ∫ z, (f z ^ 2 - 2 * m * f z + m ^ 2) ∂stdG d := by congr 1; ext z; ring
      _ = _ := by
        have hI3 : Integrable (fun z => f z ^ 2 - 2 * m * f z) (stdG d) :=
          hI2.sub (hI1.const_mul _)
        rw [integral_add hI3 (integrable_const _),
          integral_sub hI2 (hI1.const_mul _), integral_const_mul, ← hm]
        simp; ring
  linarith

end FisherRaoGVI
