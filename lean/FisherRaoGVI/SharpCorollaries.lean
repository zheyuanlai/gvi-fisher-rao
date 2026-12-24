module

public import FisherRaoGVI.LocalSharp
public import FisherRaoGVI.FixedStepSharp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic

/-! # Corollary 6.6: from spectral bounds to iteration counts, used in `SharpRates` -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-- The conclusions of Corollary 6.6 and Remark 6.7 for one update and one potential, at scale `T`:
the best deficit is `≍ T⁻²`, every stable step is `O(T⁻¹)`, every stable step needs
`≳ T² log (1/ε)` iterations in the worst direction, and some stable step achieves `≲ T² log (1/ε)`. -/
structure SharpCounts {d : ℕ} (c : ℝ) (u : Update) (V : Vec d → ℝ) (T : ℝ) : Prop where
  deficit : Comparable c (1 - bestRate u V) (T ^ 2)⁻¹
  step : ∀ h : ℝ, 0 < h → specRad (linUpdate u V h) < 1 → h ≤ c / T
  lower : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ h : ℝ, 0 < h → specRad (linUpdate u V h) < 1 → ∀ n : ℕ,
    (∀ ξ, updateNorm u h ((linUpdate u V h ^ n) ξ) ≤ ε * updateNorm u h ξ) →
      T ^ 2 * Real.log (1 / ε) / c ≤ n
  upper : ∃ h : ℝ, 0 < h ∧ specRad (linUpdate u V h) < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ n : ℕ,
    c * (T ^ 2 * Real.log (1 / ε)) ≤ n →
      ∀ ξ, updateNorm u h ((linUpdate u V h ^ n) ξ) ≤ ε * updateNorm u h ξ

namespace SharpCorollariesAux

open MeasureTheory ProbabilityTheory

/-- Matching bounds on both extreme eigenvalues at a large scale `T` give every count. -/
theorem counts_of_sharp (c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ c : ℝ, c₀ ≤ c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) → ∀ T : ℝ, c ≤ T → Comparable c₀ (gammaStar V)⁻¹ T →
        Comparable c₀ (lambdaStar V) T → ∀ u : Update, SharpCounts c u V T := by
  obtain ⟨c₁, hc₁, hdef⟩ := deficit_of_sharp hc₀
  obtain ⟨c₂, hc₂, hstep⟩ := stable_step_le
  obtain ⟨c₃, hc₃, hcount⟩ := iteration_count
  have p1 : 0 ≤ c₂ * c₀ := by positivity
  have p2 : 0 ≤ c₃ * c₀ ^ 2 := by positivity
  have p3 : c₀ ≤ c₂ * c₀ := le_mul_of_one_le_left (by linarith) hc₂
  refine ⟨c₁ + c₂ * c₀ + c₃ * c₀ ^ 2, by linarith, fun d _ V hV ho T hT hg hl u => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = c₁ + c₂ * c₀ + c₃ * c₀ ^ 2 := ⟨_, rfl⟩
  rw [← hc] at hT ⊢
  have hc0 : 0 < c := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hγ := (gammaStar_le_one hV ho).1
  have hΛ := (gammaStar_le_one hV ho).2.2
  have hΛ0 : 0 < lambdaStar V := by linarith
  have hdef' := hdef d V hV ho T hT0 hg hl u
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hl1, hl2⟩ := hl
  have hTc : 0 < T / c₀ := by positivity
  -- the condition number is comparable to `T²`
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = lambdaStar V / gammaStar V := ⟨_, rfl⟩
  have hχ1 : T ^ 2 ≤ c₀ ^ 2 * χ := by
    have := mul_le_mul hl1 hg1 hTc.le hΛ0.le
    rw [← div_eq_mul_inv, ← hχ, div_mul_div_comm, div_le_iff₀ (by positivity)] at this
    linarith
  have hχ2 : χ ≤ c₀ ^ 2 * T ^ 2 := by
    have := mul_le_mul hl2 hg2 (inv_pos.2 hγ).le (by positivity)
    rw [← div_eq_mul_inv, ← hχ] at this
    linarith
  have hχc : c₃ ≤ χ := by
    have h1 : T ≤ T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hT0.le hT1
    have h2 : c₀ ^ 2 * c₃ ≤ c₀ ^ 2 * χ := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcount' := hcount d V hV ho (hχ ▸ hχc) u
  rw [← hχ] at hcount'
  refine ⟨⟨?_, ?_⟩, fun h h0 hs => ?_, fun ε hε hε' h h0 hs n hn => ?_, ?_⟩
  · refine le_trans ?_ hdef'.1
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · exact hdef'.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine (hstep d V hV ho u h h0 hs).trans ?_
    rw [div_le_div_iff₀ hΛ0 hT0]
    rw [div_le_iff₀ (by linarith)] at hl1
    calc c₂ * T ≤ c₂ * (lambdaStar V * c₀) := mul_le_mul_of_nonneg_left hl1 (by linarith)
      _ = c₂ * c₀ * lambdaStar V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hΛ0.le
  · have h1 := hcount'.1 ε hε hε' h h0 hs n hn
    refine le_trans ?_ h1
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    rw [div_le_div_iff₀ hc0 (by linarith)]
    calc T ^ 2 * Real.log (1 / ε) * c₃ ≤ c₀ ^ 2 * χ * Real.log (1 / ε) * c₃ := by gcongr
      _ = χ * Real.log (1 / ε) * (c₃ * c₀ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hlog)
  · obtain ⟨h, h0, hs, H⟩ := hcount'.2
    refine ⟨h, h0, hs, fun ε hε hε' n hn => H ε hε hε' n (le_trans ?_ hn)⟩
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    calc c₃ * (χ * Real.log (1 / ε)) ≤ c₃ * (c₀ ^ 2 * T ^ 2 * Real.log (1 / ε)) := by gcongr
      _ = c₃ * c₀ ^ 2 * (T ^ 2 * Real.log (1 / ε)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem hess_pot1 {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (θ : Vec 1) :
    hess (pot1 v) θ 0 0 = iteratedDeriv 2 v (θ 0) := by
  have h1 : ∀ θ : Vec 1, fderiv ℝ (pot1 v) θ =
      deriv v (θ 0) • (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ) := fun θ =>
    ((hv.differentiable (by simp) (θ 0)).hasDerivAt.comp_hasFDerivAt θ
      (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ).hasFDerivAt).fderiv
  have hv' : ContDiff ℝ 1 (deriv v) := (contDiff_infty_iff_deriv.1 hv).2.of_le (by simp)
  have h2 : HasFDerivAt (fun θ : Vec 1 => deriv v (θ 0))
      (deriv (deriv v) (θ 0) • (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ)) θ :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv v) θ (hv'.differentiable (by simp) (θ 0)).hasDerivAt
      (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ).hasFDerivAt
  have h3 : fderiv ℝ (fderiv ℝ (pot1 v)) θ =
      (deriv (deriv v) (θ 0) • (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ) := by
    rw [show fderiv ℝ (pot1 v) = _ from funext h1]
    exact (h2.smul_const _).fderiv
  rw [hess, Matrix.of_apply, h3, iteratedDeriv_succ, iteratedDeriv_one]
  simp

theorem smul_one_le {a b : ℝ} : a • (1 : Mat 1) ≤ b • (1 : Mat 1) ↔ a ≤ b := by
  rw [Matrix.le_iff, ← sub_smul]
  refine ⟨fun h => ?_, fun h => Matrix.PosSemidef.one.smul (sub_nonneg.2 h)⟩
  have := h.trace_nonneg
  simpa using this

theorem kappaAff_const {V : Vec 1 → ℝ} (hV : UniformCurvature V) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ θ, hess V θ = κ • (1 : Mat 1)) : kappaAff V ≤ 1 := by
  refine (kappaAff_le hV Matrix.PosDef.one).trans ?_
  have h1 : alphaRel V 1 = κ := by
    simp only [alphaRel, h, inv_one, smul_one_le, forall_const]
    exact csSup_Iic
  have h2 : betaRel V 1 = κ := by
    simp only [betaRel, h, inv_one, smul_one_le, forall_const]
    exact csInf_Ici
  rw [kappaRel, h1, h2, div_self hκ.ne']

/-- The initial covariance `κ⁻¹ I` is not optimal, since `E v'' = κ` would force `v'' ≡ κ`. -/
theorem gap_pos {v : ℝ → ℝ} {κ : ℝ} (hv : ContDiff ℝ ∞ v) (hb : ∀ x, iteratedDeriv 2 v x ≤ κ)
    (hκ : 1 < κ) (hV : UniformCurvature (pot1 v)) (ha : kappaAff (pot1 v) = κ) {opt : Param 1}
    (ho : IsOptimal (pot1 v) opt) (m : Vec 1) :
    0 < gap (pot1 v) opt (m, κ⁻¹ • (1 : Mat 1)) := by
  by_contra hgap
  have hκ0 : 0 < κ := by linarith
  have hC : (κ⁻¹ • (1 : Mat 1)).PosDef := Matrix.PosDef.one.smul (inv_pos.2 hκ0)
  have ho' : IsOptimal (pot1 v) (m, κ⁻¹ • (1 : Mat 1)) :=
    ⟨hC, fun b hb => le_trans (by rw [gap] at hgap; linarith) (ho.le b hb)⟩
  obtain ⟨α, β, h1, h2, h3⟩ := hV.bounds
  simp only [CurvatureBounds, inv_one] at h3
  have hs := congrFun (congrFun (optimal_stationary ⟨hV.contDiff, h1, h2, h3⟩ ho').2 0) 0
  have hinv : (κ⁻¹ • (1 : Mat 1))⁻¹ = κ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, hκ0.ne'])
  have hcont : Continuous (iteratedDeriv 2 v) := (contDiff_infty.1 hv 2).continuous_iteratedDeriv 2 le_rfl
  have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hC.posSemidef (i := (0 : Fin 1))
  simp only [hinv, meanHess, Matrix.of_apply, hess_pot1 hv, law] at hs
  have hint := integral_map hmp.measurable.aemeasurable
    (hcont.aestronglyMeasurable (μ := (multivariateGaussian m (κ⁻¹ • (1 : Mat 1))).map fun x => x 0))
  rw [← hint, hmp.map_eq] at hs
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hs
  have hvar : κ⁻¹.toNNReal ≠ 0 := by simpa using hκ0
  have hi : Integrable (iteratedDeriv 2 v) (gaussianReal (m 0) κ⁻¹.toNNReal) := by
    by_contra h
    rw [integral_undef h] at hs
    exact hκ0.ne' hs
  have hz : ∫ x, (κ - iteratedDeriv 2 v x) ∂gaussianReal (m 0) κ⁻¹.toNNReal = 0 := by
    rw [integral_sub (integrable_const _) hi, ← hs]; simp
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hb x))
    ((integrable_const _).sub hi)).1 hz
  have heq : (fun x => κ - iteratedDeriv 2 v x) = 0 :=
    (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_zero).1
      ((gaussianReal_absolutelyContinuous' (m 0) hvar).ae_le hae)
  have hh : ∀ θ, hess (pot1 v) θ = κ • (1 : Mat 1) := fun θ => by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hess_pot1 hv]
    have := congrFun heq (θ 0)
    simp only [Pi.zero_apply] at this
    simp; linarith
  linarith [kappaAff_const hV hκ0 hh]

end SharpCorollariesAux

end FisherRaoGVI
