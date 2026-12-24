module

public import FisherRaoGVI.Flow
public import FisherRaoGVI.Affine
public import FisherRaoGVI.Expansion
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Tactic

/-! # Global existence and uniqueness of the Fisher–Rao gradient flow (2.6)

The paper uses the flow without a separate existence statement.

Existence: write `C = S Sᵀ` and solve the closed system `m' = S Sᵀ g`, `S' = ½ (S - S Sᵀ H S)`.
Its field is locally Lipschitz because `H S = E[∇V(m + S Z) Zᵀ]`, and `‖S‖`, `‖m‖` have a priori
bounds that survive multiplying the field by a cutoff in `[0, 1]`.
Uniqueness: `C ↦ √C` is Lipschitz where `C⁻¹` is bounded, so the flow field is too. -/

@[expose] public section

namespace FisherRaoGVI

namespace ExistenceAux

open MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder NNReal Topology

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded, locally Lipschitz autonomous field has solutions on every `[0, T]`. -/
theorem exists_on_Icc {f : E → E} (hf : LocallyLipschitz f) {L : ℝ≥0} (hL : ∀ x, ‖f x‖ ≤ L)
    (x₀ : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x₀ ((L * ⟨T, hT⟩ : ℝ≥0) : ℝ))
  exact (IsPicardLindelof.of_time_independent (t₀ := (⟨0, by simp [hT]⟩ : Icc 0 T)) (r := 0)
    (fun x _ => hL x) hK (by simp [hT]; exact le_rfl)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_cutoff (R : ℝ) : ∃ χ : E → ℝ, LocallyLipschitz χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x, ‖x‖ ≤ R → χ x = 1) ∧ ∀ x, R + 1 ≤ ‖x‖ → χ x = 0 := by
  refine ⟨fun x => max 0 (min 1 (R + 1 - ‖x‖)), ?_, fun x => ⟨le_max_left _ _, ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : LipschitzWith 1 fun x : E => R + 1 - ‖x‖ := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, dist_sub_left, Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    exact ((h1.const_min 1).const_max 0).locallyLipschitz
  · exact max_le zero_le_one (min_le_left _ _)
  · simp only; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · simp only; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)

/-- Solutions stay equal on `[0, T]`. -/
theorem unique_on_Icc {F : E → E} (hF : LocallyLipschitz F) {T : ℝ} (hT : 0 ≤ T) {y z : ℝ → E}
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t) (h0 : y 0 = z 0) :
    y T = z T := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cz
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (max A B))
  have hmono : ∀ t ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici t] t := fun t ht =>
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => Metric.closedBall 0 (max A B)) (fun _ _ => hK) cy
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmono t ht))
    (fun t ht => by simpa using Or.inl (hA t (Ico_subset_Icc_self ht))) cz
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmono t ht))
    (fun t ht => by simpa using Or.inr (hB t (Ico_subset_Icc_self ht))) h0 (right_mem_Icc.2 hT)

/-- Global existence from a priori bounds that are insensitive to slowing the field down. -/
theorem exists_global {F : E → E} (hF : LocallyLipschitz F) (x₀ : E)
    (ap : ∀ T, 0 ≤ T → ∃ R, ∀ (y : ℝ → E) (c : ℝ → ℝ), y 0 = x₀ → (∀ t, 0 ≤ c t ∧ c t ≤ 1) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (c t • F (y t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt y (F (y t)) (Ici 0) t := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hloc : ∀ n : ℕ, ∃ y : ℝ → E, y 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt y (F (y t)) (Icc (0 : ℝ) n) t := fun n => by
    obtain ⟨R, hR⟩ := ap n n.cast_nonneg
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (E := E) R
    have hl : LocallyLipschitz fun x => χ x • F x :=
      (contDiff_fst.smul contDiff_snd : ContDiff ℝ 1 fun p : ℝ × E => p.1 • p.2).locallyLipschitz.comp
        (h1.prodMk hF)
    obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
      hl.continuous.continuousOn
    obtain ⟨y, hy0, hy⟩ := exists_on_Icc hl (L := L.toNNReal) (fun x => by
      by_cases hx : ‖x‖ ≤ R + 1
      · exact (hL x (by simpa using hx)).trans (Real.le_coe_toNNReal L)
      · simp [h4 x (not_le.1 hx).le]) x₀ (n.cast_nonneg (α := ℝ))
    refine ⟨y, hy0, fun t ht => ?_⟩
    have := hy t ht
    rwa [h3 _ (hR y (fun t => χ (y t)) hy0 (fun t => h2 _) hy t ht), one_smul] at this
  choose sol h0 hs using hloc
  have heq : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) n, sol (⌈s⌉₊ + 1) s = sol n s := fun n s hs' => by
    have hle : s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil s).trans (by simp)
    refine unique_on_Icc hF hs'.1 (fun t ht => ?_) (fun t ht => ?_) ((h0 _).trans (h0 _).symm)
    · exact (hs _ t ⟨ht.1, ht.2.trans hle⟩).mono (Icc_subset_Icc_right hle)
    · exact (hs _ t ⟨ht.1, ht.2.trans hs'.2⟩).mono (Icc_subset_Icc_right hs'.2)
  refine ⟨fun t => sol (⌈t⌉₊ + 1) t, h0 _, fun t ht => ?_⟩
  have hlt : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil t).trans_lt (by simp)
  have hmem : Icc (0 : ℝ) ((⌈t⌉₊ + 1 : ℕ) : ℝ) ∈ 𝓝[Ici 0] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)) fun x hx => hx
  refine ((hs _ t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hmem] with s hs' using heq _ s hs'

end ODE

section Field

open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

theorem normF (S : Mat d) : ‖S‖ ^ 2 = frobSq S := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [frobSq]

theorem act_apply (M : Mat d) (v : Vec d) (i : Fin d) : act M v i = ∑ j, M i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]

theorem act_continuous (M : Mat d) : Continuous (act M) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous

theorem norm_act_le (M : Mat d) (v : Vec d) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, normF, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, frobSq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [act_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem isBoundedBilinearMap_act :
    IsBoundedBilinearMap ℝ fun p : Mat d × Vec d => act p.1 p.2 where
  add_left := by simp [act]
  smul_left := by simp [act]
  add_right := by simp [act]
  smul_right := by simp [act]
  bound := ⟨1, one_pos, fun M v => by simpa using norm_act_le M v⟩

theorem contDiff_transpose : ContDiff ℝ 1 fun M : Mat d => Mᵀ :=
  ((Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap.toContinuousLinearMap).contDiff

theorem integral_law {f : Vec d → Vec d} (hf : Continuous f) (m : Vec d) (S : Mat d) :
    ∫ θ, f θ ∂law (m, S * Sᵀ) = ∫ z, f (m + act S z) ∂stdG d := by
  rw [law_factor, integral_map]
  · exact (continuous_const.add (act_continuous S)).aemeasurable
  · exact hf.aestronglyMeasurable

theorem integrable_norm : Integrable (fun z : Vec d => ‖z‖) (stdG d) :=
  (IsGaussian.integrable_id (μ := stdG d)).norm

theorem grad_diff (h : Normalized V α β) (y y' : Vec d × Mat d) (z : Vec d) :
    ‖gradient V (y.1 + act y.2 z) - gradient V (y'.1 + act y'.2 z)‖ ≤
      Real.toNNReal β * (‖y - y'‖ * (1 + ‖z‖)) := by
  have h1 := h.gradient_lipschitz.dist_le_mul (y.1 + act y.2 z) (y'.1 + act y'.2 z)
  rw [dist_eq_norm, dist_eq_norm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  have e : y.1 + act y.2 z - (y'.1 + act y'.2 z) = (y - y').1 + act (y - y').2 z := by
    simp only [act, Prod.fst_sub, Prod.snd_sub, map_sub, sub_apply]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h2 := norm_act_le (y - y').2 z
  have h3 := norm_fst_le (y - y')
  have h4 := mul_le_mul_of_nonneg_right (norm_snd_le (y - y')) (norm_nonneg z)
  linarith

theorem grad_continuous (h : Normalized V α β) (y : Vec d × Mat d) :
    Continuous fun z => gradient V (y.1 + act y.2 z) :=
  h.gradient_lipschitz.continuous.comp (continuous_const.add (act_continuous _))

theorem integrable_sq : Integrable (fun z : Vec d => (1 + ‖z‖) ^ 2) (stdG d) := by
  have := ((integrable_const (1 : ℝ)).add ((integrable_norm (d := d)).const_mul 2)).add
    (integrable_norm_sq (d := d))
  refine this.congr (.of_forall fun z => ?_)
  simp only [Pi.add_apply]; ring

/-- Growth of the gradient against a weight of linear growth. -/
theorem integrable_weight (h : Normalized V α β) (y : Vec d × Mat d) {w : Vec d → ℝ}
    (hw : Continuous w) (hb : ∀ z, |w z| ≤ 1 + ‖z‖) :
    Integrable (fun z => w z • gradient V (y.1 + act y.2 z)) (stdG d) := by
  refine ((integrable_sq (d := d)).const_mul (‖gradient V 0‖ + Real.toNNReal β * ‖y‖)).mono'
    (hw.smul (grad_continuous h y)).aestronglyMeasurable (.of_forall fun z => ?_)
  have h1 := grad_diff h y 0 z
  have h2 : ((0 : Vec d × Mat d).1 + act (0 : Vec d × Mat d).2 z) = 0 := by simp [act]
  rw [h2, sub_zero] at h1
  have h3 := norm_le_norm_add_norm_sub' (gradient V (y.1 + act y.2 z)) (gradient V 0)
  have h4 : ‖gradient V (y.1 + act y.2 z)‖ ≤ (‖gradient V 0‖ + Real.toNNReal β * ‖y‖) * (1 + ‖z‖) := by
    nlinarith [mul_nonneg (norm_nonneg (gradient V 0)) (norm_nonneg z)]
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ (1 + ‖z‖) * ((‖gradient V 0‖ + Real.toNNReal β * ‖y‖) * (1 + ‖z‖)) :=
        mul_le_mul (hb z) h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Weighted Gaussian averages of the gradient are Lipschitz in the mean and the factor. -/
theorem weight_lipschitz (h : Normalized V α β) {w : Vec d → ℝ}
    (hw : Continuous w) (hb : ∀ z, |w z| ≤ 1 + ‖z‖) :
    ∃ L, LipschitzWith L fun y : Vec d × Mat d => ∫ z, w z • gradient V (y.1 + act y.2 z) ∂stdG d := by
  have h0 : 0 ≤ ∫ z : Vec d, (1 + ‖z‖) ^ 2 ∂stdG d := integral_nonneg fun z => by positivity
  refine ⟨Real.toNNReal β * Real.toNNReal (∫ z : Vec d, (1 + ‖z‖) ^ 2 ∂stdG d),
    LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  rw [dist_eq_norm, ← integral_sub (integrable_weight h y hw hb) (integrable_weight h y' hw hb)]
  refine (norm_integral_le_of_norm_le ((integrable_sq (d := d)).const_mul (Real.toNNReal β * ‖y - y'‖))
    (.of_forall fun z => ?_)).trans (le_of_eq ?_)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc _ ≤ (1 + ‖z‖) * (Real.toNNReal β * (‖y - y'‖ * (1 + ‖z‖))) :=
          mul_le_mul (hb z) (grad_diff h y y' z) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ h0]; ring

/-- The score and `H S` as functions of the mean and the factor. -/
theorem score_eq (h : Normalized V α β) (y : Vec d × Mat d) :
    score V (y.1, y.2 * y.2ᵀ) = -∫ z, (1 : ℝ) • gradient V (y.1 + act y.2 z) ∂stdG d := by
  simp only [one_smul]
  rw [score, integral_law h.gradient_lipschitz.continuous]

theorem price_eq (h : Normalized V α β) (y : Vec d × Mat d) (i j : Fin d) :
    (meanHess V (y.1, y.2 * y.2ᵀ) * y.2) i j =
      (∫ z : Vec d, z j • gradient V (y.1 + act y.2 z) ∂stdG d) i := by
  have h1 := integral_gradient_pairing h y.1 0 y.2 (Matrix.single i j 1)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (integrable_weight h y
    (w := fun z => z j) (by fun_prop) fun z => (PiLp.norm_apply_le z j).trans (by linarith [norm_nonneg z]))
  have h3 : ∀ M : Mat d, ((Matrix.single i j (1 : ℝ))ᵀ * M).trace = M i j := fun M => by
    rw [Matrix.transpose_single, Matrix.trace_single_mul, one_smul]
  rw [inner_zero_right, neg_zero, zero_add, mul_assoc, h3] at h1
  rw [← h1]
  refine Eq.trans ?_ h2
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h4 : act (Matrix.single i j (1 : ℝ)) z = EuclideanSpace.single i (z j) := by
    ext k
    rw [act_apply, PiLp.single_apply]
    by_cases hk : k = i
    · subst hk; simp [Matrix.single_apply]
    · simp [hk, Ne.symm hk]
  simp only [h4, zero_add, EuclideanSpace.inner_single_right]
  simp

theorem score_lipschitz (h : Normalized V α β) :
    ∃ L, LipschitzWith L fun y : Vec d × Mat d => score V (y.1, y.2 * y.2ᵀ) := by
  obtain ⟨L, hL⟩ := weight_lipschitz h (w := fun _ => 1) continuous_const
    fun z => by simp
  simp only [score_eq h]
  exact ⟨L, hL.neg⟩

theorem price_locallyLipschitz (h : Normalized V α β) :
    LocallyLipschitz fun y : Vec d × Mat d => meanHess V (y.1, y.2 * y.2ᵀ) * y.2 := by
  have h1 : ∀ i j, ∃ L, LipschitzWith L fun y : Vec d × Mat d =>
      (meanHess V (y.1, y.2 * y.2ᵀ) * y.2) i j := fun i j => by
    obtain ⟨L, hL⟩ := weight_lipschitz h (w := fun z => z j) (by fun_prop)
      fun z => (PiLp.norm_apply_le z j).trans (by linarith [norm_nonneg z])
    simp only [price_eq h]
    exact ⟨_, (EuclideanSpace.proj (𝕜 := ℝ) i : Vec d →L[ℝ] ℝ).lipschitz.comp hL⟩
  choose L hL using h1
  have h2 : LipschitzWith (∑ i, ∑ j, L i j) fun (y : Vec d × Mat d) (i j : Fin d) =>
      (meanHess V (y.1, y.2 * y.2ᵀ) * y.2) i j :=
    LipschitzWith.of_dist_le_mul fun y y' => by
      refine (dist_pi_le_iff (by positivity)).2 fun i => (dist_pi_le_iff (by positivity)).2 fun j => ?_
      refine ((hL i j).dist_le_mul y y').trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact NNReal.coe_le_coe.2 ((Finset.single_le_sum (f := fun j => L i j) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, L i j)
        (fun _ _ => zero_le) (Finset.mem_univ i)))
  exact ((Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℝ) ≃ₗ[ℝ] Mat d).toLinearMap.toContinuousLinearMap).lipschitz.locallyLipschitz.comp
    h2.locallyLipschitz

theorem mat_iff {C : ℝ → Mat d} {C' : Mat d} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt C C' S t ↔ ∀ i j, HasDerivWithinAt (fun s => C s i j) (C' i j) S t := by
  constructor
  · intro h i j
    exact (hasDerivWithinAt_pi.1 ((hasDerivWithinAt_pi (φ := C) (φ' := C')).1 h i)) j
  · intro h
    exact (hasDerivWithinAt_pi (φ := C) (φ' := C')).2 fun i => hasDerivWithinAt_pi.2 (h i)

/-- The closed system `m' = S Sᵀ g`, `S' = ½ (S - S Sᵀ H S)` for a square factor of `C`. -/
noncomputable def field (V : Vec d → ℝ) (y : Vec d × Mat d) : Vec d × Mat d :=
  (act (y.2 * y.2ᵀ) (score V (y.1, y.2 * y.2ᵀ)),
    (1 / 2 : ℝ) • (y.2 - y.2 * y.2ᵀ * (meanHess V (y.1, y.2 * y.2ᵀ) * y.2)))

theorem contDiff_mulT : ContDiff ℝ 1 fun S : Mat d => S * Sᵀ := contDiff_id.mul contDiff_transpose
theorem contDiff_cov : ContDiff ℝ 1 fun q : Mat d × Mat d => (1 / 2 : ℝ) • (q.1 - q.1 * q.1ᵀ * q.2) := by
  have h1 : ContDiff ℝ 1 fun q : Mat d × Mat d => q.1 * q.1ᵀ := contDiff_mulT.comp contDiff_fst
  have h2 : ContDiff ℝ 1 fun q : Mat d × Mat d => q.1 * q.1ᵀ * q.2 := h1.mul contDiff_snd
  have h3 : ContDiff ℝ 1 fun q : Mat d × Mat d => q.1 - q.1 * q.1ᵀ * q.2 := contDiff_fst.sub h2
  exact h3.const_smul (1 / 2 : ℝ)
theorem contDiff_mean : ContDiff ℝ 1 fun q : Mat d × Vec d => act (q.1 * q.1ᵀ) q.2 := by
  have h1 : ContDiff ℝ 1 fun q : Mat d × Vec d => q.1 * q.1ᵀ := contDiff_mulT.comp contDiff_fst
  have h2 : ContDiff ℝ 1 fun q : Mat d × Vec d => (q.1 * q.1ᵀ, q.2) := h1.prodMk contDiff_snd
  have h3 : ContDiff ℝ 1 fun p : Mat d × Vec d => act p.1 p.2 := isBoundedBilinearMap_act.contDiff
  exact ContDiff.comp (g := fun p : Mat d × Vec d => act p.1 p.2)
    (f := fun q : Mat d × Vec d => (q.1 * q.1ᵀ, q.2)) h3 h2

theorem field_locallyLipschitz (h : Normalized V α β) : LocallyLipschitz (field V) := by
  obtain ⟨L, hL⟩ := score_lipschitz h
  have h0 : LocallyLipschitz fun y : Vec d × Mat d => y.2 := LipschitzWith.prod_snd.locallyLipschitz
  have h1 := contDiff_mean.locallyLipschitz.comp (h0.prodMk hL.locallyLipschitz)
  have h2 := contDiff_cov.locallyLipschitz.comp (h0.prodMk (price_locallyLipschitz h))
  exact h1.prodMk h2

theorem frobSq_deriv {B : ℝ → Mat d} {B' : Mat d} {S : Set ℝ} {t : ℝ}
    (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => frobSq (B s)) (2 * ((B t)ᵀ * B').trace) S t := by
  have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => HasDerivWithinAt.fun_sum
    (u := Finset.univ) fun j _ => (mat_iff.1 hB i j).fun_pow 2
  refine this.congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- The dissipative term in the equation for `‖S‖²`. -/
theorem dissip (h : Normalized V α β) (a : Param d) (S : Mat d) :
    0 ≤ (Sᵀ * (S * Sᵀ * (meanHess V a * S))).trace := by
  have hH : 0 ≤ meanHess V a := by
    refine le_trans ?_ (meanHess_bounds h a).1
    exact (Matrix.PosSemidef.one.smul h.pos.le).nonneg
  have h1 : 0 ≤ Sᵀ * S := by
    simpa using (Matrix.posSemidef_conjTranspose_mul_self S).nonneg
  have h2 : 0 ≤ Sᵀ * meanHess V a * S := by
    simpa using conj_le S hH
  simpa only [mul_assoc] using trace_mul_nonneg h1 h2

theorem apriori (h : Normalized V α β) (y₀ : Vec d × Mat d) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ R, ∀ (y : ℝ → Vec d × Mat d) (c : ℝ → ℝ), y 0 = y₀ → (∀ t, 0 ≤ c t ∧ c t ≤ 1) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (c t • field V (y t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R := by
  obtain ⟨L, hL⟩ := score_lipschitz h
  set G := ‖score V ((0 : Vec d × Mat d).1, (0 : Vec d × Mat d).2 * (0 : Vec d × Mat d).2ᵀ)‖ with hG
  set B := √(Real.exp T * ‖y₀.2‖ ^ 2) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨max (gronwallBound ‖y₀.1‖ (B ^ 2 * L) (B ^ 2 * (G + L * B)) T) B,
    fun y c h0 hc hy => ?_⟩
  have hm : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (y s).1) (c t • (field V (y t)).1)
      (Icc 0 T) t := fun t ht => (hy t ht).fst
  have hS : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (y s).2) (c t • (field V (y t)).2)
      (Icc 0 T) t := fun t ht => (hy t ht).snd
  have hSb : ∀ t ∈ Icc 0 T, ‖(y t).2‖ ≤ B := by
    have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Real.exp (-s) * frobSq (y s).2)
        (Real.exp (-t) * (2 * ((y t).2ᵀ * (c t • (field V (y t)).2)).trace - frobSq (y t).2))
        (Icc 0 T) t := fun t ht => by
      refine (((hasDerivAt_neg t).exp.hasDerivWithinAt).fun_mul (frobSq_deriv (hS t ht))).congr_deriv ?_
      ring
    have ha : AntitoneOn (fun s => Real.exp (-s) * frobSq (y s).2) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have e : 2 * ((y t).2ᵀ * (c t • (field V (y t)).2)).trace = c t * (frobSq (y t).2 -
          ((y t).2ᵀ * ((y t).2 * (y t).2ᵀ *
            (meanHess V ((y t).1, (y t).2 * (y t).2ᵀ) * (y t).2))).trace) := by
        simp only [field, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_sub, Matrix.trace_sub,
          frobSq_eq_trace]
        ring
      rw [e]
      have := dissip h ((y t).1, (y t).2 * (y t).2ᵀ) (y t).2
      nlinarith [hc t, frobSq_nonneg (y t).2, mul_nonneg (hc t).1 this,
        mul_nonneg (sub_nonneg.2 (hc t).2) (frobSq_nonneg (y t).2)]
    intro t ht
    have h1 := ha (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
    simp only [neg_zero, Real.exp_zero, one_mul, h0] at h1
    refine Real.le_sqrt_of_sq_le ?_
    rw [normF, normF]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht.2) (frobSq_nonneg _))
  intro t ht
  refine max_le_max ?_ (hSb t ht)
  have hK : 0 ≤ B ^ 2 * L := by positivity
  refine (norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => (y s).1)
    (f' := fun s => c s • (field V (y s)).1) (K := B ^ 2 * L) (ε := B ^ 2 * (G + L * B))
    (δ := ‖y₀.1‖) (a := 0) (b := T)
    (fun t ht => (hm t ht).continuousWithinAt) (fun s hs => ?_) (by rw [h0]) (fun s hs => ?_) t ht).trans ?_
  · exact (hm s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  · have hs' := hSb s (Ico_subset_Icc_self hs)
    have h1 := hL.dist_le_mul (y s) 0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 : ‖score V ((y s).1, (y s).2 * (y s).2ᵀ)‖ ≤ G + L * (‖(y s).1‖ + B) := by
      refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right (h1.trans ?_) G)
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) L.2
      · linarith
      · linarith [norm_nonneg (y s).1]
    have h3 : ‖(y s).2 * (y s).2ᵀ‖ ≤ B ^ 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [Matrix.frobenius_norm_transpose, sq]
      exact mul_le_mul hs' hs' (norm_nonneg _) hB0
    calc ‖c s • (field V (y s)).1‖ = c s * ‖(field V (y s)).1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc s).1]
      _ ≤ 1 * ‖(field V (y s)).1‖ := mul_le_mul_of_nonneg_right (hc s).2 (norm_nonneg _)
      _ ≤ ‖(y s).2 * (y s).2ᵀ‖ * ‖score V ((y s).1, (y s).2 * (y s).2ᵀ)‖ := by
          rw [one_mul]; exact norm_act_le _ _
      _ ≤ B ^ 2 * (G + L * (‖(y s).1‖ + B)) := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [sub_zero]
    exact gronwallBound_mono (norm_nonneg _) (by positivity) hK ht.2

theorem mat_mul {A B : ℝ → Mat d} {A' B' : Mat d} {S : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' S t) (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => A s * B s) (A' * B t + A t * B') S t := by
  rw [mat_iff] at *
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem mat_transpose {B : ℝ → Mat d} {B' : Mat d} {S : Set ℝ} {t : ℝ}
    (hB : HasDerivWithinAt B B' S t) : HasDerivWithinAt (fun s => (B s)ᵀ) B'ᵀ S t :=
  mat_iff.2 fun i j => mat_iff.1 hB j i

theorem meanHess_norm_le (h : Normalized V α β) (a : Param d) :
    ‖meanHess V a‖ ≤ √(∑ _i : Fin d, ∑ _j : Fin d, β ^ 2) := by
  have : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  refine Real.le_sqrt_of_sq_le ?_
  rw [normF]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine sq_le_sq' (abs_le.1 ?_).1 (abs_le.1 ?_).2 <;>
  · simpa [meanHess] using norm_integral_le_of_norm_le_const (μ := law a) (f := fun θ => hess V θ i j)
      (.of_forall fun θ => h.hess_entry_bound θ i j)

/-- The factor stays invertible. -/
theorem factor_isUnit (h : Normalized V α β) {y : ℝ → Vec d × Mat d}
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (field V (y t)) (Ici 0) t) (h0 : IsUnit (y 0).2)
    {t : ℝ} (ht : 0 ≤ t) : IsUnit (y t).2 := by
  rw [← Matrix.mulVec_injective_iff_isUnit] at h0 ⊢
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (y t).2)).2 fun v hv => ?_
  set v' : Vec d := WithLp.toLp 2 v with hv'
  set A : ℝ → Mat d := fun s => (1 / 2 : ℝ) •
    (1 - (y s).2 * (y s).2ᵀ * meanHess V ((y s).1, (y s).2 * (y s).2ᵀ)) with hA
  have hS : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (y s).2) (field V (y s)).2 (Ici 0) s :=
    fun s hs => (hy s hs).snd
  have hu : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => act (y s).2 v') (act (A s) (act (y s).2 v'))
      (Ici 0) s := fun s hs => by
    have h1 := ((isBoundedBilinearMap_act.isBoundedLinearMap_left v').toContinuousLinearMap
      |>.hasFDerivAt (x := (y s).2)).comp_hasDerivWithinAt s (hS s hs)
    refine h1.congr_deriv ?_
    change act (field V (y s)).2 v' = act (A s) (act (y s).2 v')
    have e : (field V (y s)).2 = A s * (y s).2 := by
      simp only [field, hA, smul_mul_assoc, sub_mul, one_mul, mul_assoc]
    rw [e]; simp [act]
  have hc : ContinuousOn (fun s => (y s).2) (Icc 0 t) := fun s hs =>
    ((hS s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht⟩)
  set M := √(∑ _i : Fin d, ∑ _j : Fin d, β ^ 2) with hM
  have hAb : ∀ s ∈ Icc 0 t, ‖A s‖ ≤ ‖(1 / 2 : ℝ)‖ * (‖(1 : Mat d)‖ + B * B * M) := fun s hs => by
    rw [hA]
    simp only [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right ?_ _)) (norm_nonneg _)
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) (meanHess_norm_le h _)
      (norm_nonneg _) (by positivity))
    rw [Matrix.frobenius_norm_transpose]
    exact mul_le_mul (hB s hs) (hB s hs) (norm_nonneg _) hB0
  have key := ODE_solution_unique_of_mem_Icc_left (v := fun s x => act (A s) x)
    (s := fun _ => univ) (K := (‖(1 / 2 : ℝ)‖ * (‖(1 : Mat d)‖ + B * B * M)).toNNReal)
    (f := fun s => act (y s).2 v') (g := fun _ => 0) (a := 0) (b := t)
    (fun s hs => LipschitzOnWith.of_dist_le_mul fun x _ x' _ => by
      have e : act (A s) x - act (A s) x' = act (A s) (x - x') := by simp [act]
      rw [dist_eq_norm, dist_eq_norm, e]
      exact (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right
        ((hAb s (Ioc_subset_Icc_self hs)).trans (Real.le_coe_toNNReal _)) (norm_nonneg _)))
    (fun s hs => ((hu s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => ((hu s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun s _ => (hasDerivWithinAt_const s _ (0 : Vec d)).congr_deriv (by simp [act]))
    (fun _ _ => mem_univ _) (by
      ext i; rw [act_apply]; exact congrFun hv i)
  have h1 := key (left_mem_Icc.2 ht)
  refine h0 (a₂ := 0) ?_
  ext i
  have := congrArg (fun w : Vec d => w i) h1
  simp only [act_apply] at this
  simpa [Matrix.mulVec, dotProduct, hv'] using this

/-- A solution of the factor system gives a solution of the flow. -/
theorem isFlow_of_factor (h : Normalized V α β) {y : ℝ → Vec d × Mat d}
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (field V (y t)) (Ici 0) t) (h0 : IsUnit (y 0).2) :
    IsFlow V fun t => ((y t).1, (y t).2 * (y t).2ᵀ) where
  posDef t ht := by
    have := Matrix.PosDef.mul_conjTranspose_self (y t).2
      (Matrix.vecMul_injective_of_isUnit (factor_isUnit h hy h0 ht))
    simpa using this
  mean t ht := (hy t ht).fst
  cov t ht := by
    have h1 := (hy t ht).snd
    refine (mat_mul h1 (mat_transpose h1)).congr_deriv ?_
    have hs := (meanHess_isSymm h ((y t).1, (y t).2 * (y t).2ᵀ)).eq
    simp only [field, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hs,
      Matrix.transpose_transpose, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc]
    module

theorem exists_flow_aux (h : Normalized V α β) {a₀ : Param d} (h₀ : a₀.2.PosDef) :
    ∃ a : ℝ → Param d, IsFlow V a ∧ a 0 = a₀ := by
  obtain ⟨y, hy0, hy⟩ := exists_global (field_locallyLipschitz h) (a₀.1, CFC.sqrt a₀.2)
    fun T hT => apriori h _ hT
  refine ⟨_, isFlow_of_factor h hy (by rw [hy0]; exact (sqrt_posDef h₀).isUnit), ?_⟩
  simp only [hy0, (posDef_isSymm (sqrt_posDef h₀)).eq, sqrt_mul_sqrt h₀]

/-! ### Uniqueness: the flow field is Lipschitz where `C` and `C⁻¹` are bounded -/

theorem trace_mul_le (X Y : Mat d) : (Xᵀ * Y).trace ≤ ‖X‖ * ‖Y‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have e : (Xᵀ * Y).trace = ∑ p : Fin d × Fin d, X p.1 p.2 * Y p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have f : ∀ Z : Mat d, frobSq Z = ∑ p : Fin d × Fin d, Z p.1 p.2 ^ 2 := fun Z => by
    rw [Fintype.sum_prod_type]; rfl
  rw [mul_pow, normF, normF, e, f, f]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sqrt_lower {C : Mat d} (hC : C.PosDef) {c : ℝ} (h : (C⁻¹).trace ≤ c) :
    √c⁻¹ • (1 : Mat d) ≤ CFC.sqrt C := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag (posDef_isSymm hC)
  have hw : ∀ i, 0 < w i := by
    have := hC.conjTranspose_mul_mul_same (B := U)
      (Matrix.mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ h1))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, show Uᵀ * (U * Matrix.diagonal w * Uᵀ) * U =
      (Uᵀ * U) * Matrix.diagonal w * (Uᵀ * U) by noncomm_ring, h2, one_mul, mul_one] at this
    exact Matrix.posDef_diagonal_iff.1 this
  have hi : (U * Matrix.diagonal w * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i => (w i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show U * Matrix.diagonal w * Uᵀ * (U * Matrix.diagonal (fun i => (w i)⁻¹) * Uᵀ) =
      U * (Matrix.diagonal w * (Uᵀ * U) * Matrix.diagonal fun i => (w i)⁻¹) * Uᵀ by noncomm_ring,
      h2, mul_one, Matrix.diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hw _).ne', h1]
  rw [hi, trace_diag h2] at h
  rw [sqrt_diag h2 fun i => (hw i).le]
  refine (smul_one_le_diag_iff h1 h2).2 fun i => Real.sqrt_le_sqrt ?_
  refine inv_le_of_inv_le₀ (hw i) (le_trans ?_ h)
  exact Finset.single_le_sum (f := fun i => (w i)⁻¹) (fun i _ => (inv_pos.2 (hw i)).le)
    (Finset.mem_univ i)

theorem sqrt_lipschitz {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : 0 < r)
    (h1 : r • (1 : Mat d) ≤ CFC.sqrt A) (h2 : r • (1 : Mat d) ≤ CFC.sqrt B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ r⁻¹ * ‖A - B‖ := by
  set X := CFC.sqrt A - CFC.sqrt B with hX
  have hXs : Xᵀ = X := ((posDef_isSymm (sqrt_posDef hA)).sub (posDef_isSymm (sqrt_posDef hB))).eq
  have hD : 0 ≤ X * Xᵀ := by simpa using (Matrix.posSemidef_self_mul_conjTranspose X).nonneg
  have e1 : A - B = CFC.sqrt A * X + X * CFC.sqrt B := by
    rw [hX, mul_sub, sub_mul, sqrt_mul_sqrt hA, sqrt_mul_sqrt hB]; abel
  have e2 : (Xᵀ * (A - B)).trace =
      (CFC.sqrt A * (X * Xᵀ)).trace + (CFC.sqrt B * (X * Xᵀ)).trace := by
    rw [e1, hXs, mul_add, Matrix.trace_add, Matrix.trace_mul_comm X, ← mul_assoc X X,
      Matrix.trace_mul_comm (X * X), mul_assoc]
  have e3 : ((r • (1 : Mat d)) * (X * Xᵀ)).trace = r * ‖X‖ ^ 2 := by
    rw [smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_mul_comm, ← frobSq_eq_trace, normF,
      smul_eq_mul]
  have h3 := trace_mul_mono h1 hD
  have h4 := trace_mul_mono h2 hD
  have h5 := trace_mul_le X (A - B)
  rw [e3] at h3 h4
  rw [e2] at h5
  have h6 : 0 ≤ r * ‖X‖ ^ 2 := by positivity
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hr]
    refine le_of_mul_le_mul_left ?_ h0
    linarith

/-- Mean and square-root factor of a parameter. -/
noncomputable def psi (a : Param d) : Vec d × Mat d := (a.1, CFC.sqrt a.2)

/-- The flow field, read through the factor. -/
noncomputable def flowField (V : Vec d → ℝ) (y : Vec d × Mat d) : Vec d × Mat d :=
  ((field V y).1, (2 : ℝ) • ((field V y).2 * y.2))

theorem flowField_locallyLipschitz (h : Normalized V α β) : LocallyLipschitz (flowField V) := by
  have h1 : ContDiff ℝ 1 fun q : Mat d × Mat d => (2 : ℝ) • (q.1 * q.2) :=
    (contDiff_fst.mul contDiff_snd).const_smul (2 : ℝ)
  have hF := field_locallyLipschitz h
  have h2 : LocallyLipschitz fun y => (field V y).1 :=
    LipschitzWith.prod_fst.locallyLipschitz.comp hF
  have h3 : LocallyLipschitz fun y => (field V y).2 :=
    LipschitzWith.prod_snd.locallyLipschitz.comp hF
  have h4 := h1.locallyLipschitz.comp (h3.prodMk LipschitzWith.prod_snd.locallyLipschitz)
  exact h2.prodMk h4

theorem flowField_psi {a : Param d} (ha : a.2.PosDef) :
    flowField V (psi a) = (act a.2 (score V a), a.2 - a.2 * meanHess V a * a.2) := by
  have h1 : CFC.sqrt a.2 * (CFC.sqrt a.2)ᵀ = a.2 := by
    rw [(posDef_isSymm (sqrt_posDef ha)).eq, sqrt_mul_sqrt ha]
  have h2 := sqrt_mul_sqrt ha
  simp only [flowField, field, psi, h1, smul_mul_assoc, sub_mul, mul_assoc, h2, smul_smul]
  norm_num

theorem flow_deriv {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt a (flowField V (psi (a t))) (Ici 0) t := by
  rw [flowField_psi (hf.posDef t ht)]
  exact (hf.mean t ht).prodMk (hf.cov t ht)

/-- The region `C ≻ 0`, `tr C⁻¹ ≤ N`, `‖(m, √C)‖ ≤ N`. -/
def region (d : ℕ) (N : ℝ) : Set (Param d) :=
  {a | a.2.PosDef ∧ (a.2⁻¹).trace ≤ N ∧ ‖psi a‖ ≤ N}

theorem region_lipschitz (h : Normalized V α β) (N : ℝ) :
    ∃ K, LipschitzOnWith K (fun a => flowField V (psi a)) (region d N) := by
  obtain ⟨K, hK⟩ := (flowField_locallyLipschitz h).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : Vec d × Mat d) N)
  set c := max N 1
  have hc0 : 0 < c := lt_max_of_lt_right one_pos
  have hr : 0 < √c⁻¹ := Real.sqrt_pos.2 (inv_pos.2 hc0)
  have hpsi : LipschitzOnWith (max 1 (Real.toNNReal (√c⁻¹)⁻¹)) (psi (d := d)) (region d N) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have h1 := sqrt_lipschitz ha.1 hb.1 hr (sqrt_lower ha.1 (ha.2.1.trans (le_max_left _ _)))
      (sqrt_lower hb.1 (hb.2.1.trans (le_max_left _ _)))
    rw [NNReal.coe_max, NNReal.coe_one, Real.coe_toNNReal _ (inv_nonneg.2 hr.le), dist_eq_norm,
      dist_eq_norm]
    refine max_le ?_ (h1.trans ?_)
    · exact (norm_fst_le (a - b)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · exact mul_le_mul (le_max_right _ _) (norm_snd_le (a - b)) (norm_nonneg _)
        (zero_le_one.trans (le_max_left _ _))
  exact ⟨_, hK.comp hpsi fun a ha => by simpa using ha.2.2⟩

theorem flow_mem_region (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a) (T : ℝ) :
    ∃ N, ∀ t ∈ Icc 0 T, a t ∈ region d N := by
  have hc : ContinuousOn a (Icc 0 T) := fun t ht =>
    ((flow_deriv hf ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => (a t).2.trace) (continuous_id.matrix_trace.comp_continuousOn hc.snd)
  set c := ((a 0).2⁻¹).trace + β * d with hcdef
  refine ⟨max c (max A (√B)), fun t ht => ⟨hf.posDef t ht.1, ?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    have h1 := trace_mul_mono (flow_precision_bounds h hf ht.1).2 (zero_le_one (α := Mat d))
    simp only [mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul] at h1
    have h2 : 0 ≤ ((a 0).2⁻¹).trace := (hf.posDef 0 le_rfl).inv.posSemidef.trace_nonneg
    have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    have h4 : 0 ≤ β * d := mul_nonneg (h.pos.le.trans h.le) d.cast_nonneg
    have h5 := Real.exp_pos (-t)
    nlinarith
  · refine le_trans (max_le ?_ ?_) (le_max_right _ _)
    · exact ((norm_fst_le (a t)).trans (hA t ht)).trans (le_max_left _ _)
    · refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right _ _)
      change ‖CFC.sqrt (a t).2‖ ^ 2 ≤ B
      have hp := hf.posDef t ht.1
      rw [normF, frobSq_eq_trace, (posDef_isSymm (sqrt_posDef hp)).eq, sqrt_mul_sqrt hp]
      exact (le_abs_self _).trans (hB t ht)

theorem flow_unique_aux (h : Normalized V α β) {a b : ℝ → Param d} (ha : IsFlow V a)
    (hb : IsFlow V b) (h0 : a 0 = b 0) {t : ℝ} (ht : 0 ≤ t) : a t = b t := by
  obtain ⟨N, hN⟩ := flow_mem_region h ha t
  obtain ⟨M, hM⟩ := flow_mem_region h hb t
  obtain ⟨K, hK⟩ := region_lipschitz h (max N M)
  have hc : ∀ {a : ℝ → Param d}, IsFlow V a → ContinuousOn a (Icc 0 t) := fun hf s hs =>
    ((flow_deriv hf hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hd : ∀ {a : ℝ → Param d}, IsFlow V a → ∀ s ∈ Ico 0 t,
      HasDerivWithinAt a (flowField V (psi (a s))) (Ici s) s := fun hf s hs =>
    (flow_deriv hf hs.1).mono (Ici_subset_Ici.2 hs.1)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ a => flowField V (psi a))
    (s := fun _ => region d (max N M)) (fun _ _ => hK) (hc ha) (hd ha) (fun s hs => ?_)
    (hc hb) (hd hb) (fun s hs => ?_) h0 (right_mem_Icc.2 ht)
  · obtain ⟨h1, h2, h3⟩ := hN s (Ico_subset_Icc_self hs)
    exact ⟨h1, h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2, h3⟩ := hM s (Ico_subset_Icc_self hs)
    exact ⟨h1, h2.trans (le_max_right _ _), h3.trans (le_max_right _ _)⟩

theorem normalized (h : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := h.bounds
  exact ⟨α, β, h.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩

end Field

end ExistenceAux

variable {d : ℕ} {V : Vec d → ℝ}

/-- From every initial point of `𝒜` the flow exists for all `t ≥ 0`. -/
theorem exists_flow (hV : UniformCurvature V) {a₀ : Param d} (h₀ : a₀.2.PosDef) :
    ∃ a : ℝ → Param d, IsFlow V a ∧ a 0 = a₀ := by
  obtain ⟨α, β, h⟩ := ExistenceAux.normalized hV
  exact ExistenceAux.exists_flow_aux h h₀

theorem flow_unique (hV : UniformCurvature V) {a b : ℝ → Param d} (ha : IsFlow V a)
    (hb : IsFlow V b) (h0 : a 0 = b 0) {t : ℝ} (ht : 0 ≤ t) : a t = b t := by
  obtain ⟨α, β, h⟩ := ExistenceAux.normalized hV
  exact ExistenceAux.flow_unique_aux h ha hb h0 ht

end FisherRaoGVI
