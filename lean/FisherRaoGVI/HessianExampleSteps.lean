module

public import FisherRaoGVI.Basic
public import FisherRaoGVI.ConditionNumbers
public import FisherRaoGVI.HessianExample
public import FisherRaoGVI.HessianSharp
public import FisherRaoGVI.HessianVariance
public import FisherRaoGVI.KL
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.Main
public import FisherRaoGVI.Sampling
public import FisherRaoGVI.Spectral
public import Mathlib.Tactic

/-! # Proposition 5.2: the displayed steps of the proof in Appendix C.2 -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

/-- Completing the square in the proof of Proposition 5.2, with its remainder:
`(κ + 1) tr(LM) - κ tr L² - tr M² = (κ - 1)²/(4κ) ‖M‖_F² - κ ‖L - (κ + 1)/(2κ) M‖_F²`. -/
theorem complete_square_eq {d : ℕ} {L M : Mat d} (hL : L.IsSymm) (hM : M.IsSymm) {κ : ℝ}
    (hκ : 0 < κ) :
    (κ + 1) * (L * M).trace - κ * (L * L).trace - (M * M).trace =
      (κ - 1) ^ 2 / (4 * κ) * frobSq M - κ * frobSq (L - ((κ + 1) / (2 * κ)) • M) := by
  rw [frobSq_eq_trace, frobSq_eq_trace, (hL.sub (hM.smul _)).eq, hM.eq]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm M L]
  field_simp
  ring

/-- The constants of the sharpness example: `β / α = κ` and `(1 - p) α + p β = 1` for
`α = (κ + 1)/(2κ)`, `β = (κ + 1)/2`, `p = 1/(κ + 1)`. -/
theorem hessianSharp_constants {κ : ℝ} (hκ : 1 < κ) :
    (κ + 1) / 2 / ((κ + 1) / (2 * κ)) = κ ∧
      (1 - 1 / (κ + 1)) * ((κ + 1) / (2 * κ)) + 1 / (κ + 1) * ((κ + 1) / 2) = 1 := by
  have h0 : 0 < κ := by linarith
  constructor <;> field_simp
  ring

open HessianExampleAux in
/-- `E[ψ((Z² - q - ε)/ε)] ≤ p ≤ E[ψ((Z² - q + ε)/ε)]` when `P(Z² > q) = p`: the reason why the
threshold `t_ε ∈ [q - ε, q + ε]` exists. -/
theorem hessianSharp_step_bounds {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {p q ε : ℝ}
    (hq : (gaussianReal 0 1).real {z | q < z ^ 2} = p) (hε : 0 < ε) :
    ∫ z, ψ ((z ^ 2 - q - ε) / ε) ∂gaussianReal 0 1 ≤ p ∧
      p ≤ ∫ z, ψ ((z ^ 2 - q + ε) / ε) ∂gaussianReal 0 1 := by
  have hi : Integrable (ind q) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (ind_meas q) (.of_forall (ind_norm q))
  have h1 := step_int hψ ε (q + ε)
  have h2 := step_int hψ ε (q - ε)
  simp only [← sub_sub, sub_sub_eq_add_sub, add_sub_right_comm] at h1 h2
  rw [← hq, ← ind_int]
  refine ⟨integral_mono h1 hi fun z => ?_, integral_mono hi h2 fun z => ?_⟩ <;>
    by_cases h : q < z ^ 2 <;> simp only [ind, h, if_true, if_false]
  · exact step_le hψ _
  · exact (hψ.zero _ (by rw [div_le_iff₀ hε]; linarith)).le
  · exact (hψ.one _ (by rw [le_div_iff₀ hε]; linarith)).ge
  · exact step_nonneg hψ _

open HessianExampleAux HessianSharpAux in
/-- `∇²V_ε = α I` at the origin and `∇²V_ε = β I` when every coordinate is large. -/
theorem hessianSharpV_hess (d : ℕ) {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) (κ : ℝ) {ε t : ℝ}
    (hε : 0 < ε) (ht : ε ≤ t) :
    hess (hessianSharpV d ψ κ ε t) 0 = ((κ + 1) / (2 * κ)) • (1 : Mat d) ∧
      ∀ x : Vec d, (∀ i, t + ε ≤ x i ^ 2) →
        hess (hessianSharpV d ψ κ ε t) x = ((κ + 1) / 2) • (1 : Mat d) := by
  obtain ⟨-, hv1, hv2⟩ := profile hψ κ ε t
  have hH : ∀ x, hess (hessianSharpV d ψ κ ε t) x = _ := sep_hess (d := d) hv1 hv2
  refine ⟨?_, fun x hx => ?_⟩ <;> rw [hH, Matrix.smul_one_eq_diagonal] <;>
    refine congrArg _ (funext fun i => ?_)
  · rw [hessianSharpCurv, hψ.zero _ (by rw [div_le_iff₀ hε]; simp; linarith), mul_zero, add_zero]
  · rw [hessianSharpCurv, hψ.one _ (by rw [le_div_iff₀ hε]; linarith [hx i]), mul_one,
      add_sub_cancel]

namespace HessianExampleStepsAux

open ConditionNumbersAux

/-- `a P⁻¹ ≼ c I` gives `a ≤ c λ_min(P)`. -/
theorem le_mul_least {d : ℕ} {P : Mat d} (hP : P.PosDef) {a c l : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : a • P⁻¹ ≤ c • (1 : Mat d)) (hl : IsLeast (spectrum ℝ P) l) : a ≤ c * l := by
  have h1 := inv_anti (hP.inv.smul ha) h
  rw [KappaAux.smul_inv hP.inv ha, inv_inv_posDef hP, MainAux.inv_smul_one hc] at h1
  have h2 := MainAux.smul_mono_right h1 ha.le
  rw [smul_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, ← div_eq_mul_inv] at h2
  exact (div_le_iff₀' hc).1 ((le_spectrum_iff (posDef_isSymm hP)).2 h2 l hl.1)

/-- `c I ≼ b P⁻¹` gives `c λ_max(P) ≤ b`. -/
theorem mul_greatest_le {d : ℕ} {P : Mat d} (hP : P.PosDef) {b c L : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : c • (1 : Mat d) ≤ b • P⁻¹) (hL : IsGreatest (spectrum ℝ P) L) : c * L ≤ b := by
  have h1 := inv_anti (MainAux.one_posDef_smul hc) h
  rw [KappaAux.smul_inv hP.inv hb, inv_inv_posDef hP, MainAux.inv_smul_one hc] at h1
  have h2 := MainAux.smul_mono_right h1 hb.le
  rw [smul_smul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul, ← div_eq_mul_inv] at h2
  exact (le_div_iff₀' hc).1 ((spectrum_le_iff (posDef_isSymm hP)).2 h2 L hL.1)

end HessianExampleStepsAux

open HessianExampleStepsAux HessianExampleAux HessianSharpAux in
/-- `κ_P ≥ β λ_max(P) / (α λ_min(P)) ≥ κ` for every `P ≻ 0`, where `l` and `L` are the extreme
eigenvalues of `P`. -/
theorem hessianSharpV_kappaRel_lower (d : ℕ) [NeZero d] {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ)
    {κ ε t : ℝ} (hκ : 1 < κ) (hε : 0 < ε) (ht : ε ≤ t) {P : Mat d} (hP : P.PosDef) {l L : ℝ}
    (hl : IsLeast (spectrum ℝ P) l) (hL : IsGreatest (spectrum ℝ P) L) :
    (κ + 1) / 2 * L / ((κ + 1) / (2 * κ) * l) ≤ kappaRel (hessianSharpV d ψ κ ε t) P ∧
      κ ≤ (κ + 1) / 2 * L / ((κ + 1) / (2 * κ) * l) := by
  obtain ⟨a0, a1, a2, a3⟩ := alpha_pos hκ
  obtain ⟨hv, hv1, hv2⟩ := profile hψ κ ε t
  have hN : Normalized (hessianSharpV d ψ κ ε t) ((κ + 1) / (2 * κ)) ((κ + 1) / 2) := by
    refine ⟨by exact_mod_cast contDiff_infty.1 (sep_contDiff (d := d) hv) 2, a0, by linarith,
      fun θ => ?_⟩
    rw [show hess (hessianSharpV d ψ κ ε t) θ = _ from sep_hess hv1 hv2 θ, smul_one_le_diagonal,
      diagonal_le_smul_one]
    exact ⟨fun i => (curv_bounds hψ hκ ε t _).1, fun i => (curv_bounds hψ hκ ε t _).2⟩
  obtain ⟨hb, hα, hαβ⟩ := curvature_rel (ConditionNumbersAux.uniformCurvature_of hN) hP
  obtain ⟨h0, h1⟩ := hessianSharpV_hess d hψ κ hε ht
  have hβ0 := a0.trans_le hN.le
  have h2 := le_mul_least hP hα a0 (h0 ▸ (hb 0).1) hl
  have h3 := mul_greatest_le hP (hα.trans_le hαβ) hβ0
    (h1 (WithLp.toLp 2 fun _ => 1 + t + ε) (fun _ => by simp only; nlinarith) ▸ (hb _).2) hL
  have hl0 : 0 < l := pos_of_mul_pos_right (hα.trans_le h2) a0.le
  refine ⟨div_le_div₀ (hα.le.trans hαβ) h3 hα h2, ?_⟩
  rw [le_div_iff₀ (by positivity), ← mul_assoc, a3]
  exact mul_le_mul_of_nonneg_left (hl.2 hL.1) hβ0.le

open HessianExampleAux in
/-- `v_ε''(Z) → α + (β - α) 1{Z² > q}` almost surely as `ε ↓ 0`, for any thresholds
`t_ε ∈ [q - ε, q + ε]`. -/
theorem hessianSharpCurv_tendsto {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) (κ : ℝ) {q : ℝ} (hq0 : 0 < q)
    {t : ℝ → ℝ} (ht : ∀ ε, 0 < ε → ε < q / 3 → t ε ∈ Set.Icc (q - ε) (q + ε)) :
    ∀ᵐ z ∂gaussianReal 0 1, Tendsto (fun ε => hessianSharpCurv ψ κ ε (t ε) z) (𝓝[>] 0)
      (𝓝 ((κ + 1) / (2 * κ) +
        ((κ + 1) / 2 - (κ + 1) / (2 * κ)) * if q < z ^ 2 then 1 else 0)) := by
  filter_upwards [ae_ne q] with z hz
  have hz' : 0 < |z ^ 2 - q| := abs_pos.2 (sub_ne_zero.2 hz)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < q / 3),
    Ioo_mem_nhdsGT (by positivity : 0 < |z ^ 2 - q| / 2)] with ε h1 h2
  obtain ⟨t1, t2⟩ := ht ε h1.1 h1.2
  have h3 := h2.2
  rcases lt_or_gt_of_ne hz with h | h
  · rw [abs_of_neg (by linarith)] at h3
    rw [hessianSharpCurv, hψ.zero _ (by rw [div_le_iff₀ h1.1]; linarith), if_neg h.not_gt]
  · rw [abs_of_pos (by linarith)] at h3
    rw [hessianSharpCurv, hψ.one _ (by rw [le_div_iff₀ h1.1]; linarith), if_pos h]

/-- Proof of Proposition 5.2, sharpness: there is a smooth nondecreasing function `ψ` equal to zero
on `(-∞, -1]` and one on `[1, ∞)`. -/
theorem exists_isSmoothStep : ∃ ψ, IsSmoothStep ψ := HessianExampleAux.exists_smoothStep

/-- Proposition 5.2, sharpness: for every `d ≥ 1` and `κ > 1` there is a family `V_ε`,
`0 < ε < ε₀`, of smooth strongly convex potentials with `a⋆ = (0, I)` and `κ_aff = κ` for which
`Ψ(a⋆) → d (κ - 1)² / (4κ)` as `ε ↓ 0`. -/
theorem hessVar_sharp_family (d : ℕ) [NeZero d] {κ : ℝ} (hκ : 1 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ V : ℝ → Vec d → ℝ,
      (∀ ε, 0 < ε → ε < ε₀ → ContDiff ℝ ∞ (V ε) ∧ UniformCurvature (V ε) ∧
        IsOptimal (V ε) (0, 1) ∧ kappaAff (V ε) = κ) ∧
      Tendsto (fun ε => hessVar (V ε) (0, 1)) (𝓝[>] 0) (𝓝 (d * (κ - 1) ^ 2 / (4 * κ))) := by
  obtain ⟨ψ, hψ⟩ := exists_isSmoothStep
  obtain ⟨q, hq, -, t, h1, h2⟩ := hessianSharpV_sharp d hψ hκ
  exact ⟨q / 3, by positivity, fun ε => hessianSharpV d ψ κ ε (t ε),
    fun ε h3 h4 => (h1 ε h3 h4).2.2, h2⟩

open HessianExampleAux HessianSharpAux in
/-- The last display in the proof of Proposition 5.2, with `α = (κ + 1)/(2κ)`, `β = (κ + 1)/2`,
`p = 1/(κ + 1)` and admissible thresholds `t_ε`:
`Ψ(a⋆) = d E[(v_ε''(Z) - 1)²] → d ((1 - p) (1 - α)² + p (β - 1)²) = d (κ - 1)² / (4κ)`. -/
theorem hessianSharpV_limit_chain (d : ℕ) {ψ : ℝ → ℝ} (hψ : IsSmoothStep ψ) {κ q : ℝ} (hκ : 1 < κ)
    (hq0 : 0 < q) (hq : (gaussianReal 0 1).real {z | q < z ^ 2} = 1 / (κ + 1)) {t : ℝ → ℝ}
    (ht : ∀ ε, 0 < ε → ε < q / 3 → t ε ∈ Set.Icc (q - ε) (q + ε) ∧
      ∫ z, hessianSharpCurv ψ κ ε (t ε) z ∂gaussianReal 0 1 = 1) :
    let L : ℝ := d * ((1 - 1 / (κ + 1)) * (1 - (κ + 1) / (2 * κ)) ^ 2 +
      1 / (κ + 1) * ((κ + 1) / 2 - 1) ^ 2)
    (∀ ε, 0 < ε → ε < q / 3 →
      Integrable (fun z => (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2) (gaussianReal 0 1) ∧
      hessVar (hessianSharpV d ψ κ ε (t ε)) (0, 1) =
        d * ∫ z, (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2 ∂gaussianReal 0 1) ∧
      Tendsto (fun ε => (d : ℝ) * ∫ z, (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2 ∂gaussianReal 0 1)
        (𝓝[>] 0) (𝓝 L) ∧
      L = d * (κ - 1) ^ 2 / (4 * κ) := by
  intro L
  have hL : L = d * (κ - 1) ^ 2 / (4 * κ) := by
    have : κ + 1 ≠ 0 := by linarith
    have : κ ≠ 0 := by linarith
    simp only [L]
    field_simp
    ring
  have h1 (ε : ℝ) (h3 : 0 < ε) (h4 : ε < q / 3) :
      Integrable (fun z => (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2) (gaussianReal 0 1) ∧
      hessVar (hessianSharpV d ψ κ ε (t ε)) (0, 1) =
        d * ∫ z, (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2 ∂gaussianReal 0 1 := by
    obtain ⟨-, hv1, hv2⟩ := profile hψ κ ε (t ε)
    have hc := (curv_contDiff hψ κ ε (t ε)).continuous
    have hi : Integrable (fun z => (hessianSharpCurv ψ κ ε (t ε) z - 1) ^ 2)
        (gaussianReal 0 1) := by
      refine Integrable.of_bound (C := (κ + 1) ^ 2) (by fun_prop) (.of_forall fun z => ?_)
      have a0 := (alpha_pos hκ).1
      have := curv_bounds hψ hκ ε (t ε) z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith) (by linarith)
    exact ⟨hi, sep_hessVar hv1 hv2 hc (ht ε h3 h4).2 hi⟩
  refine ⟨h1, ?_, hL⟩
  rw [hL]
  refine (hessianSharpV_tendsto d hψ hκ hq0 hq ht).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < q / 3 by positivity)] with ε hε
  exact (h1 ε hε.1 hε.2).2

end FisherRaoGVI
