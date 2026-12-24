module

public import FisherRaoGVI.Basic
public import FisherRaoGVI.Existence
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.LocalDeficit
public import FisherRaoGVI.LocalDefs
public import FisherRaoGVI.LocalIdentities
public import FisherRaoGVI.LocalSharp
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.SharpExtend
public import FisherRaoGVI.SharpRates
public import FisherRaoGVI.ShellDefs
public import FisherRaoGVI.ShellExample
public import FisherRaoGVI.ShellGeometry
public import FisherRaoGVI.ShellPotential
public import FisherRaoGVI.ShellSpectral
public import FisherRaoGVI.Stein
public import FisherRaoGVI.Stochastic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Support

/-! # Appendix D.4: steps in the proofs of Theorem 6.5 and Corollary 6.6

The reference `H₀ = diag((4h)⁻¹, I_k / 2)`, the steps of the shell estimates and of the tuning (D.14), the
scales of the bump, and the Bregman deficit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

open ShellExampleAux ShellPotentialAux ShellSpectralAux

/-- The Hessian in the inactive region, `H₀ = diag((4h)⁻¹, I_k / 2)`. -/
noncomputable def shellH0 (k : ℕ) (h : ℝ) : Mat (k + 1) :=
  Matrix.diagonal (Fin.cons (1 / (4 * h)) fun _ => 1 / 2)

/-- `H₀` is positive definite. -/
theorem shellH0_posDef (k : ℕ) {h : ℝ} (hh : 0 < h) : (shellH0 k h).PosDef :=
  H0_posDef (by positivity) (by norm_num)

/-- `wᵀ H₀ w = w₁² / (4h) + ‖w_y‖² / 2`. -/
theorem shellH0_quad {k : ℕ} (h : ℝ) (w : Vec (k + 1)) :
    w.ofLp ⬝ᵥ shellH0 k h *ᵥ w.ofLp = 1 / (4 * h) * w 0 ^ 2 + 1 / 2 * q w w := H0_quad w

/-- The weighted Cauchy-Schwarz bound
`(σ w₁ + yᵀw_y / r(y))² ≤ (4hσ² + 2 ‖y‖² / r(y)²) wᵀ H₀ w`. -/
theorem shell_weighted_cauchy {k : ℕ} [NeZero k] {h : ℝ} (hh : 0 < h) (σ : ℝ)
    (θ w : Vec (k + 1)) : (σ * w 0 + q θ w / rad θ) ^ 2 ≤
      (4 * h * σ ^ 2 + 2 * (q θ θ / rad θ ^ 2)) * (w.ofLp ⬝ᵥ shellH0 k h *ᵥ w.ofLp) := by
  have hr := rad_pos θ
  rw [shellH0_quad]
  obtain ⟨A, hA⟩ : ∃ A, A = q θ w / rad θ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = q θ θ / rad θ ^ 2 := ⟨_, rfl⟩
  have hQ := q_nonneg w
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (q_nonneg θ) (sq_nonneg _)
  have h1 : A ^ 2 ≤ B * q w w := by
    rw [hA, hB, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (q_cauchy θ w) (sq_nonneg _)
  rw [← hA, ← hB]
  -- the cross term, by the inequality of arithmetic and geometric means
  have h2 : 2 * (σ * w 0) * A ≤ 2 * h * σ ^ 2 * q w w + B * w 0 ^ 2 / (2 * h) := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    have e : (2 * h * σ ^ 2 * q w w) * (B * w 0 ^ 2 / (2 * h)) =
        (σ * w 0) ^ 2 * (B * q w w) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (σ * w 0))
    nlinarith [sq_nonneg (2 * h * σ ^ 2 * q w w - B * w 0 ^ 2 / (2 * h))]
  calc _ = (σ * w 0) ^ 2 + 2 * (σ * w 0) * A + A ^ 2 := by ring
    _ ≤ (σ * w 0) ^ 2 + (2 * h * σ ^ 2 * q w w + B * w 0 ^ 2 / (2 * h)) + B * q w w := by gcongr
    _ = _ := by field_simp; ring

/-- `diag(0, ∇²r(y)) ≼ 2 k^{-1/2} H₀`. -/
theorem radHess_le {k : ℕ} [NeZero k] {h : ℝ} (hh : 0 < h) (θ : Vec (k + 1)) :
    radHess θ ≤ (2 / √k) • shellH0 k h := by
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  have hs : (radHess θ).IsSymm := by
    rw [Matrix.IsSymm, ← hess_rad]
    ext i j
    simp only [Matrix.transpose_apply, hess, Matrix.of_apply, fderiv_fderiv_rad]
    rw [q_comm (EuclideanSpace.single j 1)]; ring
  refine le_of_quad hs (by rw [Matrix.IsSymm, Matrix.transpose_smul, shellH0,
    Matrix.diagonal_transpose]) fun v => ?_
  have e1 := hess_bilin (rad : Vec (k + 1) → ℝ) θ (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [hess_rad, fderiv_fderiv_rad] at e1
  have e2 := shellH0_quad (k := k) h (WithLp.toLp 2 v)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine (e1.symm.trans_le (radial_le θ (WithLp.toLp 2 v))).trans ?_
  rw [e2]
  have : 0 ≤ 2 / √(k : ℝ) * (1 / (4 * h) * (WithLp.toLp 2 v : Vec (k + 1)) 0 ^ 2) := by positivity
  calc _ = 2 / √(k : ℝ) * (1 / 2 * q (WithLp.toLp 2 v) (WithLp.toLp 2 v)) := by ring
    _ ≤ _ := by linarith

/-- Curvature relative to `H₀`: `(σ w₁ + yᵀw_y / r)² ≲ wᵀ H₀ w`,
`H₀ ≼ ∇²V_{k,ℓ} ≼ C (h / p_tail) H₀`, and `κ_P ≤ C h / p_tail` for `P = H₀⁻¹`. -/
theorem shell_reference {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ →
        (∀ θ w : Vec (k + 1), (σ * w 0 + q θ w / rad θ) ^ 2 ≤
          C * (w.ofLp ⬝ᵥ shellH0 k h *ᵥ w.ofLp)) ∧
        (∀ θ, shellH0 k h ≤ hess (shellV k h σ) θ ∧
          hess (shellV k h σ) θ ≤ (C * (h / tailProb k h)) • shellH0 k h) ∧
        kappaRel (shellV k h σ) (shellH0 k h)⁻¹ ≤ C * (h / tailProb k h) := by
  obtain ⟨ε, E, hε, hE, H⟩ := exists_nums hc
  have hc4 : 0 < 100 * c ^ 4 := by
    have : 0 < c := by linarith
    positivity
  have hE2 : E ≤ E ^ 2 := le_self_pow₀ hE two_ne_zero
  refine ⟨ε, 11 * E ^ 2 + 100 * c ^ 4, hε, by linarith, fun k l h R hk hl hlk σ T => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have N := ((H k l h R (by linarith) hl hlk).2 σ T).2
  have hh := R.h_pos
  have hp := R.tail_pos
  have hQ := shellH0_posDef k hh
  have hb (θ : Vec (k + 1)) : shellH0 k h ≤ hess (shellV k h σ) θ ∧
      hess (shellV k h σ) θ ≤ ((11 * E ^ 2 + 100 * c ^ 4) * (h / tailProb k h)) • shellH0 k h := by
    rw [shellV_eq hh.le]
    obtain ⟨h1, h2⟩ := pot_bounds' (k := k) (r₀ := shellRadius k h) (σ := σ)
      (m := mI k (hazard k h) (shellRadius k h) σ) N.w0.le N.ω0 (by positivity : 0 < 1 / (4 * h)) θ
    refine ⟨h1, h2.trans (SharpExtendAux.smul_mono_left hQ.posSemidef.nonneg ?_)⟩
    exact N.gam.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨fun θ w => (shell_weighted_cauchy hh σ θ w).trans ?_, hb, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by
      rw [shellH0_quad]; have := q_nonneg w; positivity)
    have h1 : q θ θ / rad θ ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (rad_pos θ) 2), rad_sq]; linarith
    linarith [N.σ_up]
  · rw [← div_one (_ * _)]
    exact kappaRel_le (conclusions N T).curvature hQ one_pos fun θ => by
      rw [one_smul]; exact hb θ

/-- Extending the reference `P = H₀⁻¹` by the identity: `κ_P ≤ C h / p_tail` for `V_{k,ℓ}` with `m`
added independent standard Gaussian coordinates and `P = diag(H₀⁻¹, I_m)`. -/
theorem shell_reference_extend {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ → ∀ m : ℕ,
        kappaRel (extendV m (shellV k h σ)) (SharpExtendAux.blk (shellH0 k h)⁻¹ (1 : Mat m)) ≤
          C * (h / tailProb k h) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, H₁⟩ := shell_reference hc
  obtain ⟨ε₂, C₂, hε₂, hC₂, H₂⟩ := shell_estimates_tuned hc
  refine ⟨min ε₁ ε₂, C₁ + C₂, lt_min hε₁ hε₂, by linarith, fun k l h R hk hl hlk σ T m => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have hh := R.h_pos
  have hp := R.tail_pos
  obtain ⟨-, hb, -⟩ := H₁ k l h R (by linarith) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le)) σ T
  have S := (H₂ k l h R (by linarith) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hk0.le))).2 σ T
  have hQ := shellH0_posDef k hh
  have hU := S.curvature
  have : NeZero (k + 1 + m) := ⟨by omega⟩
  have hW := (SharpRatesAux.extendV_assumptions (m := m) hU S.optimal).1
  have hG : (SharpExtendAux.blk (shellH0 k h) (1 : Mat m)).PosDef :=
    SharpExtendAux.posDef_blk hQ Matrix.PosDef.one
  have h1 : 1 ≤ C₁ * (h / tailProb k h) :=
    le_of_smul hQ (by rw [one_smul]; exact (hb 0).1.trans (hb 0).2)
  have e : (SharpExtendAux.blk (shellH0 k h) (1 : Mat m))⁻¹ =
      SharpExtendAux.blk (shellH0 k h)⁻¹ 1 := by
    refine Matrix.inv_eq_right_inv ?_
    have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQ.isUnit)
    rw [← SharpExtendAux.blk_one]
    apply SharpExtendAux.ext_blk <;> intro i j
    · simp [Matrix.mul_apply, Fin.sum_univ_add, ← hi]
    · simp [Matrix.mul_apply, Fin.sum_univ_add]
    · simp [Matrix.mul_apply, Fin.sum_univ_add]
    · simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
  have h2 := kappaRel_le hW hG one_pos fun z => by
    have := SharpExtendAux.ext_bounds (m := m) hU.contDiff le_rfl h1
      (fun θ => by rw [one_smul]; exact hb θ) z
    rwa [← SharpRatesAux.extendV_eq] at this
  rw [e, div_one] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

namespace ShellSpectralStepsAux

/-- `∫_{-∞}^u` of the bump is at most its total mass. -/
theorem ph1_le_total (u : ℝ) : ph1 u ≤ Zb := by
  rcases le_total u 1 with h | h
  · exact (ph1_mono h).trans_eq Zb_eq.symm
  · exact (ph1_eq_Zb h).le

/-- `diag(0, ∇²r(y)) ≽ 0`. -/
theorem radHess_nonneg {k : ℕ} [NeZero k] (θ : Vec (k + 1)) : 0 ≤ radHess θ := by
  have hs : (radHess θ).IsSymm := by
    rw [Matrix.IsSymm, ← hess_rad]
    ext i j
    simp only [Matrix.transpose_apply, hess, Matrix.of_apply, fderiv_fderiv_rad]
    rw [q_comm (EuclideanSpace.single j 1)]; ring
  refine le_of_quad Matrix.isSymm_zero hs fun v => ?_
  have e1 := hess_bilin (rad : Vec (k + 1) → ℝ) θ (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [hess_rad, fderiv_fderiv_rad] at e1
  rw [Matrix.zero_mulVec, dotProduct_zero]
  exact (radial_nonneg θ (WithLp.toLp 2 v)).trans_eq e1

/-- `‖diag(0, ∇²r(y))‖_op ≤ k^{-1/2}`. -/
theorem radHess_opNorm {k : ℕ} [NeZero k] (θ : Vec (k + 1)) :
    matOpNorm (radHess θ) ≤ (√(k : ℝ))⁻¹ := by
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  have hr := rad_pos θ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖act (radHess θ) v‖ ≤ _
  have e0 : act (radHess θ) v 0 = 0 := by
    change (radHess θ *ᵥ v.ofLp) 0 = 0
    simp [radHess, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_mulVec]
  have es (i : Fin k) : act (radHess θ) v i.succ =
      v i.succ * (rad θ)⁻¹ - θ i.succ * (q θ v * (rad θ ^ 3)⁻¹) := by
    change (radHess θ *ᵥ v.ofLp) i.succ = _
    simp [radHess, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_mulVec, dotProduct, Fin.sum_univ_succ, q]
    ring
  have hq : ‖act (radHess θ) v‖ ^ 2 = q v v * (rad θ)⁻¹ ^ 2 -
      2 * (q θ v * (rad θ)⁻¹ * (q θ v * (rad θ ^ 3)⁻¹)) + q θ θ * (q θ v * (rad θ ^ 3)⁻¹) ^ 2 := by
    rw [ShellExampleAux.norm_sq_eq, e0, q]
    simp only [es]
    generalize q θ v * (rad θ ^ 3)⁻¹ = t
    simp only [q, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    rw [zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h1 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (q θ v * (rad θ ^ 3)⁻¹))
  have h3 : rad θ ^ 2 * (q θ v * (rad θ ^ 3)⁻¹) ^ 2 =
      q θ v * (rad θ)⁻¹ * (q θ v * (rad θ ^ 3)⁻¹) := by field_simp
  have h4 : 0 ≤ rad θ ^ 2 * (q θ v * (rad θ ^ 3)⁻¹) ^ 2 := by positivity
  have h5 : (rad θ)⁻¹ ^ 2 ≤ (√(k : ℝ))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hx (rad_ge θ)) 2
  calc _ ≤ q v v * (rad θ)⁻¹ ^ 2 := by rw [hq]; linarith
    _ ≤ ‖v‖ ^ 2 * (√(k : ℝ))⁻¹ ^ 2 :=
      mul_le_mul (q_le_norm v) h5 (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- `‖c n nᵀ‖_op = c ‖n‖²`. -/
theorem matOpNorm_smul_outer {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : Fin d → ℝ) :
    matOpNorm (c • Matrix.vecMulVec n n) = c * ‖(WithLp.toLp 2 n : Vec d)‖ ^ 2 := by
  have e : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec n n) =
      InnerProductSpace.rankOne ℝ (WithLp.toLp 2 n : Vec d) (WithLp.toLp 2 n) := by
    ext v i
    change (Matrix.vecMulVec n n *ᵥ v.ofLp) i = _
    simp [Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      mul_comm]
  rw [matOpNorm, map_smul, norm_smul, e, InnerProductSpace.norm_rankOne, Real.norm_of_nonneg hc, sq]

/-- `‖(σ, y / r(y))‖² = σ² + ‖y‖² / r(y)²`. -/
theorem shellNormal_norm_sq {k : ℕ} (σ : ℝ) (θ : Vec (k + 1)) :
    ‖(WithLp.toLp 2 (shellNormal σ θ) : Vec (k + 1))‖ ^ 2 = σ ^ 2 + q θ θ / rad θ ^ 2 := by
  rw [ShellExampleAux.norm_sq_eq, q, q, Finset.sum_div]
  simp only [shellNormal, Fin.cons_zero, Fin.cons_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end ShellSpectralStepsAux

open ShellSpectralStepsAux

/-- The slope of the profile: `0 ≤ ψ' ≤ 1`, `ψ' = 0` on `(-∞, -1/ω]`, and `ψ' = 1` on `[1/ω, ∞)`. -/
theorem shellSlope_range {w : ℝ} (hw : 0 < w) (v : ℝ) : 0 ≤ shellSlope w v ∧ shellSlope w v ≤ 1 ∧
    (v ≤ -(1 / w) → shellSlope w v = 0) ∧ (1 / w ≤ v → shellSlope w v = 1) := by
  have hZ := Zb_pos
  refine ⟨shellSlope_nonneg w v, ?_, fun h => ?_, fun h => ?_⟩ <;> rw [shellSlope_eq]
  · exact (div_le_one hZ).2 (ph1_le_total _)
  · rw [ph1_zero, zero_div]
    have := mul_le_mul_of_nonneg_left h hw.le
    rwa [mul_neg, mul_one_div_cancel hw.ne'] at this
  · rw [ph1_eq_Zb, div_self hZ.ne']
    have := mul_le_mul_of_nonneg_left h hw.le
    rwa [mul_one_div_cancel hw.ne'] at this

/-- For the lower bound on `E[ψ']`: on `|T| ≤ 1`, `ω⁻¹ + σ ≤ r(Y) - r₀ ≤ 2 ω⁻¹ + σ` one has `ψ' = 1` and
`r(Y) ≍ √k`. -/
theorem shell_slope_event {c : ℝ} (hc : 1 ≤ c) {k : ℕ} [NeZero k] {l h : ℝ} (R : RadialBounds c k l h)
    (hl : 1 ≤ l) {σ : ℝ} (hσ : 0 ≤ σ) (hs : hazard k h * σ ≤ 1) {θ : Vec (k + 1)} (ht : |θ 0| ≤ 1)
    (h1 : (hazard k h)⁻¹ + σ ≤ rad θ - shellRadius k h)
    (h2 : rad θ - shellRadius k h ≤ 2 * (hazard k h)⁻¹ + σ) :
    shellSlope (hazard k h) (shellCoord h σ θ) = 1 ∧ Comparable (4 * c ^ 2) (rad θ) √k := by
  have hω := hazard_pos (k := k) R.h_pos.le
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (NeZero.pos k)
  have hx : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hk1
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hσ' : σ ≤ (hazard k h)⁻¹ := by rwa [← one_div, le_div_iff₀' hω]
  have hinv : (hazard k h)⁻¹ ≤ c ^ 2 := by
    have e1 : √(k : ℝ) ≤ c * h := by
      have := R.h_scale.1
      rw [div_le_iff₀ (by linarith)] at this
      refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans_eq (mul_comm _ _))
      nlinarith
    have e2 := R.hazard_scale.1
    rw [div_div, div_le_iff₀ (by positivity)] at e2
    rw [inv_le_iff_one_le_mul₀ hω]
    refine le_of_mul_le_mul_left ?_ R.h_pos
    calc h * 1 ≤ hazard k h * (√k * c) := by linarith
      _ ≤ hazard k h * (c * h * c) := by gcongr
      _ = _ := by ring
  refine ⟨(shellSlope_range hω _).2.2.2 ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le ht) hσ
    rw [shellCoord, one_div]; linarith
  · exact (div_le_self (by positivity) (by nlinarith)).trans (rad_ge θ)
  · have := R.radius_scale.2
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg c), mul_le_mul_of_nonneg_right hc2 (zero_le_one.trans hx)]

/-- `ψ'' ≲ ω`, with constant one for the bump used here. -/
theorem shellCurv_le {w : ℝ} (hw : 0 ≤ w) (v : ℝ) : shellCurv w v ≤ w := by
  rw [shellCurv_eq]
  exact (div_le_self (mul_nonneg hw (ph_nonneg _)) one_le_Zb).trans
    (mul_le_of_le_one_right hw (ph_le_one _))

/-- The Hessian `∇²r(y) = I_k / r(y) - y yᵀ / r(y)³` satisfies `∇²r(y) ≽ 0` and
`‖∇²r(y)‖_op ≤ k^{-1/2}`, stated for `radHess θ = diag(0, ∇²r(y))`. -/
theorem radHess_bounds {k : ℕ} [NeZero k] (θ : Vec (k + 1)) :
    0 ≤ radHess θ ∧ matOpNorm (radHess θ) ≤ (√(k : ℝ))⁻¹ :=
  ⟨radHess_nonneg θ, radHess_opNorm θ⟩

/-- Both terms of the Hessian formula (D.18) of `U_σ` are positive semidefinite:
`ψ'' (σ, y/r)(σ, y/r)ᵀ ≽ 0` and `ψ' diag(0, ∇²r(y)) ≽ 0`. -/
theorem shell_terms_nonneg {k : ℕ} [NeZero k] {h : ℝ} (hh : 0 ≤ h) (σ : ℝ) (θ : Vec (k + 1)) :
    0 ≤ shellCurv (hazard k h) (shellCoord h σ θ) •
      Matrix.vecMulVec (shellNormal σ θ) (shellNormal σ θ) ∧
    0 ≤ shellSlope (hazard k h) (shellCoord h σ θ) • radHess θ :=
  ⟨smul_nonneg (shellCurv_nonneg (hazard_pos hh).le _)
      (Matrix.posSemidef_vecMulVec_self_star (shellNormal σ θ)).nonneg,
    smul_nonneg (shellSlope_nonneg _ _) (radHess_nonneg θ)⟩

/-- The chain for `B_σ`: `ω ≲ √k`, and `B_σ ≲ A_σ / k + p_tail / √k ≲ p_tail / √k` uniformly for
`ω σ ≤ 1`. -/
theorem shellB_chain {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (k : ℕ) (l h : ℝ),
    RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      hazard k h ≤ C * √k ∧ ∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 →
        shellB k h σ ≤ C * (shellA k h σ / k + tailProb k h / √k) ∧
        shellA k h σ / k + tailProb k h / √k ≤ C * (tailProb k h / √k) := by
  obtain ⟨ε, C, hε, hC, H⟩ := shell_mass hc
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  refine ⟨min ε 1, C * c ^ 2 + C + 1, lt_min hε one_pos, by nlinarith,
    fun k l h R hk hl hlk => ?_⟩
  have hp := R.tail_pos
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hω0 : 0 ≤ hazard k h := le_trans (by have := R.h_pos; positivity) R.hazard_scale.1
  have hω : hazard k h ≤ c ^ 2 * √k := by
    have h1 : √(k * l) ≤ k := by
      refine Real.sqrt_le_iff.2 ⟨hk0.le, ?_⟩
      have := hlk.trans (mul_le_mul_of_nonneg_right (min_le_right ε 1) hk0.le)
      nlinarith
    calc _ ≤ c * (h / √k) := R.hazard_scale.2
      _ ≤ c * (c * k / √k) := by gcongr; exact R.h_scale.2.trans (by gcongr)
      _ = c ^ 2 * (k / √k) := by ring
      _ = _ := by rw [Real.div_sqrt]
  refine ⟨hω.trans (mul_le_mul_of_nonneg_right (by nlinarith) hx.le), fun σ hσ hs => ?_⟩
  obtain ⟨A, B, -⟩ := H k l h R (by nlinarith) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le)) σ hσ hs
  have hT : 0 < tailProb k h / √k := by positivity
  have h3 : shellA k h σ / k ≤ C * c ^ 2 * (tailProb k h / √k) := by
    calc _ ≤ C * (hazard k h * tailProb k h) / k := by gcongr; exact A.2
      _ ≤ C * (c ^ 2 * √k * tailProb k h) / k := by gcongr
      _ = C * c ^ 2 * (tailProb k h * (√k / k)) := by ring
      _ = _ := by rw [Real.sqrt_div_self]; ring
  have h4 : 0 ≤ shellA k h σ / k := div_nonneg (le_trans (by positivity) A.1) hk0.le
  constructor
  · refine B.2.trans ?_
    calc _ ≤ C * (shellA k h σ / k + tailProb k h / √k) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  · nlinarith

/-- The sign change behind the tuning (D.14). For every sufficiently small `s` and every
sufficiently large `S`, if `1 ≤ ℓ ≤ ε k` with `ε` small enough, then both `σ² = s / h` and
`σ² = S / h` satisfy `ω σ ≤ 1`, and `σ² A_σ - 2 (1 - 1/(4h)) B_σ` is negative at the first and
positive at the second. -/
theorem shell_sign_change {c : ℝ} (hc : 1 ≤ c) : ∃ C s₀ S₀ : ℝ, 1 ≤ C ∧ 0 < s₀ ∧ s₀ < S₀ ∧
    ∀ S, S₀ ≤ S → ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ) (l h : ℝ),
      RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k → ∀ s, 0 < s → s ≤ s₀ →
        hazard k h * √(s / h) ≤ 1 ∧ hazard k h * √(S / h) ≤ 1 ∧
        s / h * shellA k h √(s / h) - 2 * (1 - 1 / (4 * h)) * shellB k h √(s / h) < 0 ∧
        0 < S / h * shellA k h √(S / h) - 2 * (1 - 1 / (4 * h)) * shellB k h √(S / h) := by
  obtain ⟨ε, C, hε, hC, H⟩ := shell_mass hc
  have hC0 : 0 < C := by linarith
  have hc0 : 0 < c := by linarith
  have hC1 : 1 / C ≤ 1 := (div_le_one hC0).2 hC
  refine ⟨C + c ^ 2, 1 / C, 2 * C, by nlinarith, by positivity, by linarith, fun S hS => ?_⟩
  have hS0 : 0 < S := by linarith
  refine ⟨min ε ((1 / (c ^ 3 * S)) ^ 2), lt_min hε (by positivity),
    fun k l h R hk hl hlk s hs hs1 => ?_⟩
  have hk1 : c ^ 2 ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hh := R.h_pos
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have hω0 := hazard_pos (k := k) hh.le
  have h1 : 1 ≤ h := by
    have a1 := R.h_scale.1
    rw [div_le_iff₀ hc0] at a1
    have a2 : c ≤ √(k * l) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  -- `ω² S ≤ h`, from `ω² / h ≍ √(ℓ / k)`
  have hω : hazard k h ^ 2 * S ≤ h := by
    have a1 : √(l / k) ≤ 1 / (c ^ 3 * S) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (div_le_iff₀ hk0).2 (hlk.trans ?_)⟩
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hk0.le
    have a2 := (hazard_sq_scale hc R).2.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
    rw [div_le_iff₀ hh] at a2
    calc _ ≤ c ^ 3 * (1 / (c ^ 3 * S)) * h * S := by gcongr
      _ = h := by field_simp
  have small {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ S) : hazard k h * √(t / h) ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, ← mul_div_assoc, div_le_one hh]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hω
  have b (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ S) := H k l h R (by nlinarith) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le)) _ (Real.sqrt_nonneg _)
    (small h0 ht)
  have hq : 1 / (4 * h) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq0 : 0 < 1 / (4 * h) := by positivity
  have hsS : s ≤ S := by linarith
  refine ⟨small hs.le hsS, small hS0.le le_rfl, ?_, ?_⟩
  · have b0 := shellB_pos (k := k) hh.le √(s / h)
    have b2 := (b s hs.le hsS).2.2.2
    rw [div_le_iff₀ b0] at b2
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ s / h)
    have b4 : s / h * (C * h * shellB k h √(s / h)) ≤ shellB k h √(s / h) := by
      calc _ = s * C * shellB k h √(s / h) := by field_simp
        _ ≤ 1 * shellB k h √(s / h) := by gcongr; exact (le_div_iff₀ hC0).1 hs1
        _ = _ := one_mul _
    nlinarith
  · have b0 := shellB_pos (k := k) hh.le √(S / h)
    have b2 := (b S hS0.le le_rfl).2.2.1
    rw [le_div_iff₀ b0] at b2
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ S / h)
    have b4 : 2 * shellB k h √(S / h) ≤ S / h * (h / C * shellB k h √(S / h)) := by
      calc _ ≤ S / C * shellB k h √(S / h) := by gcongr; exact (le_div_iff₀ hC0).2 hS
        _ = _ := by field_simp
    nlinarith

/-- The pointwise bounds behind (D.19): `(r(y) - r₀)² ≤ 2 ω⁻² + 2 σ² x²` on the support of `ψ''`,
and `‖y‖² / r(y)³ ≤ k^{-1/2}`. -/
theorem shell_support {k : ℕ} [NeZero k] {h σ : ℝ} (hh : 0 ≤ h) (θ : Vec (k + 1)) :
    (shellCoord h σ θ ∈ tsupport (shellCurv (hazard k h)) →
      (rad θ - shellRadius k h) ^ 2 ≤ 2 * (hazard k h)⁻¹ ^ 2 + 2 * σ ^ 2 * θ 0 ^ 2) ∧
    q θ θ / rad θ ^ 3 ≤ (√(k : ℝ))⁻¹ := by
  constructor
  · intro h1
    have hω := hazard_pos (k := k) hh
    have h2 : |shellCoord h σ θ| ≤ (hazard k h)⁻¹ := by
      refine closure_minimal (t := {v | |v| ≤ (hazard k h)⁻¹}) (fun v hv => ?_)
        (isClosed_le continuous_abs continuous_const) h1
      by_contra h3
      exact hv (shellCurv_eq_zero hω (by rw [one_div]; exact (not_le.1 h3).le))
    have h3 : shellCoord h σ θ ^ 2 ≤ (hazard k h)⁻¹ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : rad θ - shellRadius k h = shellCoord h σ θ - σ * θ 0 := by rw [shellCoord]; ring
    rw [h4]
    nlinarith [sq_nonneg (shellCoord h σ θ + σ * θ 0)]
  · have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
    have hr := rad_pos θ
    rw [← one_div, div_le_div_iff₀ (by positivity) hx, one_mul]
    have h3 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith
    calc _ ≤ rad θ ^ 2 * rad θ := mul_le_mul h3 (rad_ge θ) hx.le (sq_nonneg _)
      _ = _ := by ring

/-- The lower bound for `β_⋆` in (D.20): at `x = 0` and `‖y‖² = k + h` the rank-one term
`ψ'' (σ, y/r)(σ, y/r)ᵀ` of (D.18) has operator norm comparable to `ω`. -/
theorem shell_rank_one {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ → ∀ θ : Vec (k + 1), θ 0 = 0 → q θ θ = k + h →
        Comparable C (matOpNorm (shellCurv (hazard k h) (shellCoord h σ θ) •
          Matrix.vecMulVec (shellNormal σ θ) (shellNormal σ θ))) (hazard k h) := by
  obtain ⟨ε, E, hε, hE, H⟩ := ShellSpectralAux.exists_nums hc
  have hc4 : 0 < c ^ 4 := by positivity
  refine ⟨ε, 100 * c ^ 4 + E + 4, hε, by linarith, fun k l h R hk hl hlk σ T θ h0 hq => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have N := ((H k l h R (by linarith) hl hlk).2 σ T).2
  have hh := R.h_pos
  have hω := N.ω0
  have hZ := Zb_pos
  have hr : rad θ = shellRadius k h := by rw [rad, hq, shellRadius]; congr 1; ring
  have e : shellCurv (hazard k h) (shellCoord h σ θ) = hazard k h / Zb := by
    rw [shellCurv_eq, shellCoord, hr, h0, sub_self, mul_zero, add_zero, mul_zero,
      ph_one (by norm_num), mul_one]
  have hσ : σ ^ 2 ≤ E := (le_mul_of_one_le_left (sq_nonneg σ) N.h1).trans N.σ_up
  have h1 : 1 / 2 ≤ q θ θ / rad θ ^ 2 := by
    rw [hr, radius_sq hh.le, hq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h2 : q θ θ / rad θ ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos (rad_pos θ) 2), rad_sq]; linarith
  rw [matOpNorm_smul_outer (shellCurv_nonneg hω.le _), shellNormal_norm_sq, e]
  constructor
  · calc _ ≤ hazard k h / 4 := div_le_div_of_nonneg_left hω.le (by norm_num) (by linarith)
      _ = hazard k h / 2 * (1 / 2) := by ring
      _ ≤ _ := by gcongr; exacts [Zb_le, by linarith [sq_nonneg σ]]
  · calc _ ≤ hazard k h * (E + 1) :=
          mul_le_mul (div_le_self hω.le one_le_Zb) (by linarith) (by positivity) hω.le
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hω.le

/-! ### Affine conditioning and the shell-normal component -/

/-- Proof of Theorem 6.5, affine conditioning: `4hσ² + 2 ‖y‖² / r(y)² ≲ 1`, hence
`(σ w₁ + yᵀw_y / r(y))² ≤ (4hσ² + 2 ‖y‖² / r(y)²) wᵀ H₀ w ≲ wᵀ H₀ w`. -/
theorem shell_weighted_chain {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ → ∀ θ : Vec (k + 1),
        4 * h * σ ^ 2 + 2 * (q θ θ / rad θ ^ 2) ≤ C ∧
        ∀ w : Vec (k + 1),
          (σ * w 0 + q θ w / rad θ) ^ 2 ≤
            (4 * h * σ ^ 2 + 2 * (q θ θ / rad θ ^ 2)) * (w.ofLp ⬝ᵥ shellH0 k h *ᵥ w.ofLp) ∧
          (4 * h * σ ^ 2 + 2 * (q θ θ / rad θ ^ 2)) * (w.ofLp ⬝ᵥ shellH0 k h *ᵥ w.ofLp) ≤
            C * (w.ofLp ⬝ᵥ shellH0 k h *ᵥ w.ofLp) := by
  obtain ⟨ε, E, hε, hE, H⟩ := exists_nums hc
  have hc0 : 0 < c := by linarith
  have h4 := pow_pos hc0 4
  refine ⟨ε, 4 * E + 2 + 100 * c ^ 4, hε, by linarith, fun k l h R hk hl hlk σ T θ => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have N := ((H k l h R (by linarith) hl hlk).2 σ T).2
  have hh := R.h_pos
  have h1 : q θ θ / rad θ ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos (rad_pos θ) 2), rad_sq]; linarith
  have h2 : 4 * h * σ ^ 2 + 2 * (q θ θ / rad θ ^ 2) ≤ 4 * E + 2 + 100 * c ^ 4 := by
    linarith [N.σ_up]
  refine ⟨h2, fun w => ⟨shell_weighted_cauchy hh σ θ w, mul_le_mul_of_nonneg_right h2 ?_⟩⟩
  rw [shellH0_quad]; have := q_nonneg w; positivity

/-- Proof of Theorem 6.5, extreme Rayleigh quotients: `v ↦ (v² - k) / (√k v)` has derivative bounded
by `2 / √k` for `v ≥ √k`, and is therefore `2 / √k`-Lipschitz there. -/
theorem shell_normal_le {k : ℕ} [NeZero k] :
    (∀ v : ℝ, √(k : ℝ) ≤ v → ∃ D : ℝ,
      HasDerivAt (fun v : ℝ => (v ^ 2 - k) / (√k * v)) D v ∧ |D| ≤ 2 / √k) ∧
    ∀ v r₀ : ℝ, √(k : ℝ) ≤ v → √(k : ℝ) ≤ r₀ →
      |(v ^ 2 - k) / (√k * v) - (r₀ ^ 2 - k) / (√k * r₀)| ≤ 2 * |v - r₀| / √k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  refine ⟨fun v hv => ?_, fun v r₀ hv hr => ?_⟩
  · have hv0 : 0 < v := hx.trans_le hv
    refine ⟨(1 + k / v ^ 2) / √k, ?_, ?_⟩
    · refine ((((hasDerivAt_id v).pow 2).sub_const (k : ℝ)).div
        ((hasDerivAt_id v).const_mul √(k : ℝ)) (by simp [hx.ne', hv0.ne'])).congr_deriv ?_
      simp only [Pi.pow_apply, id]
      field_simp
      ring
    · have h1 : k / v ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), ← hxx]; exact pow_le_pow_left₀ hx.le hv 2
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
  · have h := gg_lip (k := k) hv hr
    simp only [gg, div_div] at h
    refine abs_le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
    rw [div_pow, mul_pow, sq_abs, hxx]; ring

/-- Proof of Theorem 6.5, extreme Rayleigh quotients: the shell-normal component of
`2u + X_k (T, Y)` is at most `2 |r(Y) - r₀| / √k` in absolute value. -/
theorem shell_normal_component_le {k : ℕ} [NeZero k] {h σ : ℝ} (hh : 0 ≤ h) (hσ : σ ≠ 0)
    (θ : Vec (k + 1)) :
    |shellNormal σ θ ⬝ᵥ ((2 : ℝ) • shellDir k h σ + act (shellX k) θ).ofLp| ≤
      2 * |rad θ - shellRadius k h| / √k := by
  rw [shellNormal_shellDir hσ]
  exact shell_normal_le.2 _ _ (rad_ge θ) (radius_gt hh).le

/-! ### Integrability of the shell integrands -/

namespace ShellSpectralStepsAux

variable {k : ℕ} [NeZero k] {h : ℝ}

omit [NeZero k] in
theorem curv_shell_cont (w h σ : ℝ) :
    Continuous fun θ : Vec (k + 1) => shellCurv w (shellCoord h σ θ) := by
  have h1 := rad_continuous (k := k)
  have h2 : Continuous (shellCoord (k := k) h σ) := by unfold shellCoord; fun_prop
  have h3 : Continuous (shellCurv w) := by
    rw [funext (shellCurv_eq w)]
    exact (continuous_const.mul (ph_contDiff.continuous.comp (by fun_prop))).div_const _
  exact h3.comp h2

omit [NeZero k] in
theorem slope_shell_cont (w h σ : ℝ) :
    Continuous fun θ : Vec (k + 1) => shellSlope w (shellCoord h σ θ) := by
  have h1 := rad_continuous (k := k)
  have h2 : Continuous (shellCoord (k := k) h σ) := by unfold shellCoord; fun_prop
  exact (continuous_iff_continuousAt.2 fun v => (shellSlope_hasDerivAt w v).continuousAt).comp h2

/-- `ψ''` is bounded, so it can be multiplied with any integrable function. -/
theorem curv_shell_int (hh : 0 ≤ h) (σ : ℝ) {F : Vec (k + 1) → ℝ}
    (hF : Integrable F (stdG (k + 1))) :
    Integrable (fun θ => shellCurv (hazard k h) (shellCoord h σ θ) * F θ) (stdG (k + 1)) := by
  have hω := (hazard_pos (k := k) hh).le
  refine hF.bdd_mul (c := hazard k h) (curv_shell_cont _ _ _).aestronglyMeasurable
    (.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (shellCurv_nonneg hω _), shellCurv_eq]
  exact (div_le_self (mul_nonneg hω (ph_nonneg _)) one_le_Zb).trans
    (mul_le_of_le_one_right hω (ph_le_one _))

omit [NeZero k] in
/-- `ψ'` is bounded, so it can be multiplied with any integrable function. -/
theorem slope_shell_int (h σ : ℝ) {F : Vec (k + 1) → ℝ} (hF : Integrable F (stdG (k + 1))) :
    Integrable (fun θ => shellSlope (hazard k h) (shellCoord h σ θ) * F θ) (stdG (k + 1)) := by
  refine hF.bdd_mul (c := 2) (slope_shell_cont _ _ _).aestronglyMeasurable
    (.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (shellSlope_nonneg _ _), shellSlope_eq]
  exact (div_le_self (ph1_nonneg _) one_le_Zb).trans (ph1_le _)

omit [NeZero k] in
theorem rad_sub_sq_int (r₀ : ℝ) :
    Integrable (fun θ : Vec (k + 1) => (rad θ - r₀) ^ 2) (stdG (k + 1)) := by
  have h1 := rad_continuous (k := k)
  have h2 : Integrable (fun θ : Vec (k + 1) => 2 * (k + q θ θ) + 2 * r₀ ^ 2) (stdG (k + 1)) :=
    (((integrable_const _).add q_int).const_mul 2).add (integrable_const _)
  refine h2.mono' (by fun_prop) (.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← rad_sq]
  nlinarith [sq_nonneg (rad θ + r₀)]

/-- The gradient of the shell potential grows at most linearly. -/
theorem pot_grad_int {a b w l r₀ σ m : ℝ} (hl : l ≠ 0) :
    Integrable (gradient (pot (k := k) a b w l r₀ σ m)) (stdG (k + 1)) := by
  have hc : ContDiff ℝ 2 (pot (k := k) a b w l r₀ σ m) := by
    exact_mod_cast contDiff_infty.1 pot_contDiff 2
  refine (((ExistenceAux.integrable_norm (d := k + 1)).const_mul (|a| + |b|)).add
    (integrable_const (|w| * (2 * (1 + |σ|) + |σ * m|)))).mono'
    (StochasticAux.continuous_gradient hc).aestronglyMeasurable (.of_forall fun θ => ?_)
  rw [gradient, LinearIsometryEquiv.norm_map]
  simp only [Pi.add_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_pot _ _ hl, D1, Real.norm_eq_abs]
  have h1 : |q θ v / rad θ| ≤ ‖v‖ :=
    abs_le_of_sq_le_sq ((proj_sq_le θ v).trans (q_le_norm v)) (norm_nonneg v)
  have h2 : |q θ v / rad θ + σ * v 0| ≤ (1 + |σ|) * ‖v‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (norm_zero_le v) (abs_nonneg σ)]
  have h3 : |q θ v| ≤ ‖θ‖ * ‖v‖ := by
    refine abs_le_of_sq_le_sq ((q_cauchy θ v).trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul (q_le_norm θ) (q_le_norm v) (q_nonneg v) (sq_nonneg _)
  have h4 : |a * θ 0 * v 0| ≤ |a| * (‖θ‖ * ‖v‖) := by
    rw [mul_assoc, abs_mul, abs_mul]
    gcongr
    exacts [norm_zero_le θ, norm_zero_le v]
  have h5 : |b * q θ v| ≤ |b| * (‖θ‖ * ‖v‖) := by rw [abs_mul]; gcongr
  have h6 : |ph1 (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0)| ≤ 2 * ((1 + |σ|) * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (ph1_nonneg _)]
    exact mul_le_mul (ph1_le _) h2 (abs_nonneg _) zero_le_two
  have h7 : |σ * m * v 0| ≤ |σ * m| * ‖v‖ := by
    rw [abs_mul]; gcongr; exact norm_zero_le v
  have h8 : |w * (ph1 (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0) - σ * m * v 0)| ≤
      |w| * (2 * ((1 + |σ|) * ‖v‖) + |σ * m| * ‖v‖) := by
    rw [abs_mul]; gcongr; exact (abs_sub _ _).trans (add_le_add h6 h7)
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h4 h5)) h8).trans_eq ?_)
  ring

end ShellSpectralStepsAux

/-- Proof of Theorem 6.5: the expectations over the shell are those of integrable functions. The
integrands are those of `A_σ`, `B_σ`, `E[ψ']`, `E[ψ'' T²]`, `E[ψ'' (r(Y) - r₀)²]`, `E[ψ' ‖Y‖² / r(Y)³]`,
`E[ψ'' ‖Y‖⁴ / (k r(Y)²)]` and of the rank-one term of `Q_⋆(u, X_k)`. -/
theorem shell_integrable {k : ℕ} [NeZero k] {h : ℝ} (hh : 0 ≤ h) (σ : ℝ) :
    Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ))
      (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => ∑ i : Fin k, hess (shellU h σ) θ i.succ i.succ)
      (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => shellSlope (hazard k h) (shellCoord h σ θ))
      (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ) * θ 0 ^ 2)
      (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ) *
      (rad θ - shellRadius k h) ^ 2) (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => shellSlope (hazard k h) (shellCoord h σ θ) *
      (q θ θ / rad θ ^ 3)) (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ) *
      (q θ θ ^ 2 / (k * rad θ ^ 2))) (stdG (k + 1)) ∧
    Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ) *
      ((rad θ ^ 2 - k) / (√k * rad θ) -
        (shellRadius k h ^ 2 - k) / (√k * shellRadius k h)) ^ 2) (stdG (k + 1)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hr (θ : Vec (k + 1)) : rad θ ≠ 0 := (rad_pos θ).ne'
  have c1 := rad_continuous (k := k)
  have c2 : Continuous fun θ : Vec (k + 1) => q θ θ := q_contDiff.continuous
  have h3 (θ : Vec (k + 1)) : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith
  refine ⟨?_, ?_, ?_, curv_shell_int hh σ ?_, curv_shell_int hh σ (rad_sub_sq_int _),
    slope_shell_int h σ ?_, curv_shell_int hh σ ?_, curv_shell_int hh σ ?_⟩
  · simpa using curv_shell_int (k := k) hh σ (integrable_const (1 : ℝ))
  · refine not_imp_comm.1 integral_undef fun h0 => (shellB_pos (k := k) hh σ).ne' ?_
    rw [shellB, h0, zero_div]
  · simpa using slope_shell_int (k := k) h σ (integrable_const (1 : ℝ))
  · simpa only [sq] using integrable_entry_mul (d := k + 1) 0 0
  · refine .of_bound (c2.div (c1.pow 3) fun θ => pow_ne_zero 3 (hr θ)).aestronglyMeasurable
      (1 / √k) (.of_forall fun θ => ?_)
    have h0 := rad_pos θ
    rw [Real.norm_of_nonneg (div_nonneg (q_nonneg θ) (by positivity)),
      div_le_div_iff₀ (by positivity) hx, one_mul]
    calc _ ≤ rad θ ^ 2 * rad θ := mul_le_mul (h3 θ) (rad_ge θ) hx.le (sq_nonneg _)
      _ = _ := by ring
  · refine (q_int.div_const (k : ℝ)).mono' ((c2.pow 2).div (continuous_const.mul (c1.pow 2))
      fun θ => mul_ne_zero hk0.ne' (pow_ne_zero 2 (hr θ))).aestronglyMeasurable
      (.of_forall fun θ => ?_)
    have h0 := rad_pos θ
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hk0]
    calc _ = q θ θ * k * q θ θ := by ring
      _ ≤ q θ θ * k * rad θ ^ 2 := mul_le_mul_of_nonneg_left (h3 θ) (mul_nonneg (q_nonneg θ) hk0.le)
      _ = _ := by ring
  · refine ((rad_sub_sq_int (k := k) (shellRadius k h)).const_mul (4 / k)).mono'
      ((((c1.pow 2).sub continuous_const).div (continuous_const.mul c1) fun θ =>
        mul_ne_zero hx.ne' (hr θ)).sub continuous_const |>.pow 2).aestronglyMeasurable
      (.of_forall fun θ => ?_)
    have := gg_lip (k := k) (rad_ge θ) (radius_gt (k := k) hh).le
    simp only [gg, div_div] at this
    rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- The gradients of `U_σ` and `V_{k,ℓ}` are integrable under the standard Gaussian law, so
`E[∇U_σ(T, Y)]` in the definition of `V_{k,ℓ}` and `E[∇V_{k,ℓ}(T, Y)] = 0` are proper
expectations. -/
theorem shell_gradient_integrable {k : ℕ} [NeZero k] {h : ℝ} (hh : 0 ≤ h) (σ : ℝ) :
    Integrable (gradient (shellU (k := k) h σ)) (stdG (k + 1)) ∧
      Integrable (gradient (shellV k h σ)) (stdG (k + 1)) := by
  rw [shellU_eq hh, shellV_eq hh]
  exact ⟨pot_grad_int (hazard_pos hh).ne', pot_grad_int (hazard_pos hh).ne'⟩

/-! ### The covariance-only direction -/

/-- Proof of Theorem 6.5: for the event `|T| ≤ 1`, `|r(Y) - r₀ + σ T| ≤ 1/(2ω)`, its probability is
comparable to `p_tail`, on it `ψ'' ≳ ω` and `‖Y‖⁴ / (k r(Y)²) ≍ 1`, and therefore
`E[ψ'' ‖Y‖⁴ / (k r(Y)²)] ≍ ω p_tail`, uniformly for `ω σ ≤ 1`. -/
theorem shell_event {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (k : ℕ) (l h : ℝ),
    RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k → ∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 →
      Comparable C ((stdG (k + 1)).real
        {θ | |θ 0| ≤ 1 ∧ |shellCoord h σ θ| ≤ 1 / (2 * hazard k h)}) (tailProb k h) ∧
      (∀ θ : Vec (k + 1), |θ 0| ≤ 1 → |shellCoord h σ θ| ≤ 1 / (2 * hazard k h) →
        hazard k h / C ≤ shellCurv (hazard k h) (shellCoord h σ θ) ∧
        Comparable C (q θ θ ^ 2 / (k * rad θ ^ 2)) 1) ∧
      Comparable C (∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
        (q θ θ ^ 2 / (k * rad θ ^ 2)) ∂stdG (k + 1)) (hazard k h * tailProb k h) := by
  obtain ⟨ε₁, K, hε₁, hK, H₁⟩ := exists_params hc
  obtain ⟨ε₂, C₂, hε₂, hC₂, H₂⟩ := shell_fourth_moment hc
  obtain ⟨ε₃, C₃, hε₃, hC₃, H₃⟩ := shell_mass hc
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have h23 : C₂ ≤ C₂ * C₃ := le_mul_of_one_le_right (by linarith) hC₃
  have h32 : C₃ ≤ C₂ * C₃ := le_mul_of_one_le_left (by linarith) hC₂
  refine ⟨min ε₁ (min ε₂ ε₃), 100 * c ^ 4 + 4 * c ^ 2 + K + C₂ * C₃,
    lt_min hε₁ (lt_min hε₂ hε₃), by linarith, fun k l h R hk hl hlk σ hσ hs => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have le (e : ℝ) (he : min ε₁ (min ε₂ ε₃) ≤ e) : l ≤ e * k :=
    hlk.trans (mul_le_mul_of_nonneg_right he hk0.le)
  obtain ⟨D, M, -⟩ := H₁ k l h R (by linarith) hl (le _ (min_le_left _ _))
  replace M := M σ hσ hs
  have hω := hazard_pos (k := k) R.h_pos.le
  have hp := R.tail_pos
  have hset : {θ : Vec (k + 1) | |θ 0| ≤ 1 ∧ |shellCoord h σ θ| ≤ 1 / (2 * hazard k h)} =
      good k (hazard k h) (shellRadius k h) σ := by
    ext θ
    have e : |arg (hazard k h) (shellRadius k h) σ θ| = hazard k h * |shellCoord h σ θ| := by
      rw [← abs_of_pos hω, ← abs_mul, abs_of_pos hω]; rfl
    rw [good, Set.mem_ofPred_eq, Set.mem_ofPred_eq, e, and_comm, ← div_div,
      le_div_iff₀ hω, mul_comm]
  refine ⟨?_, fun θ h0 h1 => ?_, ?_⟩
  · rw [hset]
    refine comp_mono (a := K) (by linarith) (by linarith) hp.le ⟨M.lower, ?_⟩
    rw [← integral_indicator_one good_measurable]
    refine le_trans (integral_mono ((integrable_const (1 : ℝ)).indicator good_measurable) M.int
      fun θ => ?_) M.upper
    by_cases hθ : θ ∈ good k (hazard k h) (shellRadius k h) σ
    · rw [Set.indicator_of_mem hθ]
      refine le_trans ?_ (ind_le_dom θ)
      rw [ind, if_pos (by linarith [(abs_le.1 hθ.1).1])]; rfl
    · rw [Set.indicator_of_notMem hθ]; exact dom_nonneg θ
  · have hθ : θ ∈ good k (hazard k h) (shellRadius k h) σ := by rw [← hset]; exact ⟨h0, h1⟩
    obtain ⟨g1, g2⟩ := D.rad_good hσ hs hθ
    have hr := rad_pos θ
    have hZ := Zb_pos
    constructor
    · rw [shellCurv_eq, show hazard k h * shellCoord h σ θ =
        arg (hazard k h) (shellRadius k h) σ θ from rfl, ph_one hθ.1, mul_one]
      exact div_le_div_of_nonneg_left hω.le hZ (Zb_le.trans (by linarith))
    · have e : q θ θ ^ 2 / (k * rad θ ^ 2) = gg k (rad θ) ^ 2 := by
        rw [← gg_rad, div_pow, div_pow, hxx, div_div]
      refine comp_mono (a := 9 + 4 * c ^ 2) (by positivity) (by nlinarith) zero_le_one ⟨?_, ?_⟩
      · have h12 : 1 / 3 ≤ gg k (rad θ) := by
          rw [gg, div_div, le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg hx.le (sub_nonneg.2 g1), sq_nonneg (rad θ - 6 / 5 * √(k : ℝ))]
        rw [e, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (gg k (rad θ)))]
      · rw [mul_one, div_le_iff₀ (by positivity)]
        have h1 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith
        have h2 : rad θ ^ 2 ≤ 4 * c ^ 2 * k := by
          have := pow_le_pow_left₀ hr.le g2 2
          rwa [mul_pow, mul_pow, hxx, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        calc _ ≤ rad θ ^ 2 * rad θ ^ 2 := by
              rw [sq]; exact mul_le_mul h1 h1 (q_nonneg θ) (sq_nonneg _)
          _ ≤ 4 * c ^ 2 * k * rad θ ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [mul_pos hk0 (pow_pos hr 2)]
  · have h1 := H₂ k l h R (by linarith) hl
      (le _ ((min_le_right _ _).trans (min_le_left _ _))) σ hσ hs
    have h2 := (H₃ k l h R (by linarith) hl
      (le _ ((min_le_right _ _).trans (min_le_right _ _))) σ hσ hs).1
    exact comp_mono (by positivity) (by linarith) (by positivity)
      (comp_trans (by linarith) h1 h2)

/-- The exact quadratic form on the covariance-only direction,
`Q_⋆(0, X_k) = 3/8 + (8 B_σ)⁻¹ E[ψ'' ‖Y‖⁴ / (k r(Y)²)] + (8 B_σ)⁻¹ E[ψ' ‖Y‖² / r(Y)³]`. -/
theorem shell_quadratic_cov {k : ℕ} [NeZero k] {h σ : ℝ} (hh : 1 ≤ h) (T : ShellTuned k h σ) :
    inner ℝ (Lstar (shellV k h σ) (Tan.mk 0 (shellX k))) (Tan.mk 0 (shellX k)) =
      3 / 8 + 1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellCurv (hazard k h)
          (shellCoord h σ θ) * (q θ θ ^ 2 / (k * rad θ ^ 2)) ∂stdG (k + 1) +
        1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellSlope (hazard k h) (shellCoord h σ θ) *
          (q θ θ / rad θ ^ 3) ∂stdG (k + 1) := by
  have hh0 : 0 ≤ h := by linarith
  obtain ⟨hU, ho⟩ := optimal hh T
  have hB := shellB_pos (k := k) hh0 σ
  have hZ := Zb_pos
  have hV := shellV_eq (k := k) hh0 σ
  have hkk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have key := quadratic_ray (k := k) (σ := σ) (r₀ := shellRadius k h)
    (m := mI k (hazard k h) (shellRadius k h) σ) (hazard_pos (k := k) hh0) (by rw [← hV]; exact hU)
    (by rw [← hV]; exact ho) 0
  rw [← hV, vecU_zero] at key
  have ea (θ : Vec (k + 1)) :
    hazard k h * shellCoord h σ θ = arg (hazard k h) (shellRadius k h) σ θ := rfl
  have e1 : ∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
      (q θ θ ^ 2 / (k * rad θ ^ 2)) ∂stdG (k + 1) = (∫ θ : Vec (k + 1), hazard k h *
      ph (arg (hazard k h) (shellRadius k h) σ θ) * (gg k (rad θ) + σ * 0) ^ 2
        ∂stdG (k + 1)) / Zb := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    have e : (gg k (rad θ) + σ * 0) ^ 2 = q θ θ ^ 2 / (k * rad θ ^ 2) := by
      rw [mul_zero, add_zero, ← gg_rad, div_pow, div_pow, hkk, div_div]
    simp only [shellCurv_eq, ea, e]
    ring
  have e2 : ∫ θ : Vec (k + 1), shellSlope (hazard k h) (shellCoord h σ θ) *
      (q θ θ / rad θ ^ 3) ∂stdG (k + 1) =
      (∫ θ : Vec (k + 1), ph1 (arg (hazard k h) (shellRadius k h) σ θ) *
        (q θ θ / rad θ ^ 3) ∂stdG (k + 1)) / Zb := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [shellSlope_eq, ea]
    ring
  rw [show shellX k = matX k from rfl, key, e1, e2, wt]
  field_simp
  ring

/-- Proof of Theorem 6.5: in the formula for `Q_⋆(0, X_k)` the rank-one term is comparable to
`A_σ / B_σ`, the other contributions are of order one, with an integrable integrand, and
`Q_⋆(0, X_k) / ‖(0, X_k)‖_⋆² ≍ A_σ / B_σ ≍ h`. -/
theorem shell_covariance_contributions {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ →
        Comparable C (1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellCurv (hazard k h)
          (shellCoord h σ θ) * (q θ θ ^ 2 / (k * rad θ ^ 2)) ∂stdG (k + 1))
          (shellA k h σ / shellB k h σ) ∧
        Integrable (fun θ : Vec (k + 1) => shellSlope (hazard k h) (shellCoord h σ θ) *
          (q θ θ / rad θ ^ 3)) (stdG (k + 1)) ∧
        0 ≤ 1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellSlope (hazard k h)
          (shellCoord h σ θ) * (q θ θ / rad θ ^ 3) ∂stdG (k + 1) ∧
        Comparable C (3 / 8 + 1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellSlope (hazard k h)
          (shellCoord h σ θ) * (q θ θ / rad θ ^ 3) ∂stdG (k + 1)) 1 ∧
        Comparable C
          (inner ℝ (Lstar (shellV k h σ) (Tan.mk 0 (shellX k))) (Tan.mk 0 (shellX k)) /
            ‖Tan.mk 0 (shellX k)‖ ^ 2) (shellA k h σ / shellB k h σ) ∧
        Comparable C (shellA k h σ / shellB k h σ) h := by
  obtain ⟨ε₁, E, hε₁, hE, H₁⟩ := exists_nums hc
  obtain ⟨ε₂, C₂, hε₂, hC₂, H₂⟩ := shell_fourth_moment hc
  obtain ⟨ε₃, C₃, hε₃, hC₃, H₃⟩ := shell_mass hc
  obtain ⟨ε₄, C₄, hε₄, hC₄, H₄⟩ := shell_moments hc
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  have p1 : 0 < C₄ * C₃ := by positivity
  have p2 : 0 < 2 * (1 + C₄ * C₃) * C₃ := by positivity
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄),
    100 * c ^ 4 + 8 * C₂ + C₃ + C₄ + (3 + C₄ * C₃) + 2 * (1 + C₄ * C₃) * C₃,
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), by linarith, fun k l h R hk hl hlk σ T => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 100 * c ^ 4 + 8 * C₂ + C₃ + C₄ + (3 + C₄ * C₃) +
    2 * (1 + C₄ * C₃) * C₃ := ⟨_, rfl⟩
  rw [← hC] at hk ⊢
  have hC0 : 0 < C := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have le (e : ℝ) (he : min (min ε₁ ε₂) (min ε₃ ε₄) ≤ e) : l ≤ e * k :=
    hlk.trans (mul_le_mul_of_nonneg_right he hk0.le)
  have N := ((H₁ k l h R (by linarith) hl
    (le _ ((min_le_left _ _).trans (min_le_left _ _)))).2 σ T).2
  have I1 := H₂ k l h R (by linarith) hl (le _ ((min_le_left _ _).trans (min_le_right _ _)))
    σ T.pos.le T.small
  obtain ⟨-, HB, HAB⟩ := H₃ k l h R (by linarith) hl
    (le _ ((min_le_right _ _).trans (min_le_left _ _))) σ T.pos.le T.small
  obtain ⟨-, -, -, -, I2⟩ := H₄ k l h R (by linarith) hl
    (le _ ((min_le_right _ _).trans (min_le_right _ _))) σ T.pos.le T.small
  have hh := R.h_pos
  have hh1 := N.h1
  have hp := R.tail_pos
  have hB := shellB_pos (k := k) hh.le σ
  have hQ := shell_quadratic_cov (k := k) hh1 T
  have hN := shellX_norm k
  have J2 : 0 ≤ ∫ θ : Vec (k + 1), shellSlope (hazard k h) (shellCoord h σ θ) *
      (q θ θ / rad θ ^ 3) ∂stdG (k + 1) := integral_nonneg fun θ =>
    mul_nonneg (shellSlope_nonneg _ _) (div_nonneg (q_nonneg _) (pow_nonneg (rad_pos θ).le 3))
  generalize ∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
    (q θ θ ^ 2 / (k * rad θ ^ 2)) ∂stdG (k + 1) = x at *
  generalize ∫ θ : Vec (k + 1), shellSlope (hazard k h) (shellCoord h σ θ) *
    (q θ θ / rad θ ^ 3) ∂stdG (k + 1) = y at *
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = shellA k h σ / shellB k h σ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / (8 * shellB k h σ) * x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 / (8 * shellB k h σ) * y := ⟨_, rfl⟩
  rw [← hρ] at HAB
  have hρ0 : h / C₃ ≤ ρ := HAB.1
  have hρ1 : 1 ≤ C₃ * ρ := by
    rw [div_le_iff₀ (by linarith)] at hρ0; linarith
  have hρp : 0 < ρ := lt_of_lt_of_le (by positivity) hρ0
  have x1 : ρ / (8 * C₂) ≤ X := by
    have := div_le_div_of_nonneg_right I1.1 (by positivity : 0 ≤ 8 * shellB k h σ)
    calc _ = shellA k h σ / C₂ / (8 * shellB k h σ) := by rw [hρ]; field_simp
      _ ≤ _ := this
      _ = _ := by rw [hX]; ring
  have x2 : X ≤ C₂ / 8 * ρ := by
    have := div_le_div_of_nonneg_right I1.2 (by positivity : 0 ≤ 8 * shellB k h σ)
    calc _ = x / (8 * shellB k h σ) := by rw [hX]; ring
      _ ≤ _ := this
      _ = _ := by rw [hρ]; field_simp
  have y0 : 0 ≤ Y := by rw [hY]; positivity
  have y1 : Y ≤ C₄ * C₃ := by
    have h1 : tailProb k h / √k ≤ C₃ * shellB k h σ := by
      have := HB.1
      rwa [div_le_iff₀ (by linarith), mul_comm] at this
    calc Y = y / (8 * shellB k h σ) := by rw [hY]; ring
      _ ≤ C₄ * (C₃ * shellB k h σ) / (8 * shellB k h σ) := by
        gcongr; exact I2.trans (by gcongr)
      _ = C₄ * C₃ / 8 := by field_simp
      _ ≤ _ := by linarith
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) x1
  rw [hQ, hN, ← hX, ← hY, ← hρ]
  refine ⟨comp_mono (a := 8 * C₂) (by positivity) (by linarith) hρp.le ⟨x1, x2.trans ?_⟩,
    (shell_integrable hh.le σ).2.2.2.2.2.1, y0,
    comp_mono (a := 3 + C₄ * C₃) (by positivity) (by linarith) zero_le_one ⟨?_, by linarith⟩,
    comp_mono (a := 8 * C₂ + 2 * (1 + C₄ * C₃) * C₃) (by positivity) (by linarith) hρp.le
      ⟨?_, ?_⟩,
    comp_mono (a := C₃) (by linarith) (by linarith) hh.le HAB⟩
  · gcongr; linarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · have h1 : ρ / (8 * C₂ + 2 * (1 + C₄ * C₃) * C₃) ≤ ρ / (8 * C₂) :=
      div_le_div_of_nonneg_left hρp.le (by positivity) (by linarith)
    linarith
  · have h1 : 2 * (1 + C₄ * C₃) ≤ 2 * (1 + C₄ * C₃) * C₃ * ρ := by
      rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hρ1
    have h2 : (C₂ / 4) * ρ ≤ 8 * C₂ * ρ := by gcongr; linarith
    linarith

/-! ### The one-dimensional bump -/

/-- Proof of Theorem 6.5 (i): for the bump with `b = √(log K)`,
`κ_⋆ ≍ b³ e^{b²/2} = (log K)^{3/2} √K ≤ K` for sufficiently large `K`. -/
theorem bump_condition_chain : ∃ c K₀ : ℝ, 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    Comparable c (kappaRel (bumpV √(Real.log K)) 1)
      (√(Real.log K) ^ 3 * Real.exp (√(Real.log K) ^ 2 / 2)) ∧
    √(Real.log K) ^ 3 * Real.exp (√(Real.log K) ^ 2 / 2) = Real.log K ^ (3 / 2 : ℝ) * √K ∧
    Real.log K ^ (3 / 2 : ℝ) * √K ≤ K := by
  obtain ⟨c, hc, hB⟩ := bump_estimates
  refine ⟨c, Real.exp 16, hc, Real.one_le_exp (by norm_num), fun K hK => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  have hl : 16 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  have hl0 : 0 ≤ Real.log K := by linarith
  have hb : 4 ≤ √(Real.log K) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : √(Real.log K) ^ 2 = Real.log K := Real.sq_sqrt hl0
  have hsK : √K = Real.exp (√(Real.log K) ^ 2 / 2) := by rw [Real.exp_half, hsq, Real.exp_log hK0]
  have hpow : Real.log K ^ (3 / 2 : ℝ) = √(Real.log K) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl0]; norm_num
  have hKK : √K * √K = K := Real.mul_self_sqrt hK0.le
  rw [hpow, hsK]
  rw [hsK] at hKK
  generalize √(Real.log K) = b at *
  refine ⟨(hB b (by linarith)).2.1, rfl, le_of_le_of_eq ?_ hKK⟩
  gcongr
  have h7 : (b ^ 2 / 2) ^ 3 / 6 ≤ Real.exp (b ^ 2 / 2) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (x := b ^ 2 / 2) (by positivity) 3
  refine le_trans ?_ h7
  have h9 : (48 : ℝ) ≤ b ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hb 3
    linarith
  have h10 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ b ^ 3)
  linarith [(by ring : (b ^ 2 / 2) ^ 3 / 6 = b ^ 3 * b ^ 3 / 48)]

/-- Proof of Theorem 6.5 (i), the end of the bump case: for `b = √(log K)`, `d - 1` added standard
Gaussian coordinates and `d ≤ C L_K`, one has `γ_⋆⁻¹ ≍ Λ_⋆ ≍ L_K ≍ L_K + √(d L_K)`, with constants
that depend only on `C`. -/
theorem bump_scale (C : ℝ) : ∃ c K₀ : ℝ, 1 ≤ c ∧ 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ m : ℕ,
    ((1 + m : ℕ) : ℝ) ≤ C * Real.log (Real.exp 1 * K) →
      Comparable c (gammaStar (extendV m (bumpV √(Real.log K))))⁻¹
        (lambdaStar (extendV m (bumpV √(Real.log K)))) ∧
      Comparable c (lambdaStar (extendV m (bumpV √(Real.log K)))) (Real.log (Real.exp 1 * K)) ∧
      Comparable c (Real.log (Real.exp 1 * K)) (dimScale K (1 + m)) := by
  obtain ⟨c₂, hc₂, hB⟩ := bump_estimates
  obtain ⟨B, hB1, hCB⟩ : ∃ B : ℝ, 1 ≤ B ∧ C ≤ B := ⟨max 1 C, le_max_left _ _, le_max_right _ _⟩
  refine ⟨2 * c₂ ^ 2 + B, Real.exp 4, by nlinarith, Real.one_le_exp (by norm_num),
    fun K hK m hm => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  have hl : 4 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  have hb : 2 ≤ √(Real.log K) := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨-, -, hγ, hΛ⟩ := hB _ hb
  obtain ⟨hs, hV, ho, -, -⟩ := bump_potential hb
  obtain ⟨-, -, -, e1, e2, -⟩ := extend_invariants m hs hV ho
  have hc0 : 0 < c₂ := by linarith
  have hc12 : c₂ ≤ c₂ ^ 2 := le_self_pow₀ hc₂ two_ne_zero
  rw [Real.sq_sqrt (by linarith)] at hγ hΛ
  rw [e1, e2, dimScale]
  have hL : Real.log (Real.exp 1 * K) = 1 + Real.log K := LocalSharpAux.log_exp_mul hK0
  have hlb := SharpRatesAux.comp_low hΛ hc0
  have hgb := SharpRatesAux.comp_low hγ hc0
  have hΛ0 : 0 < lambdaStar (bumpV √(Real.log K)) := comp_pos hc0 (by linarith) hΛ
  have hγ0 : 0 < (gammaStar (bumpV √(Real.log K)))⁻¹ := comp_pos hc0 (by linarith) hγ
  have hsq : √(((1 + m : ℕ) : ℝ) * Real.log (Real.exp 1 * K)) ≤
      B * Real.log (Real.exp 1 * K) := by
    rw [hL] at hm ⊢
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ C * (1 + Real.log K) * (1 + Real.log K) := by gcongr
      _ ≤ B * (1 + Real.log K) * (1 + Real.log K) := by gcongr
      _ ≤ B * (B * (1 + Real.log K) * (1 + Real.log K)) :=
        le_mul_of_one_le_left (by positivity) hB1
      _ = _ := by ring
  have hs0 := Real.sqrt_nonneg (((1 + m : ℕ) : ℝ) * Real.log (Real.exp 1 * K))
  rw [hL] at hsq hs0 ⊢
  generalize lambdaStar (bumpV √(Real.log K)) = Λ at *
  generalize (gammaStar (bumpV √(Real.log K)))⁻¹ = g at *
  generalize √(((1 + m : ℕ) : ℝ) * (1 + Real.log K)) = s at *
  generalize Real.log K = t at *
  have hc' : 0 < 2 * c₂ ^ 2 + B := by positivity
  refine ⟨SharpRatesAux.comp_of hc' ?_ ?_, SharpRatesAux.comp_of hc' ?_ ?_,
    SharpRatesAux.comp_of hc' ?_ ?_⟩
  · calc Λ ≤ c₂ * (c₂ * g) := hΛ.2.trans (by gcongr)
      _ = c₂ ^ 2 * g := by ring
      _ ≤ _ := by gcongr; nlinarith
  · calc g ≤ c₂ * (c₂ * Λ) := hγ.2.trans (by gcongr)
      _ = c₂ ^ 2 * Λ := by ring
      _ ≤ _ := by gcongr; nlinarith
  · calc 1 + t ≤ 2 * (c₂ * Λ) := by linarith
      _ = 2 * c₂ * Λ := by ring
      _ ≤ _ := by gcongr; linarith
  · calc Λ ≤ c₂ * t := hΛ.2
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) hc'.le
  · calc 1 + t + s ≤ (1 + B) * (1 + t) := by linarith
      _ ≤ _ := by gcongr; nlinarith
  · calc 1 + t ≤ 1 * (1 + t + s) := by linarith
      _ ≤ _ := by gcongr; nlinarith

/-! ### The Bregman deficit at the sharp scale -/

/-- Proof of Corollary 6.6 for the Bregman update at scale `τ`: if `γ_⋆⁻¹ ≍ Λ_⋆ ≍ τ`, then every
stable step satisfies `Δt ≲ τ⁻¹` and `1 - spr(J_{KL,Δt}) ≤ Δt γ_{KL,Δt} ≲ τ⁻²`, and
`Δt = Λ_⋆⁻¹` gives `1 - spr(J_{KL,Δt}) ≥ γ_⋆ / (Λ_⋆ + 1) ≍ τ⁻²`. -/
theorem bregman_deficit_scale {c : ℝ} (hc : 1 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (d : ℕ) [NeZero d]
    (V : Vec d → ℝ), UniformCurvature V → IsOptimal V (0, 1) → ∀ τ : ℝ, 0 < τ →
      Comparable c (gammaStar V)⁻¹ τ → Comparable c (lambdaStar V) τ →
        (∀ s : ℝ, 0 < s → specRad (linUpdate .bregman V s) < 1 →
          s ≤ c' * τ⁻¹ ∧ 1 - specRad (linUpdate .bregman V s) ≤ s * gammaKL V s ∧
            s * gammaKL V s ≤ c' * (τ ^ 2)⁻¹) ∧
        gammaStar V / (lambdaStar V + 1) ≤
          1 - specRad (linUpdate .bregman V (lambdaStar V)⁻¹) ∧
        Comparable c' (gammaStar V / (lambdaStar V + 1)) (τ ^ 2)⁻¹ := by
  obtain ⟨c₂, hc₂, hst⟩ := stable_step_le
  have hc1 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hc12 : c ≤ c ^ 2 := le_self_pow₀ hc two_ne_zero
  refine ⟨2 * c₂ * c ^ 2, by nlinarith, fun d _ V hV ho T hT hg hl => ?_⟩
  obtain ⟨g0, -, g1⟩ := gammaStar_le_one hV ho
  obtain ⟨B1, B2⟩ := bregman_deficit hV ho
  have hc0 : 0 < c := by linarith
  have hc20 : 0 < c₂ := by linarith
  have a1 : gammaStar V * T ≤ c := by
    have := hg.1
    rw [div_le_iff₀ hc0, inv_mul_eq_div, le_div_iff₀ g0] at this; linarith
  have a2 : 1 ≤ c * T * gammaStar V := by
    have := hg.2
    rwa [inv_le_iff_one_le_mul₀ g0] at this
  have b1 : T ≤ lambdaStar V * c := by rw [← div_le_iff₀ hc0]; exact hl.1
  have b2 := hl.2
  have hT2 : 0 < T ^ 2 := by positivity
  refine ⟨fun s hs hs1 => ?_, B2, ?_, ?_⟩
  · have h1 := hst d V hV ho .bregman s hs hs1
    rw [le_div_iff₀ (by linarith)] at h1
    obtain ⟨-, h0, h2⟩ := B1 s hs
    have h3 : s * T ≤ c₂ * c := by
      calc _ ≤ s * (lambdaStar V * c) := by gcongr
        _ = s * lambdaStar V * c := by ring
        _ ≤ _ := by gcongr
    refine ⟨?_, h0, ?_⟩
    · rw [← div_eq_mul_inv, le_div_iff₀ hT]
      nlinarith [mul_pos hc20 hc0, mul_le_mul_of_nonneg_left hc12 hc20.le]
    · rw [← div_eq_mul_inv, le_div_iff₀ hT2]
      calc _ ≤ s * gammaStar V * T ^ 2 := by gcongr
        _ = (s * T) * (gammaStar V * T) := by ring
        _ ≤ (c₂ * c) * c := by gcongr
        _ ≤ _ := by nlinarith [mul_pos hc20 (pow_pos hc0 2)]
  · rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ hT2]
    have h5 : lambdaStar V + 1 ≤ 2 * (c * T) := by linarith
    calc _ ≤ 2 * (c * T) * 1 := by linarith
      _ ≤ 2 * (c * T) * (c * T * gammaStar V) := by gcongr
      _ = 2 * c ^ 2 * gammaStar V * T ^ 2 := by ring
      _ ≤ c₂ * (2 * c ^ 2 * gammaStar V * T ^ 2) := le_mul_of_one_le_left (by positivity) hc₂
      _ = _ := by ring
  · rw [div_le_iff₀ (by linarith), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hT2]
    calc _ = (gammaStar V * T) * T := by ring
      _ ≤ c * (lambdaStar V * c) := by gcongr
      _ = c ^ 2 * lambdaStar V := by ring
      _ ≤ c₂ * (c ^ 2 * lambdaStar V) := le_mul_of_one_le_left (by positivity) hc₂
      _ ≤ _ := by nlinarith [mul_pos hc20 (pow_pos hc0 2)]

end FisherRaoGVI
