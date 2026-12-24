module

public import FisherRaoGVI.Retraction
public import FisherRaoGVI.KL
public import FisherRaoGVI.LogDet
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-! # Existence, uniqueness and stationarity of `a⋆`, and Lemma 3.3 (gradient domination) -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

namespace OptimumAux

open MeasureTheory Filter
open scoped Topology

theorem exists_bound {M : Mat d} (h : M.IsSymm) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, s₀ ≤ s → M ≤ s • (1 : Mat d) := by
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag h
  refine ⟨∑ i, |w i| + 1, by positivity, fun s hs => ?_⟩
  rw [h3, diag_le_smul_one_iff h1 h2]
  intro i
  have := Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have := le_abs_self (w i)
  linarith

theorem sqrt_le {C : Mat d} (h : C.PosDef) {Λ : ℝ} (hC : C ≤ Λ • (1 : Mat d)) :
    CFC.sqrt C ≤ √Λ • (1 : Mat d) := by
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag (posDef_isSymm h)
  have h0 : (0 : ℝ) • (1 : Mat d) ≤ C := by rw [zero_smul]; exact h.posSemidef.nonneg
  rw [h3] at h0 hC ⊢
  rw [smul_one_le_diag_iff h1 h2] at h0
  rw [diag_le_smul_one_iff h1 h2] at hC
  rw [sqrt_diag h2 h0, diag_le_smul_one_iff h1 h2]
  exact fun i => Real.sqrt_le_sqrt (hC i)

theorem sqrt_transpose {C : Mat d} (h : C.PosDef) : (CFC.sqrt C)ᵀ = CFC.sqrt C :=
  posDef_isSymm (sqrt_posDef h)

theorem sqrt_mul_transpose {C : Mat d} (h : C.PosDef) : CFC.sqrt C * (CFC.sqrt C)ᵀ = C := by
  rw [sqrt_transpose h, sqrt_mul_sqrt h]

theorem log_det_sqrt {C : Mat d} (h : C.PosDef) :
    Real.log C.det = 2 * Real.log (CFC.sqrt C).det := by
  conv_lhs => rw [← sqrt_mul_sqrt h]
  rw [Matrix.det_mul, Real.log_mul (sqrt_posDef h).det_pos.ne' (sqrt_posDef h).det_pos.ne']
  ring

theorem act_zero_right (M : Mat d) : act M 0 = 0 := by simp [act]

theorem act_one (v : Vec d) : act (1 : Mat d) v = v := by simp [act]

theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by simp [act]

theorem act_smul (A : Mat d) (c : ℝ) (v : Vec d) : act A (c • v) = c • act A v := by simp [act]

theorem frobSq_smul (c : ℝ) (M : Mat d) : frobSq (c • M) = c ^ 2 * frobSq M := by
  simp [frobSq, mul_pow, Finset.mul_sum]

theorem frobSq_zero : frobSq (0 : Mat d) = 0 := by simp [frobSq]

theorem eq_zero_of_frobSq {M : Mat d} (h : frobSq M = 0) : M = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j))).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M i j))).1 h1 j
    (Finset.mem_univ j)
  simpa using h2

theorem trace_transpose_mul (A B : Mat d) : (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

/-- Completed square for the Frobenius pairing. -/
theorem young (A B : Mat d) {k : ℝ} (hk : 0 < k) :
    (Aᵀ * B).trace ≤ frobSq A / (2 * k) + k / 2 * frobSq B := by
  rw [trace_transpose_mul, frobSq, frobSq, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : A i j ^ 2 / (2 * k) + k / 2 * B i j ^ 2 - A i j * B i j =
      (A i j - k * B i j) ^ 2 / (2 * k) := by field_simp; ring
  have : 0 ≤ (A i j - k * B i j) ^ 2 / (2 * k) := by positivity
  linarith

theorem young_vec (g u : Vec d) {k : ℝ} (hk : 0 < k) :
    inner ℝ g u ≤ ‖g‖ ^ 2 / (2 * k) + k / 2 * ‖u‖ ^ 2 := by
  have h1 := real_inner_le_norm g u
  have h2 : ‖g‖ ^ 2 / (2 * k) + k / 2 * ‖u‖ ^ 2 - ‖g‖ * ‖u‖ = (‖g‖ - k * ‖u‖) ^ 2 / (2 * k) := by
    field_simp; ring
  have : 0 ≤ (‖g‖ - k * ‖u‖) ^ 2 / (2 * k) := by positivity
  linarith

theorem le_frobSq_sqrt_mul {C : Mat d} (hC : C.PosDef) {l : ℝ} (h : l • (1 : Mat d) ≤ C)
    (X : Mat d) : l * frobSq X ≤ frobSq (CFC.sqrt C * X) := by
  have hX : 0 ≤ X * Xᵀ := by
    have := Matrix.posSemidef_self_mul_conjTranspose X
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this.nonneg
  have := trace_mul_mono h hX
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm X] at this
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul, sqrt_transpose hC]
  refine this.trans (le_of_eq ?_)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  congr 1
  conv_lhs => rw [← sqrt_mul_sqrt hC]
  simp only [Matrix.mul_assoc]

/-- The lower expansion of the energy between two nondegenerate parameters. -/
theorem energy_lower (h : Normalized V α β) {a b : Param d} (ha : a.2.PosDef) (hb : b.2.PosDef)
    {s : ℝ} (hs : 0 < s) (has : CFC.sqrt a.2 ≤ s • (1 : Mat d))
    (hbs : CFC.sqrt b.2 ≤ s • (1 : Mat d)) :
    energy V a - inner ℝ (score V a) (b.1 - a.1)
      - (((CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2)ᵀ * (CFC.sqrt b.2 - CFC.sqrt a.2)).trace
      + α / 2 * ‖b.1 - a.1‖ ^ 2
      + (α + (s ^ 2)⁻¹) / 2 * frobSq (CFC.sqrt b.2 - CFC.sqrt a.2) ≤ energy V b := by
  obtain ⟨m, C⟩ := a
  obtain ⟨n, T⟩ := b
  simp only at *
  have h1 := expected_lower h m (n - m) (CFC.sqrt C) (CFC.sqrt T - CFC.sqrt C)
  have h2 := logDet_strong_convex (sqrt_posDef ha) (sqrt_posDef hb) hs has hbs
  rw [add_sub_cancel, add_sub_cancel, sqrt_mul_transpose ha, sqrt_mul_transpose hb] at h1
  have h3 : (((CFC.sqrt C)⁻¹ - meanHess V (m, C) * CFC.sqrt C)ᵀ *
      (CFC.sqrt T - CFC.sqrt C)).trace = ((CFC.sqrt C)⁻¹ * (CFC.sqrt T - CFC.sqrt C)).trace -
      ((CFC.sqrt T - CFC.sqrt C)ᵀ * meanHess V (m, C) * CFC.sqrt C).trace := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub,
      posDef_isSymm (sqrt_posDef ha).inv, Matrix.mul_assoc (CFC.sqrt T - CFC.sqrt C)ᵀ,
      ← Matrix.trace_transpose ((CFC.sqrt T - CFC.sqrt C)ᵀ * _),
      Matrix.transpose_mul (CFC.sqrt T - CFC.sqrt C)ᵀ, Matrix.transpose_transpose]
  rw [h3]
  simp only [energy, log_det_sqrt ha, log_det_sqrt hb]
  have h4 : (α + (s ^ 2)⁻¹) / 2 * frobSq (CFC.sqrt T - CFC.sqrt C) =
      α / 2 * frobSq (CFC.sqrt T - CFC.sqrt C) + frobSq (CFC.sqrt T - CFC.sqrt C) / (2 * s ^ 2) := by
    field_simp
  rw [h4]
  linarith

theorem energy_le (h : Normalized V α β) {a b : Param d} (ha : IsOptimal V a) (hb : b.2.PosDef) :
    energy V a ≤ energy V b := by
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have := ha.le b hb
  rw [hc a ha.posDef, hc b hb] at this
  linarith

theorem stationary (h : Normalized V α β) {a : Param d} (ha : IsOptimal V a) :
    score V a = 0 ∧ a.2⁻¹ = meanHess V a := by
  have hC := ha.posDef
  have hβ : 0 < β := h.pos.trans_le h.le
  obtain ⟨s₀, hs₀, hs⟩ := exists_bound (posDef_isSymm hC)
  obtain ⟨Λ, hΛ, hL⟩ : ∃ Λ : ℝ, a.2 ≤ Λ • (1 : Mat d) ∧ 1 ≤ β * Λ := by
    refine ⟨max s₀ β⁻¹, hs _ (le_max_left _ _), ?_⟩
    calc (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
      _ ≤ _ := by gcongr; exact le_max_right _ _
  set L := β * Λ with hLdef
  have hL0 : 0 < L := by linarith
  have ht : 0 < (2 * L)⁻¹ := by positivity
  have hHs := meanHess_isSymm h a
  have hH0 : 0 ≤ meanHess V a := by
    refine le_trans ?_ (meanHess_bounds h a).1
    exact (Matrix.PosSemidef.one.smul h.pos.le).nonneg
  have hM := conj_sqrt_bounds hC hΛ hH0 (meanHess_bounds h a).2 hβ.le
  set M := CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 with hMdef
  have hMs : M.IsSymm := by
    rw [Matrix.IsSymm, hMdef, Matrix.transpose_mul, Matrix.transpose_mul, sqrt_transpose hC, hHs,
      Matrix.mul_assoc]
  have key (u : Vec d) {W : Mat d} (hW : W.IsSymm) (h1 : (-1 : ℝ) • (1 : Mat d) ≤ W)
      (h2 : W ≤ (1 : ℝ) • (1 : Mat d)) :
      0 ≤ slope V a u W + L * (inner ℝ u (act a.2⁻¹ u) + frobSq W / 2) := by
    have := retraction_upper h hC hΛ hL u hW h1 h2
    have := energy_le h ha (retr_posDef hC u hW)
    linarith
  constructor
  · have h1 : (-1 : ℝ) • (1 : Mat d) ≤ 0 := by
      rw [Matrix.le_iff]; simpa using Matrix.PosSemidef.one
    have h2 : (0 : Mat d) ≤ (1 : ℝ) • (1 : Mat d) := by
      rw [Matrix.le_iff]; simpa using Matrix.PosSemidef.one
    obtain ⟨Q, hQ, hQ'⟩ := exists_bound (posDef_isSymm hC.inv)
    have hq := (le_smul_one_iff (posDef_isSymm hC.inv)).1 (hQ' Q le_rfl) (score V a)
    have ht : 0 < (2 * L * Q)⁻¹ := by positivity
    have := key ((2 * L * Q)⁻¹ • score V a) Matrix.isSymm_zero h1 h2
    rw [slope, Matrix.mul_zero, Matrix.trace_zero, frobSq_zero, act_smul, inner_smul_left,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    simp only [conj_trivial, zero_div, add_zero] at this
    have h3 : L * ((2 * L * Q)⁻¹ * ((2 * L * Q)⁻¹ * (Q * ‖score V a‖ ^ 2))) =
        (2 * L * Q)⁻¹ * ‖score V a‖ ^ 2 / 2 := by field_simp
    have h4 : L * ((2 * L * Q)⁻¹ * ((2 * L * Q)⁻¹ * inner ℝ (score V a) (act a.2⁻¹ (score V a)))) ≤
        L * ((2 * L * Q)⁻¹ * ((2 * L * Q)⁻¹ * (Q * ‖score V a‖ ^ 2))) := by gcongr
    have h5 : (2 * L * Q)⁻¹ * ‖score V a‖ ^ 2 ≤ 0 := by linarith
    have h6 : ‖score V a‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h5 ht
    simpa using le_antisymm h6 (sq_nonneg _)
  · obtain ⟨U, w, e1, e2, e3⟩ := exists_diag hMs
    have hw0 : ∀ i, 0 ≤ w i := by
      rw [← smul_one_le_diag_iff e1 e2, ← e3, zero_smul]; exact hM.1
    have hw1 : ∀ i, w i ≤ L := by
      rw [← diag_le_smul_one_iff e1 e2, ← e3]; exact hM.2
    have eW : (2 * L)⁻¹ • (1 - M) =
        U * Matrix.diagonal (fun i => (2 * L)⁻¹ * (1 - w i)) * Uᵀ := by
      have : Matrix.diagonal (fun i => (2 * L)⁻¹ * (1 - w i)) =
          (2 * L)⁻¹ • (1 - Matrix.diagonal w) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        e1, ← e3]
    have ht1 : (2 * L)⁻¹ * L = 1 / 2 := by field_simp
    have ht2 : (2 * L)⁻¹ ≤ 1 / 2 := by
      rw [← ht1]; exact le_mul_of_one_le_right ht.le hL
    have := key 0 (W := (2 * L)⁻¹ • (1 - M)) ((Matrix.isSymm_one.sub hMs).smul _)
      (by
        rw [eW, smul_one_le_diag_iff e1 e2]; intro i
        have := mul_le_mul_of_nonneg_left (hw1 i) ht.le
        linarith)
      (by
        rw [eW, diag_le_smul_one_iff e1 e2]; intro i
        have := mul_nonneg ht.le (hw0 i)
        linarith)
    have e4 : ((M - 1) * ((2 * L)⁻¹ • (1 - M))).trace = -((2 * L)⁻¹ * frobSq (1 - M)) := by
      rw [frobSq_eq_trace, Matrix.isSymm_one.sub hMs, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, ← neg_sub 1 M, Matrix.neg_mul, Matrix.trace_neg, mul_neg]
    rw [slope, ← hMdef, e4, frobSq_smul, inner_zero_right, inner_zero_left] at this
    have e5 : L * (0 + (2 * L)⁻¹ ^ 2 * frobSq (1 - M) / 2) = (2 * L)⁻¹ * frobSq (1 - M) / 4 := by
      field_simp; ring
    have e6 : (2 * L)⁻¹ * frobSq (1 - M) ≤ 0 := by linarith
    have e7 := eq_zero_of_frobSq
      (le_antisymm (nonpos_of_mul_nonpos_right e6 ht) (frobSq_nonneg (1 - M)))
    have e8 : CFC.sqrt a.2 * (meanHess V a * CFC.sqrt a.2) = 1 := by
      rw [← Matrix.mul_assoc]; exact (sub_eq_zero.1 e7).symm
    apply Matrix.inv_eq_left_inv
    rw [← sqrt_mul_sqrt hC, ← Matrix.mul_assoc]
    exact mul_eq_one_comm.1 e8

theorem factor_posDef {S : Mat d} (h : S.det ≠ 0) : (S * Sᵀ).PosDef := by
  have := Matrix.PosDef.mul_conjTranspose_self S
    (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det S).2 h.isUnit))
  simpa using this

/-- The expected potential in factor coordinates. -/
noncomputable def pot (V : Vec d → ℝ) (p : Vec d × Mat d) : ℝ := ∫ θ, V θ ∂law (p.1, p.2 * p.2ᵀ)

theorem continuous_frobSq : Continuous (frobSq : Mat d → ℝ) := by
  unfold frobSq; fun_prop

theorem continuous_pot (h : Normalized V α β) : Continuous (pot V) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨m, S⟩
  have key (k : ℝ) : Tendsto (fun p : Vec d × Mat d => pot V (m, S)
      - inner ℝ (score V (m, S * Sᵀ)) (p.1 - m)
      + ((p.2 - S)ᵀ * meanHess V (m, S * Sᵀ) * S).trace
      + k / 2 * (‖p.1 - m‖ ^ 2 + frobSq (p.2 - S))) (𝓝 (m, S)) (𝓝 (pot V (m, S))) := by
    have : Continuous (fun p : Vec d × Mat d => pot V (m, S)
      - inner ℝ (score V (m, S * Sᵀ)) (p.1 - m)
      + ((p.2 - S)ᵀ * meanHess V (m, S * Sᵀ) * S).trace
      + k / 2 * (‖p.1 - m‖ ^ 2 + frobSq (p.2 - S))) := by
      have := continuous_frobSq (d := d)
      fun_prop
    convert this.tendsto (m, S) using 2
    simp [frobSq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (key α) (key β) (fun p => ?_) (fun p => ?_)
  · have := expected_lower h m (p.1 - m) S (p.2 - S)
    simpa [pot] using this
  · have := expected_upper h m (p.1 - m) S (p.2 - S)
    simpa [pot] using this

theorem pot_lower (h : Normalized V α β) :
    ∃ c : ℝ, ∀ p : Vec d × Mat d, c + α / 4 * ‖p.1‖ ^ 2 + α / 2 * frobSq p.2 ≤ pot V p := by
  refine ⟨∫ θ, V θ ∂law ((0 : Vec d), (0 : Mat d) * 0ᵀ) -
    ‖score V ((0 : Vec d), (0 : Mat d) * 0ᵀ)‖ ^ 2 / (2 * (α / 2)), fun p => ?_⟩
  have h1 := expected_lower h 0 p.1 0 p.2
  have h2 := young_vec (score V ((0 : Vec d), (0 : Mat d) * 0ᵀ)) p.1 (half_pos h.pos)
  rw [Matrix.mul_zero _ , Matrix.trace_zero, zero_add, zero_add] at h1
  rw [pot]
  linarith

theorem logdet_upper {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ S : Mat d, S.det ≠ 0 → Real.log (S * Sᵀ).det ≤ K + c * frobSq S := by
  have hR : (c⁻¹ • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul (inv_pos.2 hc)
  refine ⟨Real.log (c⁻¹ • (1 : Mat d)).det, fun S hS => ?_⟩
  have hT := factor_posDef hS
  obtain ⟨s, hs, hs'⟩ := exists_bound (posDef_isSymm hT)
  have h1 := logDet_strong_convex hR hT (lt_max_of_lt_left hs : 0 < max s c⁻¹) (by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.2 (le_max_right _ _)))
    (hs' _ (le_max_left _ _))
  have h2 : (c⁻¹ • (1 : Mat d))⁻¹ = c • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h3 : ((c⁻¹ • (1 : Mat d))⁻¹ * (S * Sᵀ - c⁻¹ • (1 : Mat d))).trace = c * frobSq S - d := by
    rw [h2, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm, ← frobSq_eq_trace, Matrix.trace_smul, Matrix.trace_one]
    simp [mul_sub, hc.ne']
  have h4 : 0 ≤ frobSq (S * Sᵀ - c⁻¹ • (1 : Mat d)) / (2 * (max s c⁻¹) ^ 2) :=
    div_nonneg (frobSq_nonneg _) (by positivity)
  have h5 : (0 : ℝ) ≤ d := by positivity
  linarith

theorem isCompact_box (B ε : ℝ) :
    IsCompact {p : Vec d × Mat d | ‖p.1‖ ^ 2 + frobSq p.2 ≤ B ∧ ε ≤ (p.2 * p.2ᵀ).det} := by
  have hbox : IsCompact (Metric.closedBall (0 : Vec d) (B + 1) ×ˢ
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-(B + 1)) (B + 1) : Set (Mat d))) :=
    (isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · have := continuous_frobSq (d := d)
    have h1 : Continuous fun p : Vec d × Mat d => ‖p.1‖ ^ 2 + frobSq p.2 := by fun_prop
    have h2 : Continuous fun p : Vec d × Mat d => (p.2 * p.2ᵀ).det := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2)
  · rintro ⟨m, S⟩ ⟨h1, -⟩
    simp only at h1
    have hS := frobSq_nonneg S
    have hm : 0 ≤ ‖m‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [sq_nonneg (‖m‖ - 1)]
    · intro i _ j _
      have h2 : S i j ^ 2 ≤ frobSq S :=
        (Finset.single_le_sum (f := fun j => S i j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, S i j ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
      constructor <;> nlinarith [sq_nonneg (S i j - 1), sq_nonneg (S i j + 1)]

end OptimumAux

open OptimumAux

theorem exists_optimal (h : Normalized V α β) : ∃ a : Param d, IsOptimal V a := by
  have hα := h.pos
  obtain ⟨c, hc⟩ := pot_lower h
  obtain ⟨K, hK⟩ := logdet_upper (d := d) (c := α / 2) (by positivity)
  let G : Vec d × Mat d → ℝ := fun p => pot V p - Real.log (p.2 * p.2ᵀ).det / 2
  have hG (p : Vec d × Mat d) : G p = energy V (p.1, p.2 * p.2ᵀ) := rfl
  let G₀ := G (0, 1)
  let 𝒦 := {p : Vec d × Mat d | ‖p.1‖ ^ 2 + frobSq p.2 ≤ 4 / α * (G₀ - c + K / 2) ∧
    Real.exp (2 * (c - G₀)) ≤ (p.2 * p.2ᵀ).det}
  have hsub : ∀ p : Vec d × Mat d, p.2.det ≠ 0 → G p ≤ G₀ → p ∈ 𝒦 := by
    intro p hp hle
    have h1 := hc p
    have h2 := hK p.2 hp
    have h3 : 0 ≤ α / 4 * ‖p.1‖ ^ 2 := by positivity
    have h4 : 0 ≤ α / 2 * frobSq p.2 := mul_nonneg (by positivity) (frobSq_nonneg _)
    have h5 : pot V p - Real.log (p.2 * p.2ᵀ).det / 2 ≤ G₀ := hle
    constructor
    · have h6 : α / 4 * (‖p.1‖ ^ 2 + frobSq p.2) ≤ G₀ - c + K / 2 := by linarith
      calc ‖p.1‖ ^ 2 + frobSq p.2 = 4 / α * (α / 4 * (‖p.1‖ ^ 2 + frobSq p.2)) := by field_simp
        _ ≤ _ := by gcongr
    · rw [← Real.le_log_iff_exp_le (factor_posDef hp).det_pos]
      linarith
  have hcont : ContinuousOn G 𝒦 := by
    refine (continuous_pot h).continuousOn.sub (ContinuousOn.div_const ?_ 2)
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    exact ((Real.exp_pos _).trans_le hp.2).ne'
  have h01 : ((0, 1) : Vec d × Mat d) ∈ 𝒦 := hsub _ (by simp) le_rfl
  obtain ⟨p, hp, hmin⟩ := (isCompact_box _ _).exists_isMinOn ⟨_, h01⟩ hcont
  have hpdet : p.2.det ≠ 0 := by
    intro h0
    have := (Real.exp_pos _).trans_le hp.2
    simp [h0] at this
  have hpos := factor_posDef hpdet
  obtain ⟨k, hk⟩ := objective_eq_energy h
  refine ⟨(p.1, p.2 * p.2ᵀ), hpos, fun b hb => ?_⟩
  rw [hk _ hpos, hk _ hb]
  have hb' : energy V b = G (b.1, CFC.sqrt b.2) := by
    rw [hG]; simp only [sqrt_mul_transpose hb]
  rw [hb', ← hG]
  gcongr
  by_cases hle : G (b.1, CFC.sqrt b.2) ≤ G₀
  · exact hmin (hsub _ (sqrt_posDef hb).det_pos.ne' hle)
  · exact (hmin h01).trans (not_le.1 hle).le

theorem optimal_unique (h : Normalized V α β) {a b : Param d} (ha : IsOptimal V a)
    (hb : IsOptimal V b) : a = b := by
  obtain ⟨s₁, h₁, hs₁⟩ := exists_bound (posDef_isSymm (sqrt_posDef ha.posDef))
  obtain ⟨s₂, h₂, hs₂⟩ := exists_bound (posDef_isSymm (sqrt_posDef hb.posDef))
  have hs : 0 < max s₁ s₂ := lt_max_of_lt_left h₁
  have key := energy_lower h ha.posDef hb.posDef hs (hs₁ _ (le_max_left _ _))
    (hs₂ _ (le_max_right _ _))
  obtain ⟨hg, hH⟩ := stationary h ha
  have hR := sqrt_posDef ha.posDef
  have e : (CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2 = 0 := by
    have hu : IsUnit (CFC.sqrt a.2).det := hR.det_pos.ne'.isUnit
    rw [← hH]
    conv_lhs => enter [2, 1]; rw [← sqrt_mul_sqrt ha.posDef]
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sub_self]
  rw [e, hg, inner_zero_left, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero] at key
  have h3 := energy_le h hb ha.posDef
  have hα := h.pos
  have h4 := frobSq_nonneg (CFC.sqrt b.2 - CFC.sqrt a.2)
  have h5 : 0 ≤ α / 2 * ‖b.1 - a.1‖ ^ 2 := by positivity
  have hk : 0 < (α + ((max s₁ s₂) ^ 2)⁻¹) / 2 := by positivity
  have h6 : 0 ≤ (α + ((max s₁ s₂) ^ 2)⁻¹) / 2 * frobSq (CFC.sqrt b.2 - CFC.sqrt a.2) := by positivity
  have h7 : α / 2 * ‖b.1 - a.1‖ ^ 2 = 0 := by linarith
  have h8 : (α + ((max s₁ s₂) ^ 2)⁻¹) / 2 * frobSq (CFC.sqrt b.2 - CFC.sqrt a.2) = 0 := by linarith
  have h9 := sub_eq_zero.1 (eq_zero_of_frobSq ((mul_eq_zero.1 h8).resolve_left hk.ne'))
  have h10 : b.1 - a.1 = 0 := by
    simpa [hα.ne'] using h7
  refine Prod.ext (sub_eq_zero.1 h10).symm ?_
  rw [← sqrt_mul_sqrt ha.posDef, ← sqrt_mul_sqrt hb.posDef, h9]

/-- The stationarity conditions (2.7). -/
theorem optimal_stationary (h : Normalized V α β) {a : Param d} (ha : IsOptimal V a) :
    score V a = 0 ∧ a.2⁻¹ = meanHess V a := stationary h ha

/-- Lemma 3.3. -/
theorem gradient_domination (h : Normalized V α β) {opt a : Param d} (ho : IsOptimal V opt)
    {l Λ : ℝ} (hl : 0 < l) (hΛ : α⁻¹ ≤ Λ) (h₁ : l • (1 : Mat d) ≤ a.2)
    (h₂ : a.2 ≤ Λ • (1 : Mat d)) :
    l * (α + Λ⁻¹) * gap V opt a ≤ gradNormSq V a := by
  have hα := h.pos
  have hΛ0 : 0 < Λ := (inv_pos.2 hα).trans_le hΛ
  have ha : a.2.PosDef := by
    have := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul hl
    simpa using this.add_posSemidef (Matrix.le_iff.1 h₁)
  have hopt : opt.2 ≤ Λ • (1 : Mat d) := by
    have h3 := inv_anti ((Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul hα)
      ((meanHess_bounds h opt).1.trans_eq (stationary h ho).2.symm)
    have h4 : (α • (1 : Mat d))⁻¹ = α⁻¹ • 1 := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    rw [Matrix.nonsing_inv_nonsing_inv _ ho.posDef.det_pos.ne'.isUnit, h4] at h3
    refine h3.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.2 hΛ)
  have key := energy_lower h ha ho.posDef (Real.sqrt_pos.2 hΛ0) (sqrt_le ha h₂)
    (sqrt_le ho.posDef hopt)
  rw [Real.sq_sqrt hΛ0.le] at key
  have hk : 0 < α + Λ⁻¹ := by positivity
  have y1 := young_vec (score V a) (opt.1 - a.1) hα
  have y2 := young ((CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2)
    (CFC.sqrt opt.2 - CFC.sqrt a.2) hk
  have b1 := le_frobSq_sqrt_mul ha h₁ ((CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2)
  have b2 := (smul_one_le_iff (posDef_isSymm ha)).1 h₁ (score V a)
  have hu : IsUnit (CFC.sqrt a.2).det := (sqrt_posDef ha).det_pos.ne'.isUnit
  rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hu, ← Matrix.mul_assoc] at b1
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hgap : gap V opt a = energy V a - energy V opt := by
    rw [gap, hc a ha, hc opt ho.posDef]; ring
  set X := frobSq ((CFC.sqrt a.2)⁻¹ - meanHess V a * CFC.sqrt a.2)
  set N := frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
  have hg : gap V opt a ≤ ‖score V a‖ ^ 2 / (2 * α) + X / (2 * (α + Λ⁻¹)) := by
    rw [hgap]; linarith
  have hαΛ : α + Λ⁻¹ ≤ 2 * α := by
    have := inv_le_of_inv_le₀ hα hΛ
    linarith
  rw [gradNormSq]
  calc l * (α + Λ⁻¹) * gap V opt a
      ≤ l * (α + Λ⁻¹) * (‖score V a‖ ^ 2 / (2 * α) + X / (2 * (α + Λ⁻¹))) := by gcongr
    _ = (α + Λ⁻¹) / (2 * α) * (l * ‖score V a‖ ^ 2) + l * X / 2 := by field_simp
    _ ≤ 1 * (l * ‖score V a‖ ^ 2) + l * X / 2 := by
        gcongr
        exact (div_le_one (by positivity)).2 hαΛ
    _ ≤ _ := by linarith

end FisherRaoGVI
