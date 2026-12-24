module

public import FisherRaoGVI.Optimum
public import FisherRaoGVI.Descent
public import FisherRaoGVI.Covariance
public import FisherRaoGVI.Flow
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.Spectral
public import FisherRaoGVI.Scalar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Convergence in normalized coordinates

The analytic content of Theorems 3.4, 4.1 and 4.2 when `α I ≼ ∇²V ≼ β I`. `Main` transfers these
to general potentials by affine equivariance, with `β / α = κ_aff`. -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI.NormalAux

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

theorem smul_one_inv {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d))⁻¹ = c⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

theorem smul_one_posDef {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul hc

theorem inv_inv' {X : Mat d} (hX : X.PosDef) : X⁻¹⁻¹ = X :=
  Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hX.isUnit)

theorem le_of_inv_ge {X : Mat d} {c : ℝ} (hX : X.PosDef) (hc : 0 < c)
    (h : c • (1 : Mat d) ≤ X⁻¹) : X ≤ c⁻¹ • (1 : Mat d) := by
  have := inv_anti (smul_one_posDef hc) h
  rwa [inv_inv' hX, smul_one_inv hc] at this

theorem ge_of_inv_le {X : Mat d} {c : ℝ} (hX : X.PosDef) (hc : 0 < c)
    (h : X⁻¹ ≤ c • (1 : Mat d)) : c⁻¹ • (1 : Mat d) ≤ X := by
  have := inv_anti hX.inv h
  rwa [inv_inv' hX, smul_one_inv hc] at this

theorem smul_mono {A B : Mat d} {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.1 h).smul hc

theorem smul_one_mono {a b : ℝ} (h : a ≤ b) : a • (1 : Mat d) ≤ b • (1 : Mat d) := by
  rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.2 h)

theorem posDef_of_ge {X : Mat d} {c : ℝ} (hc : 0 < c) (h : c • (1 : Mat d) ≤ X) : X.PosDef := by
  simpa using (smul_one_posDef hc).add_posSemidef (Matrix.le_iff.1 h)

theorem gap_nonneg {opt a : Param d} (ho : IsOptimal V opt) (ha : a.2.PosDef) :
    0 ≤ gap V opt a := sub_nonneg.2 (ho.le a ha)

theorem gradNormSq_nonneg {a : Param d} (ha : a.2.PosDef) : 0 ≤ gradNormSq V a := by
  have h1 := (smul_one_le_iff (posDef_isSymm ha) (c := 0)).1
    (by rw [zero_smul]; exact ha.posSemidef.nonneg) (score V a)
  have h2 := frobSq_nonneg (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
  unfold gradNormSq
  linarith

/-- Grönwall's inequality in integrating-factor form, with the rate needed only for `t > 0`. -/
theorem gronwall {f g φ φ' : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → HasDerivWithinAt f (-g s) (Set.Ici 0) s)
    (hφ : ∀ s, 0 ≤ s → HasDerivWithinAt φ (φ' s) (Set.Ici 0) s)
    (hg : ∀ s, 0 < s → φ' s * f s ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ Real.exp (φ 0 - φ t) * f 0 := by
  have hq : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp (φ s) * f s)
      (Real.exp (φ s) * (φ' s * f s - g s)) (Set.Ici 0) s := fun s hs => by
    refine ((hφ s hs).exp.fun_mul (hf s hs)).congr_deriv ?_
    ring
  have hm : AntitoneOn (fun s => Real.exp (φ s) * f s) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hq s hs).continuousWithinAt)
      (fun s hs => (hq s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    rw [interior_Ici] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (hg s hs))
  have h1 : Real.exp (φ t) * f t ≤ Real.exp (φ 0) * f 0 :=
    hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

theorem gap_deriv (h : Normalized V α β) (opt : Param d) {a : ℝ → Param d} (hf : IsFlow V a) (s : ℝ)
    (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s => gap V opt (a s)) (-gradNormSq V (a s)) (Set.Ici 0) s :=
  (flow_dissipation h hf hs).sub_const _

/-- Geometric decay under an invariant. -/
theorem iterate_rate {opt : Param d} {U : Param d → Param d} {P : Param d → Prop} {q : ℝ}
    (hq : 0 ≤ q) (hU : ∀ b, P b → P (U b) ∧ gap V opt (U b) ≤ q * gap V opt b) {a : Param d}
    (ha : P a) (n : ℕ) : P (U^[n] a) ∧ gap V opt (U^[n] a) ≤ q ^ n * gap V opt a := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(hU _ ih.1).1, (hU _ ih.1).2.trans ?_⟩
    calc _ ≤ q * (q ^ n * gap V opt a) := mul_le_mul_of_nonneg_left ih.2 hq
      _ = _ := by ring

theorem kappa_ge (h : Normalized V α β) : 1 ≤ β / α := (one_le_div h.pos).2 h.le

theorem meanHess_nonneg (h : Normalized V α β) (a : Param d) : 0 ≤ meanHess V a := by
  have := (smul_one_mono (d := d) h.pos.le).trans (meanHess_bounds h a).1
  rwa [zero_smul] at this

theorem rate_nonneg (h : Normalized V α β) : 0 ≤ 1 - 2 / (9 * (β / α) ^ 2) := by
  have := kappa_ge h
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem one_le_mul (h : Normalized V α β) {Λ : ℝ} (hΛ : α⁻¹ ≤ Λ) : 1 ≤ β * Λ := by
  have hα := h.pos
  have hβ := hα.trans_le h.le
  calc 1 = α * α⁻¹ := (mul_inv_cancel₀ hα.ne').symm
    _ ≤ β * Λ := mul_le_mul h.le hΛ (by positivity) hβ.le

/-- One Bregman step, Lemmas B.4 and B.5 combined. -/
theorem breg_descent (h : Normalized V α β) (opt : Param d) {b : Param d} (hb : b.2.PosDef)
    {Λ τ : ℝ} (hbΛ : b.2 ≤ Λ • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ) (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹) :
    gap V opt (bregUpdate V τ b) ≤
      gap V opt b - τ / (2 * (1 + τ * (β * Λ)) ^ 2) * gradNormSq V b := by
  have hL := one_le_mul h hΛ
  have h1 := bregUpdate_descent h hb hbΛ hL hτ hτ'
  have h2 := bregUpdate_size h hb hL (conj_sqrt_bounds hb hbΛ (meanHess_nonneg h b)
    (meanHess_bounds h b).2 (h.pos.le.trans h.le)).2 hτ
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hτ).le
  have h4 : 1 / τ * (τ ^ 2 / (2 * (1 + τ * (β * Λ)) ^ 2) * gradNormSq V b) =
      τ / (2 * (1 + τ * (β * Λ)) ^ 2) * gradNormSq V b := by
    field_simp
  unfold gap
  linarith

/-- Common part of the two arbitrary-initialization bounds: a covariance recovery phase with
precision bound `β (x + 2)`, `x ↦ e^{-τ/2} x`, followed by geometric decay. -/
theorem arbitrary (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt)
    {U : Param d → Param d} {a : Param d} {l Λ τ : ℝ} (hl : 0 < l)
    (h₁ : (l / β) • (1 : Mat d) ≤ a.2) (h₂ : a.2 ≤ Λ • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ) (hτ : 0 < τ)
    (hU : ∀ b : Param d, b.2.PosDef → b.2 ≤ Λ • (1 : Mat d) →
      (U b).2.PosDef ∧ (U b).2 ≤ Λ • (1 : Mat d) ∧
      (∀ x : ℝ, 0 ≤ x → b.2⁻¹ ≤ (β * (x + 2)) • (1 : Mat d) →
        (U b).2⁻¹ ≤ (β * (Real.exp (-(τ / 2)) * x + 2)) • (1 : Mat d)) ∧
      gap V opt (U b) ≤ gap V opt b - τ / 8 * gradNormSq V b)
    {n₀ n : ℕ} (hn₀ : 2 / τ * max 0 (Real.log (1 / l)) ≤ n₀) (hn : n₀ ≤ n) :
    gap V opt (U^[n] a) ≤
      Real.exp (-((n - n₀ : ℝ) * τ / (24 * (β / α)))) * gap V opt a := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hΛ0 : 0 < Λ := (inv_pos.2 hα).trans_le hΛ
  have ha : a.2.PosDef := posDef_of_ge (by positivity) h₁
  have inv : ∀ k : ℕ, (U^[k] a).2.PosDef ∧ (U^[k] a).2 ≤ Λ • (1 : Mat d) ∧
      (U^[k] a).2⁻¹ ≤ (β * (Real.exp (-(k * (τ / 2))) * l⁻¹ + 2)) • (1 : Mat d) := by
    intro k
    induction k with
    | zero =>
      refine ⟨ha, h₂, ?_⟩
      have h3 := inv_anti (smul_one_posDef (by positivity)) h₁
      rw [smul_one_inv (by positivity), inv_div] at h3
      refine h3.trans (smul_one_mono ?_)
      rw [div_eq_mul_inv]
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
      gcongr
      linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨c1, c2, c3, _⟩ := hU _ ih.1 ih.2.1
      refine ⟨c1, c2, (c3 _ (by positivity) ih.2.2).trans (le_of_eq ?_)⟩
      rw [← mul_assoc, ← Real.exp_add]
      congr 5
      push_cast; ring
  have mono : ∀ k : ℕ, gap V opt (U^[k] a) ≤ gap V opt a := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h3 := (hU _ (inv k).1 (inv k).2.1).2.2.2
      have h4 := mul_nonneg (by positivity : 0 ≤ τ / 8) (gradNormSq_nonneg (V := V) (inv k).1)
      linarith
  have low : ∀ k : ℕ, n₀ ≤ k → (3 * β)⁻¹ • (1 : Mat d) ≤ (U^[k] a).2 := by
    intro k hk
    refine ge_of_inv_le (inv k).1 (by positivity) ((inv k).2.2.trans (smul_one_mono ?_))
    have h3 : Real.exp (-(k * (τ / 2))) ≤ l := by
      rw [← Real.le_log_iff_exp_le hl]
      have h4 : max 0 (Real.log (1 / l)) ≤ k * (τ / 2) := by
        have h5 : (n₀ : ℝ) ≤ k := by exact_mod_cast hk
        have h6 := mul_le_mul_of_nonneg_right (hn₀.trans h5) (by positivity : 0 ≤ τ / 2)
        have h7 : 2 / τ * max 0 (Real.log (1 / l)) * (τ / 2) = max 0 (Real.log (1 / l)) := by
          field_simp
        linarith
      have h5 := (le_max_right 0 _).trans h4
      rw [one_div, Real.log_inv] at h5
      linarith
    have h4 : Real.exp (-(k * (τ / 2))) * l⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one hl).2 h3
    nlinarith
  have step : ∀ k : ℕ, n₀ ≤ k → gap V opt (U^[k + 1] a) ≤
      Real.exp (-(τ / (24 * (β / α)))) * gap V opt (U^[k] a) := by
    intro k hk
    rw [Function.iterate_succ_apply']
    have h3 := (hU _ (inv k).1 (inv k).2.1).2.2.2
    have h4 := gradient_domination h ho (by positivity) hΛ (low k hk) (inv k).2.1
    have h5 := gap_nonneg ho (inv k).1
    have h6 : τ / (24 * (β / α)) * gap V opt (U^[k] a) ≤
        τ / 8 * gradNormSq V (U^[k] a) := by
      calc _ = τ / 8 * ((3 * β)⁻¹ * α * gap V opt (U^[k] a)) := by field_simp; ring
        _ ≤ τ / 8 * ((3 * β)⁻¹ * (α + Λ⁻¹) * gap V opt (U^[k] a)) := by
          gcongr
          linarith [inv_pos.2 hΛ0]
        _ ≤ _ := by gcongr
    have h7 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (τ / (24 * (β / α)))) h5
    linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => simpa using mono n₀
  | succ j ih =>
    refine (step (n₀ + j) (Nat.le_add_right _ _)).trans
      ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring

end FisherRaoGVI.NormalAux

open FisherRaoGVI.NormalAux

namespace FisherRaoGVI.Normalized

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

theorem flow_rate (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) (h₁ : β⁻¹ • (1 : Mat d) ≤ (a 0).2)
    (h₂ : (a 0).2 ≤ α⁻¹ • (1 : Mat d)) {t : ℝ} (ht : 0 ≤ t) :
    gap V opt (a t) ≤ Real.exp (-2 * t / (β / α)) * gap V opt (a 0) := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hb : ∀ s, 0 ≤ s → β⁻¹ • (1 : Mat d) ≤ (a s).2 ∧ (a s).2 ≤ α⁻¹ • (1 : Mat d) := by
    intro s hs
    obtain ⟨p1, p2⟩ := flow_precision_bounds h hf hs
    have he : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have q1 := inv_anti (smul_one_posDef (inv_pos.2 hβ)) h₁
    have q2 := inv_anti (hf.posDef 0 le_rfl) h₂
    rw [smul_one_inv (inv_pos.2 hβ), inv_inv] at q1
    rw [smul_one_inv (inv_pos.2 hα), inv_inv] at q2
    constructor
    · refine ge_of_inv_le (hf.posDef s hs) hβ (p2.trans ?_)
      refine (add_le_add_left (smul_mono he q1) _).trans (le_of_eq ?_)
      rw [smul_smul, ← add_smul]; congr 1; ring
    · refine le_of_inv_ge (hf.posDef s hs) hα (le_trans ?_ p1)
      refine le_trans (le_of_eq ?_) (add_le_add_left (smul_mono he q2) _)
      rw [smul_smul, ← add_smul]; congr 1; ring
  have key := gronwall (φ := fun s => 2 / (β / α) * s) (φ' := fun _ => 2 / (β / α))
    (gap_deriv h opt hf)
    (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (2 / (β / α))).hasDerivWithinAt)
    (fun s hs => by
      have := gradient_domination h ho (inv_pos.2 hβ) le_rfl (hb s hs.le).1 (hb s hs.le).2
      refine le_trans (le_of_eq ?_) this
      rw [inv_inv]; field_simp; ring) ht
  refine key.trans (le_of_eq ?_)
  congr 2
  ring

theorem flow_rate_arbitrary (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt)
    {a : ℝ → Param d} (hf : IsFlow V a) {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1)
    (h₁ : (ζ / β) • (1 : Mat d) ≤ (a 0).2) {t : ℝ} (ht : 0 ≤ t) :
    gap V opt (a t) ≤ Real.exp (1 / (β / α)) * gap V opt (a 0) *
      (1 + ζ * (Real.exp t - 1)) ^ (-2 / (β / α)) := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hκ := kappa_ge h
  have hκ0 : 0 < β / α := by positivity
  have hw : ∀ s, 0 ≤ s → 1 ≤ 1 + ζ * (Real.exp s - 1) := fun s hs => by
    have := mul_nonneg hζ.le (sub_nonneg.2 (Real.one_le_exp hs))
    linarith
  have key := gronwall
    (φ := fun s => (2 * Real.log (1 + ζ * (Real.exp s - 1)) + Real.exp (-s)) / (β / α))
    (φ' := fun s => (2 * (ζ * Real.exp s / (1 + ζ * (Real.exp s - 1))) - Real.exp (-s)) / (β / α))
    (gap_deriv h opt hf)
    (fun s hs => by
      have d1 : HasDerivAt (fun s => 1 + ζ * (Real.exp s - 1)) (ζ * Real.exp s) s :=
        (((Real.hasDerivAt_exp s).sub_const 1).const_mul ζ).const_add 1
      have d2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      have d3 := (((d1.log (by linarith [hw s hs])).const_mul 2).fun_add d2).div_const (β / α)
      exact (d3.congr_deriv (by ring)).hasDerivWithinAt)
    (fun s hs => by
      have hE := Real.exp_pos s
      have hw0 : 0 < 1 + ζ * (Real.exp s - 1) := by linarith [hw s hs.le]
      have he1 : Real.exp (-s) < 1 := by simpa using hs
      have he := Real.exp_pos (-s)
      have hee : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
      obtain ⟨p1, p2⟩ := flow_precision_bounds h hf hs.le
      have hC0 := hf.posDef 0 le_rfl
      have hCs := hf.posDef s hs.le
      have q1 := inv_anti (smul_one_posDef (by positivity)) h₁
      rw [smul_one_inv (by positivity), inv_div] at q1
      set q := ζ * Real.exp s / (1 + ζ * (Real.exp s - 1)) with hq
      have hq0 : 0 < q := by positivity
      have hq1 : q ≤ 1 := by rw [hq, div_le_one hw0]; linarith
      have b1 : (β / q)⁻¹ • (1 : Mat d) ≤ (a s).2 := by
        refine ge_of_inv_le hCs (by positivity) (p2.trans ?_)
        refine (add_le_add_left (smul_mono he.le q1) _).trans (le_of_eq ?_)
        rw [smul_smul, ← add_smul]
        congr 1
        rw [hq, Real.exp_neg]
        field_simp
      have hα' : 0 < α * (1 - Real.exp (-s)) := mul_pos hα (by linarith)
      have b2 : (a s).2 ≤ (α * (1 - Real.exp (-s)))⁻¹ • (1 : Mat d) := by
        refine le_of_inv_ge hCs hα' (le_trans ?_ p1)
        have := smul_mono he.le hC0.inv.posSemidef.nonneg
        rw [smul_zero] at this
        exact le_add_of_nonneg_left this
      have g1 := gradient_domination h ho (by positivity)
        (inv_anti₀ hα' (by nlinarith)) b1 b2
      have g2 := gap_nonneg ho hCs
      refine le_trans ?_ g1
      refine mul_le_mul_of_nonneg_right ?_ g2
      rw [inv_inv, inv_div]
      have : q / β * (α + α * (1 - Real.exp (-s))) = (2 * q - Real.exp (-s) * q) / (β / α) := by
        field_simp; ring
      rw [this]
      gcongr
      nlinarith) ht
  have hg0 := gap_nonneg ho (hf.posDef 0 le_rfl)
  have hw0 : 0 < 1 + ζ * (Real.exp t - 1) := by linarith [hw t ht]
  refine key.trans ?_
  rw [Real.rpow_def_of_pos hw0, mul_right_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hg0
  have h5 : 0 ≤ Real.exp (-t) / (β / α) := by positivity
  simp only [Real.exp_zero, sub_self, mul_zero, add_zero, Real.log_one, neg_zero, zero_add]
  have h6 : 1 / (β / α) - (2 * Real.log (1 + ζ * (Real.exp t - 1)) + Real.exp (-t)) / (β / α) =
    1 / (β / α) + Real.log (1 + ζ * (Real.exp t - 1)) * (-2 / (β / α))
      - Real.exp (-t) / (β / α) := by ring
  linarith

theorem riem_rate (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt) {a : Param d}
    (h₁ : β⁻¹ • (1 : Mat d) ≤ a.2) (h₂ : a.2 ≤ α⁻¹ • (1 : Mat d)) (n : ℕ) :
    gap V opt ((riemUpdate V (2 * (β / α))⁻¹)^[n] a) ≤
      (1 - 2 / (9 * (β / α) ^ 2)) ^ n * gap V opt a := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hκ := kappa_ge h
  have hτ : 0 < (2 * (β / α))⁻¹ := by positivity
  refine (iterate_rate (U := riemUpdate V (2 * (β / α))⁻¹)
    (P := fun b => (2 * β)⁻¹ • (1 : Mat d) ≤ b.2 ∧ b.2 ≤ α⁻¹ • (1 : Mat d))
    (rate_nonneg h) ?_ ⟨le_trans (smul_one_mono ?_) h₁, h₂⟩ n).2
  · rintro b ⟨b1, b2⟩
    have hb := posDef_of_ge (by positivity) b1
    have hτ1 : (2 * (β / α))⁻¹ ≤ (β * α⁻¹)⁻¹ := by
      rw [← div_eq_mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
    refine ⟨⟨riemStep_ge (m := b.1) hα hb b1 b2 (meanHess_bounds h b) h.le hτ hτ1,
      riemStep_le (m := b.1) hα hb b2 le_rfl (meanHess_bounds h b) hτ hτ1 h.le⟩, ?_⟩
    have d1 := riemUpdate_descent h hb b2 (one_le_mul h le_rfl) hτ (by rw [div_eq_mul_inv])
    have d2 := gradient_domination h ho (by positivity) le_rfl b1 b2
    have d3 := gap_nonneg ho hb
    rw [inv_inv] at d2
    have d4 : (2 * β)⁻¹ * (α + α) = 1 / (β / α) := by field_simp; ring
    rw [d4] at d2
    have d5 := mul_le_mul_of_nonneg_left d2 (half_pos hτ).le
    have d6 : 2 / (9 * (β / α) ^ 2) * gap V opt b ≤
        (2 * (β / α))⁻¹ / 2 * (1 / (β / α) * gap V opt b) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ d3
      have : (2 * (β / α))⁻¹ / 2 * (1 / (β / α)) = 1 / (4 * (β / α) ^ 2) := by field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (β / α)]
    unfold gap at *
    linarith
  · exact inv_anti₀ hβ (by linarith)

theorem breg_rate (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt) {a : Param d}
    (h₁ : β⁻¹ • (1 : Mat d) ≤ a.2) (h₂ : a.2 ≤ α⁻¹ • (1 : Mat d)) (n : ℕ) :
    gap V opt ((bregUpdate V (2 * (β / α))⁻¹)^[n] a) ≤
      (1 - 2 / (9 * (β / α) ^ 2)) ^ n * gap V opt a := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hκ := kappa_ge h
  have hτ : 0 < (2 * (β / α))⁻¹ := by positivity
  refine (iterate_rate (U := bregUpdate V (2 * (β / α))⁻¹)
    (P := fun b => β⁻¹ • (1 : Mat d) ≤ b.2 ∧ b.2 ≤ α⁻¹ • (1 : Mat d))
    (rate_nonneg h) ?_ ⟨h₁, h₂⟩ n).2
  rintro b ⟨b1, b2⟩
  have hb := posDef_of_ge (by positivity) b1
  have hτ1 : (2 * (β / α))⁻¹ ≤ (β * α⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
  refine ⟨⟨bregStep_ge (m := b.1) hβ hb b1 (meanHess_nonneg h b) (meanHess_bounds h b).2 hτ,
    bregStep_le (m := b.1) hα hb b2 le_rfl (meanHess_bounds h b).1 hτ⟩, ?_⟩
  have d1 := breg_descent h opt hb b2 le_rfl hτ hτ1
  have d2 := gradient_domination h ho (by positivity) le_rfl b1 b2
  rw [inv_inv] at d2
  have d3 : (2 * (β / α))⁻¹ / (2 * (1 + (2 * (β / α))⁻¹ * (β * α⁻¹)) ^ 2) =
      1 / (9 * (β / α)) := by field_simp; norm_num
  rw [d3] at d1
  have d5 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ 1 / (9 * (β / α)))
  have d6 : 1 / (9 * (β / α)) * (β⁻¹ * (α + α) * gap V opt b) =
      2 / (9 * (β / α) ^ 2) * gap V opt b := by field_simp; ring
  linarith

/-- The estimate before the hitting time is read off in the proof of Theorem 4.2. -/
theorem riem_rate_arbitrary (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt)
    {a : Param d} {l Λ τ : ℝ} (hl : 0 < l) (h₁ : (l / β) • (1 : Mat d) ≤ a.2)
    (h₂ : a.2 ≤ Λ • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ) (hτ : 0 < τ) (hτ' : τ ≤ (2 * (β * Λ))⁻¹)
    {n₀ n : ℕ} (hn₀ : 2 / τ * max 0 (Real.log (1 / l)) ≤ n₀) (hn : n₀ ≤ n) :
    gap V opt ((riemUpdate V τ)^[n] a) ≤
      Real.exp (-((n - n₀ : ℝ) * τ / (24 * (β / α)))) * gap V opt a := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hL := one_le_mul h hΛ
  have hτ1 : τ ≤ (β * Λ)⁻¹ := hτ'.trans (inv_anti₀ (by positivity) (by linarith))
  refine arbitrary h ho hl h₁ h₂ hΛ hτ (fun b hb hbΛ => ⟨?_, ?_, fun x hx hbx => ?_, ?_⟩) hn₀ hn
  · exact riemStep_posDef (m := b.1) hb (meanHess_isSymm h b)
  · exact riemStep_le (m := b.1) hα hb hbΛ hΛ (meanHess_bounds h b) hτ hτ1 h.le
  · have hM : τ • (CFC.sqrt b.2 * meanHess V b * CFC.sqrt b.2) ≤ 1 := by
      refine (smul_mono hτ.le (conj_sqrt_bounds hb hbΛ (meanHess_nonneg h b)
        (meanHess_bounds h b).2 hβ.le).2).trans ?_
      rw [smul_smul]
      refine (smul_one_mono (b := 1) ?_).trans (one_smul _ _).le
      calc τ * (β * Λ) ≤ (β * Λ)⁻¹ * (β * Λ) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have he3 := Real.exp_one_lt_three
    have u1 := riemStep_inv_upper (g := score V b) (m := b.1) hb (meanHess_nonneg h b) hτ hM
    refine u1.trans ((smul_mono (Real.exp_pos _).le (add_le_add hbx
      (smul_mono (mul_nonneg (by linarith) hτ.le) (meanHess_bounds h b).2))).trans ?_)
    rw [smul_smul, ← add_smul, smul_smul]
    refine smul_one_mono ?_
    have e1 : Real.exp (-τ) ≤ Real.exp (-(τ / 2)) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    have e3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp τ) (Real.exp_pos (-τ)).le
    have e4 := mul_le_mul_of_nonneg_right e1 hx
    have e5 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3 - Real.exp 1) hτ.le)
      (Real.exp_pos (-τ)).le
    have e6 : Real.exp (-τ) * (x + 2 + (Real.exp 1 - 1) * τ) ≤ Real.exp (-(τ / 2)) * x + 2 := by
      linarith
    calc _ = β * (Real.exp (-τ) * (x + 2 + (Real.exp 1 - 1) * τ)) := by ring
      _ ≤ _ := by gcongr
  · have d1 := riemUpdate_descent h hb hbΛ hL hτ hτ'
    have d2 := mul_nonneg hτ.le (gradNormSq_nonneg (V := V) hb)
    unfold gap
    linarith

theorem breg_rate_arbitrary (h : Normalized V α β) {opt : Param d} (ho : IsOptimal V opt)
    {a : Param d} {l Λ τ : ℝ} (hl : 0 < l) (h₁ : (l / β) • (1 : Mat d) ≤ a.2)
    (h₂ : a.2 ≤ Λ • (1 : Mat d)) (hΛ : α⁻¹ ≤ Λ) (hτ : 0 < τ) (hτ' : τ ≤ (β * Λ)⁻¹)
    {n₀ n : ℕ} (hn₀ : 2 / τ * max 0 (Real.log (1 / l)) ≤ n₀) (hn : n₀ ≤ n) :
    gap V opt ((bregUpdate V τ)^[n] a) ≤
      Real.exp (-((n - n₀ : ℝ) * τ / (24 * (β / α)))) * gap V opt a := by
  have hα := h.pos
  have hβ : 0 < β := hα.trans_le h.le
  have hL := one_le_mul h hΛ
  have hτL : τ * (β * Λ) ≤ 1 := by
    calc τ * (β * Λ) ≤ (β * Λ)⁻¹ * (β * Λ) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hτ1 : τ ≤ 1 := by nlinarith
  refine arbitrary h ho hl h₁ h₂ hΛ hτ (fun b hb hbΛ => ⟨?_, ?_, fun x hx hbx => ?_, ?_⟩) hn₀ hn
  · exact (bregStep_inv (m := b.1) hb (meanHess_nonneg h b) hτ).1
  · exact bregStep_le (m := b.1) hα hb hbΛ hΛ (meanHess_bounds h b).1 hτ
  · have he3 := Real.exp_one_lt_three
    have u1 := (bregStep_inv (g := score V b) (m := b.1) hb (meanHess_nonneg h b) hτ).2
    refine (le_of_eq u1).trans ((smul_mono (by positivity) (add_le_add hbx
      (smul_mono hτ.le (meanHess_bounds h b).2))).trans ?_)
    rw [smul_smul, ← add_smul, smul_smul]
    refine smul_one_mono ?_
    have e1 : (1 + τ)⁻¹ ≤ Real.exp (-(τ / 2)) := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      have := Scalar.exp_chord (x := τ / 2) (by linarith) (by linarith)
      nlinarith
    have e2 : (1 + τ)⁻¹ * (2 + τ) ≤ 2 := by
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have e4 := mul_le_mul_of_nonneg_right e1 hx
    calc _ = β * ((1 + τ)⁻¹ * x + (1 + τ)⁻¹ * (2 + τ)) := by ring
      _ ≤ _ := by gcongr
  · have d1 := breg_descent h opt hb hbΛ hΛ hτ hτ'
    have d2 := gradNormSq_nonneg (V := V) hb
    have d3 : τ / 8 ≤ τ / (2 * (1 + τ * (β * Λ)) ^ 2) := by
      have : 0 < τ * (β * Λ) := by positivity
      refine div_le_div_of_nonneg_left hτ.le (by positivity) ?_
      nlinarith
    have d4 := mul_le_mul_of_nonneg_right d3 d2
    linarith

end FisherRaoGVI.Normalized
