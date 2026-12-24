module

public import FisherRaoGVI.Retraction
public import FisherRaoGVI.KL
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.LogDet
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Tactic

/-! # Lemma 3.1 (covariance along the flow) and energy dissipation -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

namespace FlowAux

variable {d : ℕ} {S : Set ℝ} {t : ℝ}

theorem mat_iff {C : ℝ → Mat d} {C' : Mat d} :
    HasDerivWithinAt C C' S t ↔ ∀ i j, HasDerivWithinAt (fun s => C s i j) (C' i j) S t := by
  constructor
  · intro h i j
    exact (hasDerivWithinAt_pi.1 ((hasDerivWithinAt_pi (φ := C) (φ' := C')).1 h i)) j
  · intro h
    exact (hasDerivWithinAt_pi (φ := C) (φ' := C')).2 fun i => hasDerivWithinAt_pi.2 (h i)

theorem mat_mul {A B : ℝ → Mat d} {A' B' : Mat d} (hA : HasDerivWithinAt A A' S t)
    (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => A s * B s) (A' * B t + A t * B') S t := by
  rw [mat_iff] at *
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem mat_const (A : Mat d) : HasDerivWithinAt (fun _ : ℝ => A) 0 S t :=
  mat_iff.2 fun _ _ => hasDerivWithinAt_const _ _ _

theorem mat_const_mul (A : Mat d) {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => A * B s) (A * B') S t := by
  simpa using mat_mul (mat_const A) hB

theorem mat_mul_const (A : Mat d) {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => B s * A) (B' * A) S t := by
  simpa using mat_mul hB (mat_const A)

theorem mat_sub_const (A : Mat d) {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => B s - A) B' S t :=
  mat_iff.2 fun i j => (mat_iff.1 hB i j).sub_const (A i j)

theorem mat_trace {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => (B s).trace) B'.trace S t := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivWithinAt.fun_sum fun k _ => mat_iff.1 hB k k

open scoped Matrix.Norms.Operator in
theorem mat_inv {C : ℝ → Mat d} {C' : Mat d} (hC : HasDerivWithinAt C C' S t)
    (h : IsUnit (C t)) :
    HasDerivWithinAt (fun s => (C s)⁻¹) (-((C t)⁻¹ * C' * (C t)⁻¹)) S t := by
  obtain ⟨u, hu⟩ := h
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  have h2 := h1.comp_hasDerivWithinAt t hC
  have h3 : (↑u⁻¹ : Mat d) = (C t)⁻¹ := by rw [← hu, Matrix.coe_units_inv]
  have h4 : (fun s => (C s)⁻¹) = Ring.inverse ∘ C := by
    funext s; exact Matrix.nonsing_inv_eq_ringInverse (C s)
  rw [h4]
  have h5 : (-ContinuousLinearMap.mulLeftRight ℝ (Mat d) ↑u⁻¹ ↑u⁻¹) C' =
      -((C t)⁻¹ * C' * (C t)⁻¹) := by
    rw [← h3]; rfl
  rw [← h5]
  exact h2

theorem squeeze {f lo hi : ℝ → ℝ} {f' : ℝ} (hl : HasDerivWithinAt lo f' S t)
    (hh : HasDerivWithinAt hi f' S t) (h1 : ∀ s ∈ S, lo s ≤ f s) (h2 : ∀ s ∈ S, f s ≤ hi s)
    (h3 : lo t = f t) (h4 : hi t = f t) : HasDerivWithinAt f f' S t := by
  rw [hasDerivWithinAt_iff_isLittleO] at *
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hl.bound hc, hh.bound hc, self_mem_nhdsWithin] with s a b hs
  have := h1 s hs
  have := h2 s hs
  rw [Real.norm_eq_abs, abs_le] at *
  constructor <;> linarith

/-- A function vanishing at `t` has a square with zero derivative there. -/
theorem sq_zero {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' S t) (h0 : f t = 0) :
    HasDerivWithinAt (fun s => f s ^ 2) 0 S t := by
  simpa [h0] using hf.fun_pow 2

theorem frobSq_zero {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) (h0 : B t = 0) :
    HasDerivWithinAt (fun s => frobSq (B s)) 0 S t := by
  have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => HasDerivWithinAt.fun_sum
    (u := Finset.univ) fun j _ => sq_zero (mat_iff.1 hB i j) (by simp [h0])
  simpa [frobSq] using this

theorem mat_quad (x : Fin d → ℝ) {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => x ⬝ᵥ B s *ᵥ x) (x ⬝ᵥ B' *ᵥ x) S t := by
  simp only [dotProduct, Matrix.mulVec]
  exact HasDerivWithinAt.fun_sum fun i _ => (HasDerivWithinAt.fun_sum fun j _ =>
    (mat_iff.1 hB i j).mul_const (x j)).const_mul (x i)

theorem mat_transpose {B : ℝ → Mat d} {B' : Mat d} (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s => (B s)ᵀ) B'ᵀ S t :=
  mat_iff.2 fun i j => mat_iff.1 hB j i

theorem le_iff_quad {A B : Mat d} (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ x : Fin d → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  have hs : (B - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      hA.eq, hB.eq]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [hs, true_and, star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]

/-- The scalar relaxation equation `p' = h - p` with `h ≥ c`. -/
theorem relax {p h : ℝ → ℝ} {c : ℝ}
    (hp : ∀ s, 0 ≤ s → HasDerivWithinAt p (h s - p s) (Set.Ici 0) s)
    (hc : ∀ s, 0 ≤ s → c ≤ h s) (ht : 0 ≤ t) :
    Real.exp (-t) * p 0 + c * (1 - Real.exp (-t)) ≤ p t := by
  have hq : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp s * (p s - c))
      (Real.exp s * (h s - c)) (Set.Ici 0) s := fun s hs => by
    refine ((Real.hasDerivAt_exp s).hasDerivWithinAt.fun_mul
      ((hp s hs).sub_const c)).congr_deriv ?_
    ring
  have hm : MonotoneOn (fun s => Real.exp s * (p s - c)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hq s hs).continuousWithinAt)
      (fun s hs => (hq s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    exact mul_nonneg (Real.exp_pos s).le (sub_nonneg.2 (hc s (interior_subset hs)))
  have h1 := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t)).le
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  simp only [Real.exp_zero, one_mul, ← mul_assoc, h3] at h2
  linarith

theorem prec_deriv {V : Vec d → ℝ} {a : ℝ → Param d} (hf : IsFlow V a) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (a s).2⁻¹) (meanHess V (a t) - (a t).2⁻¹) (Set.Ici 0) t := by
  have hu := (hf.posDef t ht).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  convert mat_inv (hf.cov t ht) hu using 1
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ hd, one_mul, ← mul_assoc, ← mul_assoc,
    Matrix.nonsing_inv_mul _ hd, one_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hd, neg_sub]

theorem sqrt_sub_one_le {N : Mat d} (hN : N.PosDef) :
    (CFC.sqrt N - 1).IsSymm ∧ frobSq (CFC.sqrt N - 1) ≤ frobSq (N - 1) := by
  obtain ⟨U, w, h1, h2, rfl⟩ := exists_diag (posDef_isSymm hN)
  have hw : ∀ i, 0 ≤ w i := by
    refine (smul_one_le_diag_iff h1 h2).1 ?_
    rw [zero_smul]; exact hN.posSemidef.nonneg
  have hs : ∀ v : Fin d → ℝ, U * Matrix.diagonal v * Uᵀ - 1 =
      U * Matrix.diagonal (fun i => v i - 1) * Uᵀ := fun v => by
    rw [← Matrix.diagonal_sub, Matrix.diagonal_one, mul_sub, sub_mul, mul_one, h1]
  refine ⟨(posDef_isSymm (sqrt_posDef hN)).sub Matrix.isSymm_one, ?_⟩
  rw [sqrt_diag h2 hw, hs, hs, frobSq_diag h2, frobSq_diag h2]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 := Real.sq_sqrt (hw i)
  have h4 := Real.sqrt_nonneg (w i)
  have h5 : w i - 1 = (√(w i) - 1) * (√(w i) + 1) := by linarith
  rw [h5, mul_pow]
  nlinarith [sq_nonneg (√(w i) - 1), mul_nonneg (sq_nonneg (√(w i) - 1)) h4,
    mul_nonneg (sq_nonneg (√(w i) - 1)) (sq_nonneg (√(w i)))]

theorem abs_sq_entry_le {E : Mat d} (hE : E.IsSymm) (i j : Fin d) :
    |(E * E) i j| ≤ frobSq E := by
  have hr : ∀ i, ∑ k, E i k ^ 2 ≤ frobSq E := fun i =>
    Finset.single_le_sum (f := fun i => ∑ k, E i k ^ 2)
      (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ k, |E i k * E k j| ≤ ∑ k, (E i k ^ 2 + E j k ^ 2) / 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hE.apply j k, abs_mul, ← sq_abs (E i k), ← sq_abs (E j k)]
    nlinarith [sq_nonneg (|E i k| - |E j k|)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h1
  rw [Matrix.mul_apply]
  linarith [Finset.abs_sum_le_sum_abs (fun k => E i k * E k j) Finset.univ, hr i, hr j]

/-- Derivative of the square root at the identity. -/
theorem sqrt_deriv {N : ℝ → Mat d} {N' : Mat d} (hN : HasDerivWithinAt N N' S t)
    (hp : ∀ s ∈ S, (N s).PosDef) (ht : t ∈ S) (h1 : N t = 1) :
    HasDerivWithinAt (fun s => CFC.sqrt (N s) - 1) ((1 / 2 : ℝ) • N') S t := by
  have hN1 : HasDerivWithinAt (fun s => N s - 1) N' S t := mat_sub_const 1 hN
  have hF := frobSq_zero hN1 (by simp [h1])
  rw [mat_iff]
  intro i j
  have hij := (mat_iff.1 hN1 i j).const_mul (1 / 2 : ℝ)
  have hF2 := hF.const_mul (1 / 2 : ℝ)
  have key : ∀ s ∈ S, |(CFC.sqrt (N s) - 1) i j - 1 / 2 * (N s - 1) i j| ≤
      1 / 2 * frobSq (N s - 1) := fun s hs => by
    obtain ⟨a1, a2⟩ := sqrt_sub_one_le (hp s hs)
    have a3 := abs_sq_entry_le a1 i j
    have a4 : (CFC.sqrt (N s) - 1) * (CFC.sqrt (N s) - 1) =
        (N s - 1) - (2 : ℝ) • (CFC.sqrt (N s) - 1) := by
      rw [sub_mul, mul_sub, sqrt_mul_sqrt (hp s hs), two_smul]; simp only [mul_one, one_mul]; abel
    rw [a4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, abs_le] at a3
    rw [abs_le]
    constructor <;> linarith [a3.1, a3.2]
  have hz : frobSq (0 : Mat d) = 0 := by simp [frobSq]
  have e0 : (CFC.sqrt (N t) - 1) i j = 1 / 2 * (N t - 1) i j := by
    have := key t ht
    rw [h1, sub_self, hz, mul_zero] at this
    rw [h1, sub_self]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  refine squeeze (lo := fun s => 1 / 2 * (N s - 1) i j - 1 / 2 * frobSq (N s - 1))
    (hi := fun s => 1 / 2 * (N s - 1) i j + 1 / 2 * frobSq (N s - 1))
    ((hij.fun_sub hF2).congr_deriv (by simp)) ((hij.fun_add hF2).congr_deriv (by simp))
    (fun s hs => by linarith [(abs_le.1 (key s hs)).1])
    (fun s hs => by linarith [(abs_le.1 (key s hs)).2]) ?_ ?_
  · rw [e0, h1, sub_self, hz]; ring
  · rw [e0, h1, sub_self, hz]; ring

theorem logDet_tangent {R T : Mat d} (hR : R.PosDef) (hT : T.PosDef) :
    -Real.log R.det - (R⁻¹ * (T - R)).trace ≤ -Real.log T.det := by
  obtain ⟨U, w, h1, h2, hw⟩ := exists_diag (posDef_isSymm hR)
  obtain ⟨U', w', h1', h2', hw'⟩ := exists_diag (posDef_isSymm hT)
  have hs : 0 < 1 + ∑ i, |w i| + ∑ i, |w' i| := by positivity
  have hle : ∀ (v : Fin d → ℝ) i, v i ≤ ∑ i, |v i| := fun v i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hn : ∀ v : Fin d → ℝ, 0 ≤ ∑ i, |v i| := fun v =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have := logDet_strong_convex hR hT hs
    (by rw [hw]; exact (diag_le_smul_one_iff h1 h2).2 fun i => by linarith [hle w i, hn w'])
    (by rw [hw']; exact (diag_le_smul_one_iff h1' h2').2 fun i => by linarith [hle w' i, hn w])
  have h3 : 0 ≤ frobSq (T - R) / (2 * (1 + ∑ i, |w i| + ∑ i, |w' i|) ^ 2) :=
    div_nonneg (frobSq_nonneg _) (by positivity)
  linarith

/-- Jacobi's formula for `log det`. -/
theorem logDet_deriv {C : ℝ → Mat d} {C' : Mat d} (hC : HasDerivWithinAt C C' S t)
    (hp : ∀ s ∈ S, (C s).PosDef) (ht : t ∈ S) :
    HasDerivWithinAt (fun s => -Real.log (C s).det) (-((C t)⁻¹ * C').trace) S t := by
  have h1 : HasDerivWithinAt (fun s => C s - C t) C' S t := mat_sub_const _ hC
  have h2 := mat_trace (mat_const_mul (C t)⁻¹ h1)
  have h3 := mat_trace (mat_mul (mat_inv hC (hp t ht).isUnit) h1)
  refine squeeze (lo := fun s => -Real.log (C t).det - ((C t)⁻¹ * (C s - C t)).trace)
    (hi := fun s => -Real.log (C t).det - ((C s)⁻¹ * (C s - C t)).trace)
    ((h2.const_sub _).congr_deriv (by simp)) ((h3.const_sub _).congr_deriv (by simp))
    (fun s hs => logDet_tangent (hp t ht) (hp s hs)) (fun s hs => ?_) (by simp) (by simp)
  have := logDet_tangent (hp s hs) (hp t ht)
  rw [← neg_sub (C s) (C t), mul_neg, Matrix.trace_neg] at this
  linarith

end FlowAux

variable {d : ℕ} {V : Vec d → ℝ} {α β : ℝ}

open FlowAux in
/-- Lemma 3.1, stated for the precision. -/
theorem flow_precision_bounds (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-t) • (a 0).2⁻¹ + (α * (1 - Real.exp (-t))) • (1 : Mat d) ≤ (a t).2⁻¹ ∧
      (a t).2⁻¹ ≤ Real.exp (-t) • (a 0).2⁻¹ + (β * (1 - Real.exp (-t))) • (1 : Mat d) := by
  have hP : ∀ s, 0 ≤ s → ((a s).2⁻¹).IsSymm := fun s hs => posDef_isSymm (hf.posDef s hs).inv
  have h1 : (1 : Mat d).IsSymm := Matrix.isSymm_one
  have hH := fun s => meanHess_isSymm h (a s)
  have hb := fun s => meanHess_bounds h (a s)
  constructor
  · rw [le_iff_quad (((hP 0 le_rfl).smul _).add (h1.smul _)) (hP t ht)]
    intro x
    have := relax (p := fun s => x ⬝ᵥ (a s).2⁻¹ *ᵥ x) (h := fun s => x ⬝ᵥ meanHess V (a s) *ᵥ x)
      (c := α * (x ⬝ᵥ x))
      (fun s hs => by
        simpa [Matrix.sub_mulVec, dotProduct_sub] using mat_quad x (prec_deriv hf hs))
      (fun s _ => by
        simpa [Matrix.smul_mulVec, dotProduct_smul] using
          (le_iff_quad (h1.smul α) (hH s)).1 (hb s).1 x) ht
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul]
    linarith
  · rw [le_iff_quad (hP t ht) (((hP 0 le_rfl).smul _).add (h1.smul _))]
    intro x
    have := relax (p := fun s => -(x ⬝ᵥ (a s).2⁻¹ *ᵥ x))
      (h := fun s => -(x ⬝ᵥ meanHess V (a s) *ᵥ x)) (c := -(β * (x ⬝ᵥ x)))
      (fun s hs => by
        refine (mat_quad x (prec_deriv hf hs)).fun_neg.congr_deriv ?_
        rw [Matrix.sub_mulVec, dotProduct_sub]; ring)
      (fun s _ => neg_le_neg (by
        simpa [Matrix.smul_mulVec, dotProduct_smul] using
          (le_iff_quad (hH s) (h1.smul β)).1 (hb s).2 x)) ht
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul]
    linarith

open FlowAux in
/-- Derivative of the expected potential along the flow. -/
theorem FlowAux.potential_deriv (h : Normalized V α β) {a : ℝ → Param d} {m' : Vec d} {C' : Mat d}
    {S : Set ℝ} {t : ℝ} (hp : ∀ s ∈ S, (a s).2.PosDef) (ht : t ∈ S)
    (hm : HasDerivWithinAt (fun s => (a s).1) m' S t)
    (hC : HasDerivWithinAt (fun s => (a s).2) C' S t) :
    HasDerivWithinAt (fun s => ∫ θ, V θ ∂law (a s))
      (-inner ℝ (score V (a t)) m' + (((CFC.sqrt (a t).2 * ((1 / 2 : ℝ) •
        ((CFC.sqrt (a t).2)⁻¹ * C' * (CFC.sqrt (a t).2)⁻¹)))ᵀ *
          meanHess V (a t) * CFC.sqrt (a t).2).trace)) S t := by
  have hR := sqrt_posDef (hp t ht)
  have hRR := sqrt_mul_sqrt (hp t ht)
  set R := CFC.sqrt (a t).2 with hRdef
  have hRs : Rᵀ = R := (posDef_isSymm hR).eq
  have hRd := (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hRi : (R⁻¹)ᵀ = R⁻¹ := (posDef_isSymm hR.inv).eq
  have hN : HasDerivWithinAt (fun s => R⁻¹ * (a s).2 * R⁻¹) (R⁻¹ * C' * R⁻¹) S t :=
    mat_mul_const _ (mat_const_mul _ hC)
  have hNp : ∀ s ∈ S, (R⁻¹ * (a s).2 * R⁻¹).PosDef := fun s hs => by
    have := (hp s hs).conjTranspose_mul_mul_same (B := R⁻¹)
      (Matrix.mulVec_injective_of_isUnit hR.inv.isUnit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRi] at this
  have hN1 : R⁻¹ * (a t).2 * R⁻¹ = 1 := by
    rw [← hRR, ← mul_assoc, Matrix.nonsing_inv_mul _ hRd, one_mul, Matrix.mul_nonsing_inv _ hRd]
  have hD := mat_const_mul R (sqrt_deriv hN hNp ht hN1)
  set D : ℝ → Mat d := fun s => R * (CFC.sqrt (R⁻¹ * (a s).2 * R⁻¹) - 1) with hDdef
  have hD0 : D t = 0 := by simp only [hDdef]; rw [hN1, CFC.sqrt_one, sub_self, mul_zero]
  have hat : (((a t).1, R * Rᵀ) : Param d) = a t := by rw [hRs, hRR]
  have has : ∀ s ∈ S, (((a t).1 + ((a s).1 - (a t).1), (R + D s) * (R + D s)ᵀ) : Param d) = a s :=
    fun s hs => by
    have e1 : R + D s = R * CFC.sqrt (R⁻¹ * (a s).2 * R⁻¹) := by
      simp only [hDdef]; rw [mul_sub, mul_one]; abel
    have e2 : (R + D s) * (R + D s)ᵀ = (a s).2 := by
      have e3 := sqrt_mul_sqrt (hNp s hs)
      rw [e1, Matrix.transpose_mul, hRs, (posDef_isSymm (sqrt_posDef (hNp s hs))).eq]
      generalize CFC.sqrt (R⁻¹ * (a s).2 * R⁻¹) = Y at e3 ⊢
      calc R * Y * (Y * R) = R * (Y * Y) * R := by simp only [mul_assoc]
        _ = (R * R⁻¹) * (a s).2 * (R⁻¹ * R) := by rw [e3]; simp only [mul_assoc]
        _ = (a s).2 := by
          rw [Matrix.mul_nonsing_inv _ hRd, Matrix.nonsing_inv_mul _ hRd, one_mul, mul_one]
    rw [e2, add_sub_cancel]
  have hu : HasDerivWithinAt (fun s => (a s).1 - (a t).1) m' S t := hm.sub_const _
  have hq : HasDerivWithinAt (fun s => ‖(a s).1 - (a t).1‖ ^ 2 + frobSq (D s)) 0 S t := by
    refine (hu.norm_sq.fun_add (frobSq_zero hD hD0)).congr_deriv ?_
    simp
  have hl : HasDerivWithinAt (fun s => ∫ θ, V θ ∂law (a t)
      - inner ℝ (score V (a t)) ((a s).1 - (a t).1) + ((D s)ᵀ * meanHess V (a t) * R).trace)
      (-inner ℝ (score V (a t)) m' + (((R * ((1 / 2 : ℝ) •
        (R⁻¹ * C' * R⁻¹)))ᵀ * meanHess V (a t) * R).trace)) S t := by
    refine (((hasDerivWithinAt_const t S (score V (a t))).inner ℝ hu).const_sub _).fun_add
      (mat_trace (mat_mul_const R (mat_mul_const (meanHess V (a t)) (mat_transpose hD))))
      |>.congr_deriv ?_
    simp
  have hup := fun s => expected_upper h (a t).1 ((a s).1 - (a t).1) R (D s)
  have hlo := fun s => expected_lower h (a t).1 ((a s).1 - (a t).1) R (D s)
  simp only [hat] at hup hlo
  refine squeeze ((hl.fun_add (hq.const_mul (α / 2))).congr_deriv (by simp))
    ((hl.fun_add (hq.const_mul (β / 2))).congr_deriv (by simp))
    (fun s hs => ?_) (fun s hs => ?_) ?_ ?_
  · have := hlo s; rwa [has s hs] at this
  · have := hup s; rwa [has s hs] at this
  · simp [hD0, frobSq]
  · simp [hD0, frobSq]

open FlowAux in
/-- Energy dissipation: `d/dt Δ(a_t) = -‖grad ℰ(a_t)‖²`. -/
theorem flow_dissipation (h : Normalized V α β) {a : ℝ → Param d} (hf : IsFlow V a) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => objective V (a s)) (-gradNormSq V (a t)) (Set.Ici 0) t := by
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hp : ∀ s ∈ Set.Ici (0 : ℝ), (a s).2.PosDef := fun s hs => hf.posDef s hs
  have h1 := potential_deriv h hp ht (hf.mean t ht) (hf.cov t ht)
  have h2 := logDet_deriv (hf.cov t ht) hp ht
  refine (((h1.fun_add (h2.div_const 2)).add_const c).congr_deriv ?_).congr
    (fun s hs => ?_) ?_
  · have hC := hf.posDef t ht
    have hR := sqrt_posDef hC
    have hRR := sqrt_mul_sqrt hC
    have hRs : (CFC.sqrt (a t).2)ᵀ = CFC.sqrt (a t).2 := (posDef_isSymm hR).eq
    have hHs := (meanHess_isSymm h (a t)).eq
    have hCd := (Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit
    unfold gradNormSq
    set R := CFC.sqrt (a t).2 with hRdef
    set H := meanHess V (a t) with hHdef
    have hRd := (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
    have e1 : R⁻¹ * ((a t).2 - (a t).2 * H * (a t).2) * R⁻¹ = 1 - R * H * R := by
      rw [← hRR]
      simp only [mul_sub, sub_mul, ← mul_assoc, Matrix.nonsing_inv_mul _ hRd, one_mul]
      simp only [mul_assoc, Matrix.mul_nonsing_inv _ hRd, mul_one]
    have e2 : (a t).2⁻¹ * ((a t).2 - (a t).2 * H * (a t).2) = 1 - H * (a t).2 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hCd, one_mul]
    have e3 : (H * (a t).2).trace = (R * H * R).trace := by
      rw [← hRR, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
    have e4 : (1 - R * H * R)ᵀ = 1 - R * H * R := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hRs, hHs,
        mul_assoc]
    rw [e1, e2, frobSq_eq_trace, Matrix.trace_sub, e3, Matrix.transpose_mul, Matrix.transpose_smul,
      e4, hRs]
    set M := R * H * R with hM
    have e5 : (1 / 2 : ℝ) • (1 - M) * R * H * R = (1 / 2 : ℝ) • (M - M * M) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hM]
      simp only [sub_mul, one_mul, mul_assoc]
    have e6 : (1 - M) * (1 - M) = 1 - M - (M - M * M) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul]
    rw [e5, e6]
    simp only [Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    ring
  · rw [hc _ (hp s hs), energy]; ring
  · rw [hc _ (hp t ht), energy]; ring

end FisherRaoGVI
