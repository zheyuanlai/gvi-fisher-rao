module

public import FisherRaoGVI.SampledDescent
public import FisherRaoGVI.HessianVariance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic

/-! # Proposition C.1 and Theorem 5.3: convergence of the Monte Carlo updates -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ}

/-- The two updates (2.9) and (2.11). -/
inductive Update
  | riemannian
  | bregman

/-- One iteration of Algorithm 1 with the batch `ξ`. -/
def sampledStep (u : Update) (e : Estimator) (V : Vec d → ℝ) (τ : ℝ) (a : Param d)
    (ξ : Fin B → Vec d) : Param d :=
  match u with
  | .riemannian => riemStep τ (scoreHat e V a ξ) (hessHat V a ξ) a
  | .bregman => bregStep τ (scoreHat e V a ξ) (hessHat V a ξ) a

/-- The iterates of Algorithm 1, with batch `ξ n` at iteration `n`. -/
def sampledIter (u : Update) (e : Estimator) (V : Vec d → ℝ) (τ : ℝ) (a₀ : Param d)
    (ξ : ℕ → Fin B → Vec d) : ℕ → Param d
  | 0 => a₀
  | n + 1 => sampledStep u e V τ (sampledIter u e V τ a₀ ξ n) (ξ n)

/-- The residual constant of (5.4): `(κ_aff + 1)²` for plain sampling and `(κ_aff - 1)²` for STL. -/
def residual (e : Estimator) (κ : ℝ) : ℝ :=
  match e with
  | .plain => (κ + 1) ^ 2
  | .stl => (κ - 1) ^ 2

namespace StochasticAux

/-! ### Linear algebra helpers -/

theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by simp [act]
theorem act_one (v : Vec d) : act (1 : Mat d) v = v := by simp [act]
theorem act_add (A : Mat d) (v w : Vec d) : act A (v + w) = act A v + act A w := by simp [act]
theorem act_sub (A : Mat d) (v w : Vec d) : act A (v - w) = act A v - act A w := by simp [act]
theorem act_neg (A : Mat d) (v : Vec d) : act A (-v) = -act A v := by simp [act]
theorem act_smul (A : Mat d) (c : ℝ) (v : Vec d) : act A (c • v) = c • act A v := by simp [act]
theorem act_sum (A : Mat d) (f : Fin B → Vec d) : act A (∑ j, f j) = ∑ j, act A (f j) := by
  simp only [act, map_sum]

theorem normalized (h : UniformCurvature V) : ∃ α β, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := h.bounds
  exact ⟨α, β, h.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩

theorem isSymm_of_nonneg {H : Mat d} (h : 0 ≤ H) : H.IsSymm := by
  have := (Matrix.nonneg_iff_posSemidef.1 h).isHermitian.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- Sampled Hessians are positive semidefinite, including for an empty batch. -/
theorem hessHat_nonneg {α β : ℝ} (h : Normalized V α β) (a : Param d) (ξ : Fin B → Vec d) :
    0 ≤ hessHat V a ξ := by
  refine smul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  have h1 : (0 : Mat d) ≤ α • 1 := smul_nonneg h.pos.le zero_le_one
  exact h1.trans (h.bounds _).1

/-! ### Proposition C.1 -/

/-- The orthogonal factor coupling the batches. -/
def orth (S : Mat d) (a : Param d) : Mat d :=
  (CFC.sqrt (S⁻¹ * a.2 * S⁻¹ᵀ))⁻¹ * S⁻¹ * CFC.sqrt a.2

section Coupling
variable {S : Mat d} {b : Vec d} {a : Param d}

theorem sqrt_det (h : a.2.PosDef) : IsUnit (CFC.sqrt a.2).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef h).isUnit

theorem sqrt_mul_orth (hS : IsUnit S.det) (ha : a.2.PosDef) :
    CFC.sqrt (S⁻¹ * a.2 * S⁻¹ᵀ) * orth S a = S⁻¹ * CFC.sqrt a.2 := by
  have h := sqrt_det (a := pullA S 0 a) ((pullA_posDef (b := (0 : Vec d)) hS).2 ha)
  simp only [pullA] at h
  rw [orth]
  generalize CFC.sqrt (S⁻¹ * a.2 * S⁻¹ᵀ) = Q at *
  rw [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h]

theorem orth_mul_transpose (hS : IsUnit S.det) (ha : a.2.PosDef) : orth S a * (orth S a)ᵀ = 1 := by
  have hp := (pullA_posDef (b := (0 : Vec d)) hS).2 ha
  have h := sqrt_det hp
  have h1 := posDef_isSymm (sqrt_posDef hp)
  have h2 := posDef_isSymm (sqrt_posDef ha)
  have h3 := sqrt_mul_sqrt hp
  have h4 := sqrt_mul_sqrt ha
  simp only [pullA] at h h1 h3
  have h5 : (orth S a)ᵀ = CFC.sqrt a.2 * S⁻¹ᵀ * (CFC.sqrt (S⁻¹ * a.2 * S⁻¹ᵀ))⁻¹ := by
    rw [orth, Matrix.transpose_mul, Matrix.transpose_mul, h2.eq,
      Matrix.transpose_nonsing_inv (CFC.sqrt _), h1.eq, ← mul_assoc]
  rw [h5, orth]
  generalize CFC.sqrt (S⁻¹ * a.2 * S⁻¹ᵀ) = Q at *
  calc Q⁻¹ * S⁻¹ * CFC.sqrt a.2 * (CFC.sqrt a.2 * S⁻¹ᵀ * Q⁻¹)
      = Q⁻¹ * (S⁻¹ * (CFC.sqrt a.2 * CFC.sqrt a.2) * S⁻¹ᵀ) * Q⁻¹ := by simp only [mul_assoc]
    _ = Q⁻¹ * (Q * Q) * Q⁻¹ := by rw [h4, h3]
    _ = 1 := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ h, Matrix.mul_nonsing_inv _ h]

theorem measurePreserving_act {O : Mat d} (h : O * Oᵀ = 1) :
    MeasurePreserving (act O) (stdG d) (stdG d) := by
  refine ⟨by unfold act; fun_prop, ?_⟩
  have h1 := law_factor (0 : Vec d) O
  have h2 := law_factor (0 : Vec d) 1
  simp only [zero_add, act_one, Matrix.transpose_one, mul_one] at h1 h2
  rw [h, h2] at h1
  have : (fun z : Vec d => z) = id := rfl
  rw [this, Measure.map_id] at h1
  exact h1.symm

theorem samplePt_pull (hS : IsUnit S.det) (ha : a.2.PosDef) (z : Vec d) :
    b + act S (samplePt (pullA S b a) (act (orth S a) z)) = samplePt a z := by
  simp only [samplePt, pullA, ← act_mul, sqrt_mul_orth hS ha, act_add, act_sub,
    Matrix.mul_nonsing_inv _ hS, Matrix.mul_nonsing_inv_cancel_left _ _ hS, act_one]
  abel

theorem whiten_pull (hS : IsUnit S.det) (ha : a.2.PosDef) (z : Vec d) :
    act (CFC.sqrt (pullA S b a).2)⁻¹ (act (orth S a) z) = act Sᵀ (act (CFC.sqrt a.2)⁻¹ z) := by
  have hp := (pullA_posDef (b := b) hS).2 ha
  have h := sqrt_det hp
  have h' := sqrt_det ha
  have h3 := sqrt_mul_sqrt hp
  have h4 := sqrt_mul_sqrt ha
  have hST : S⁻¹ᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hS, Matrix.transpose_one]
  have hO := sqrt_mul_orth hS ha
  simp only [pullA] at *
  rw [← act_mul, ← act_mul]
  congr 1
  generalize CFC.sqrt (S⁻¹ * a.2 * S⁻¹ᵀ) = Q at *
  generalize CFC.sqrt a.2 = R at *
  have h5 : Q * (Q * (Q⁻¹ * orth S a)) = Q * (Q * (Sᵀ * R⁻¹)) := by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ h, hO, ← mul_assoc Q, h3, ← mul_assoc _ Sᵀ,
      mul_assoc _ _ Sᵀ, hST, mul_one, ← h4]
    simp only [mul_assoc, Matrix.mul_nonsing_inv _ h', mul_one]
  have h6 := congrArg (fun X => Q⁻¹ * (Q⁻¹ * X)) h5
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ h] using h6

theorem scoreTerm_pull (hV : ContDiff ℝ 2 V) (hS : IsUnit S.det) (ha : a.2.PosDef) (e : Estimator)
    (z : Vec d) :
    scoreTerm e (pullV V S b) (pullA S b a) (act (orth S a) z) = act Sᵀ (scoreTerm e V a z) := by
  cases e with
  | plain => simp only [scoreTerm, gradient_pullV hV, samplePt_pull hS ha]
  | stl =>
    simp only [scoreTerm, gradient_pullV hV, samplePt_pull hS ha, whiten_pull hS ha, act_sub]

theorem scoreHat_pull (hV : ContDiff ℝ 2 V) (hS : IsUnit S.det) (ha : a.2.PosDef) (e : Estimator)
    (ξ : Fin B → Vec d) :
    scoreHat e (pullV V S b) (pullA S b a) (fun j => act (orth S a) (ξ j)) =
      act Sᵀ (scoreHat e V a ξ) := by
  simp only [scoreHat, scoreTerm_pull hV hS ha, act_neg, act_smul, act_sum]

theorem hessHat_pull (hV : ContDiff ℝ 2 V) (hS : IsUnit S.det) (ha : a.2.PosDef)
    (ξ : Fin B → Vec d) :
    hessHat (pullV V S b) (pullA S b a) (fun j => act (orth S a) (ξ j)) =
      Sᵀ * hessHat V a ξ * S := by
  simp only [hessHat, hess_pullV hV, samplePt_pull hS ha, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul]

/-- The batch coupling. -/
def couple (S : Mat d) (a : Param d) (ξ : Fin B → Vec d) : Fin B → Vec d :=
  fun j => act (orth S a) (ξ j)

theorem couple_measurePreserving (hS : IsUnit S.det) (ha : a.2.PosDef) :
    MeasurePreserving (couple S a) (batch d B) (batch d B) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_act (orth_mul_transpose hS ha)

end Coupling

end StochasticAux

/-- Proposition C.1: the sampled updates commute with affine maps in distribution. The batches are
coupled by a map `T` preserving their law, which gives equality in law of the two updated
parameters. The initialization is covered by `hess_inv_pull`. -/
theorem sampledStep_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) (b : Vec d)
    {a : Param d} (ha : a.2.PosDef) {τ : ℝ} (hτ : 0 < τ) (u : Update) (e : Estimator) :
    ∃ T : (Fin B → Vec d) → Fin B → Vec d, MeasurePreserving T (batch d B) (batch d B) ∧
      ∀ ξ, sampledStep u e (pullV V S b) τ (pullA S b a) (T ξ) =
        pullA S b (sampledStep u e V τ a ξ) := by
  obtain ⟨α, β, h⟩ := StochasticAux.normalized hV
  refine ⟨StochasticAux.couple S a, StochasticAux.couple_measurePreserving hS ha, fun ξ => ?_⟩
  have h0 := StochasticAux.hessHat_nonneg h a ξ
  have h1 := StochasticAux.scoreHat_pull (b := b) hV.contDiff hS ha e ξ
  have h2 := StochasticAux.hessHat_pull (b := b) hV.contDiff hS ha ξ
  unfold StochasticAux.couple
  cases u with
  | riemannian =>
    simp only [sampledStep]
    rw [h1, h2, riemStep_pull hS ha τ _ (StochasticAux.isSymm_of_nonneg h0)]
  | bregman =>
    simp only [sampledStep]
    rw [h1, h2, bregStep_pull hS ha hτ _ h0]

namespace StochasticAux

/-! ### One step in normalized coordinates -/

theorem inner_act_nonneg {C : Mat d} (hC : C.PosDef) (g : Vec d) : 0 ≤ inner ℝ g (act C g) := by
  have h : (0 : ℝ) • (1 : Mat d) ≤ C := by
    rw [zero_smul]; exact Matrix.nonneg_iff_posSemidef.2 hC.posSemidef
  simpa using (smul_one_le_iff (posDef_isSymm hC)).1 h g

theorem hessVar_nonneg (V : Vec d → ℝ) (a : Param d) : 0 ≤ hessVar V a :=
  integral_nonneg fun _ => frobSq_nonneg _

theorem frobSq_le_one_sub (M : Mat d) : frobSq M ≤ 2 * d + 2 * frobSq (1 - M) := by
  have h1 : frobSq (1 : Mat d) = d := by
    rw [frobSq_eq_trace]; simp
  rw [← h1]
  simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  nlinarith [sq_nonneg (2 * (1 : Mat d) i j - M i j)]

/-- The factor `1 + v_aff` or `v_aff` in the proof of Theorem 5.3. -/
def varFactor (e : Estimator) (v : ℝ) : ℝ :=
  match e with
  | .plain => 1 + v
  | .stl => v

/-- `B 𝖵 + Ψ/4 ≤ (4 + 7 v) ‖grad‖² + (7 d / 2) (1 + v | v)`. -/
theorem variance_bound [NeZero d] (hV : UniformCurvature V) {a : Param d} (ha : a.2.PosDef)
    (hB : 0 < B) (e : Estimator) :
    samplingVar e V B a + hessVar V a / (4 * B) ≤
      ((4 + 7 * vAff V) * gradNormSq V a + 7 * d / 2 * varFactor e (vAff V)) / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 := hessVar_le hV ha
  have h2 := hessVar_le_grad hV ha
  have h3 := frobSq_le_one_sub (CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
  have h4 := inner_act_nonneg ha (score V a)
  have h5 : gradNormSq V a = inner ℝ (score V a) (act a.2 (score V a)) +
    frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) / 2 := rfl
  have h6 := frobSq_nonneg (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
  have hd : (0 : ℝ) ≤ d := by positivity
  rw [le_div_iff₀ hB', add_mul, show hessVar V a / (4 * B) * B = hessVar V a / 4 by field_simp]
  cases e with
  | plain =>
    have h := samplingVar_plain_le (B := B) hV ha hB
    rw [inv_mul_eq_div, le_div_iff₀ hB'] at h
    simp only [varFactor]
    linarith
  | stl =>
    have h := samplingVar_stl_le (B := B) hV ha hB
    rw [inv_mul_eq_div, le_div_iff₀ hB'] at h
    simp only [varFactor]
    linarith

theorem uniform_of_normalized {α β : ℝ} (h : Normalized V α β) : UniformCurvature V :=
  ⟨h.contDiff, α, β, h.pos, h.le, fun θ => by simpa using h.bounds θ⟩

/-- The covariance band `(2β)⁻¹ ≼ C ≼ α⁻¹`. -/
def Band (α β : ℝ) (a : Param d) : Prop :=
  a.2.PosDef ∧ (2 * β)⁻¹ • (1 : Mat d) ≤ a.2 ∧ a.2 ≤ α⁻¹ • (1 : Mat d)

theorem band_step {α β τ : ℝ} (h : Normalized V α β) (hB : 0 < B) (hτ : 0 < τ)
    (hτ' : τ ≤ (β / α)⁻¹) {a : Param d} (ha : Band α β a) (u : Update) (e : Estimator)
    (ξ : Fin B → Vec d) : Band α β (sampledStep u e V τ a ξ) := by
  obtain ⟨h0, h1, h2⟩ := ha
  have hb : CurvatureBounds V 1 α β := fun θ => by simpa using h.bounds θ
  have hH := hessHat_bounds hb hB a ξ
  rw [inv_one] at hH
  have hH0 := hessHat_nonneg h a ξ
  have hβ : 0 < β := h.pos.trans_le h.le
  rw [div_eq_mul_inv] at hτ'
  cases u with
  | riemannian =>
    exact ⟨riemStep_posDef h0 (isSymm_of_nonneg hH0),
      riemStep_ge h.pos h0 h1 h2 hH h.le hτ hτ', riemStep_le h.pos h0 h2 le_rfl hH hτ hτ' h.le⟩
  | bregman =>
    refine ⟨(bregStep_inv h0 hH0 hτ).1, bregStep_ge (by positivity) h0 h1 hH0 (hH.2.trans ?_) hτ,
      bregStep_le h.pos h0 h2 le_rfl hH.1 hτ⟩
    have : (0 : Mat d) ≤ β • 1 := smul_nonneg hβ.le zero_le_one
    rw [two_mul, add_smul]
    exact le_add_of_nonneg_left this

theorem gap_nonneg {opt a : Param d} (ho : IsOptimal V opt) (ha : a.2.PosDef) :
    0 ≤ gap V opt a := sub_nonneg.2 (ho.le a ha)

/-- The scalar computation closing one step. -/
theorem scalar_step {κ v g Δ D B' w d' : ℝ} (hκ : 1 ≤ κ) (hB : 4 * κ ≤ B') (hv : v ≤ κ / 4)
    (hg : 0 ≤ g) (hdom : κ⁻¹ * Δ ≤ g)
    (hD : D ≤ Δ - 3 * (8 * κ)⁻¹ / 4 * g + κ * (8 * κ)⁻¹ ^ 2 * (((4 + 7 * v) * g + 7 * d' / 2 * w) / B')) :
    D ≤ (1 - 1 / (16 * κ ^ 2)) * Δ + 7 * d' * w / (128 * κ * B') := by
  have hκ0 : 0 < κ := by linarith
  have hB0 : 0 < B' := by linarith
  have h1 : κ * (8 * κ)⁻¹ ^ 2 * (((4 + 7 * v) * g + 7 * d' / 2 * w) / B') =
      (4 + 7 * v) / (64 * κ * B') * g + 7 * d' * w / (128 * κ * B') := by
    field_simp; ring
  have h2 : (4 + 7 * v) / (64 * κ * B') ≤ 1 / (32 * κ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hg
  have h4 : 1 / (16 * κ ^ 2) * Δ ≤ 1 / (16 * κ) * g := by
    calc _ = 1 / (16 * κ) * (κ⁻¹ * Δ) := by field_simp
      _ ≤ _ := by gcongr
  have h5 : 3 * (8 * κ)⁻¹ / 4 * g - 1 / (32 * κ) * g = 1 / (16 * κ) * g := by
    field_simp; ring
  rw [h1] at hD
  linarith

theorem vAff_le [NeZero d] (hV : UniformCurvature V) : vAff V ≤ kappaAff V / 4 := by
  have := one_le_kappaAff hV
  rw [vAff, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem one_step_normalized [NeZero d] {α β : ℝ} (h : Normalized V α β) (hκ : kappaAff V = β / α)
    {opt : Param d} (ho : IsOptimal V opt) (hB : 4 * kappaAff V ≤ B) {a : Param d}
    (ha : Band α β a) (u : Update) (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d =>
        gap V opt (sampledStep u e V (8 * kappaAff V)⁻¹ a ξ)) (batch d B) ∧
      ∫ ξ : Fin B → Vec d, gap V opt (sampledStep u e V (8 * kappaAff V)⁻¹ a ξ) ∂batch d B ≤
        (1 - 1 / (16 * kappaAff V ^ 2)) * gap V opt a +
          7 * d * varFactor e (vAff V) / (128 * kappaAff V * B) := by
  have hV := uniform_of_normalized h
  have hκ1 := one_le_kappaAff hV
  have hv := vAff_le hV
  have hB0 : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  obtain ⟨h0, h1, h2⟩ := ha
  have hβ : 0 < β := h.pos.trans_le h.le
  have hdom := gradient_domination h ho (l := (2 * β)⁻¹) (by positivity) le_rfl h1 h2
  rw [inv_inv, show (2 * β)⁻¹ * (α + α) = (β / α)⁻¹ by have := h.pos; field_simp; ring,
    ← hκ] at hdom
  have hvar := variance_bound (B := B) hV h0 hB0 e
  have hΨ : 0 ≤ hessVar V a / (4 * B) := div_nonneg (hessVar_nonneg V a) (by positivity)
  have hg1 := inner_act_nonneg h0 (score V a)
  have hg2 := frobSq_nonneg (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)
  have hg : gradNormSq V a = inner ℝ (score V a) (act a.2 (score V a)) +
    frobSq (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2) / 2 := rfl
  have hτ : 0 < (8 * kappaAff V)⁻¹ := by positivity
  have hτ' : (8 * kappaAff V)⁻¹ ≤ (β / α)⁻¹ := by
    rw [← hκ]; exact inv_anti₀ (by linarith) (by linarith)
  have hκτ : kappaAff V * (8 * kappaAff V)⁻¹ = 1 / 8 := by field_simp
  have hc : 0 ≤ kappaAff V * (8 * kappaAff V)⁻¹ ^ 2 := by positivity
  have hmono := mul_le_mul_of_nonneg_left hvar hc
  have hmono' := mul_nonneg hc hΨ
  cases u with
  | riemannian =>
    obtain ⟨hi, hle⟩ := sampled_riem_descent h opt h0 h2 hτ hτ' hB0 e
    refine ⟨hi, scalar_step hκ1 hB hv (by rw [hg]; positivity) hdom (hle.trans ?_)⟩
    rw [← hκ, hκτ]
    have : 0 ≤ (8 * kappaAff V)⁻¹ * gradNormSq V a := mul_nonneg hτ.le (by rw [hg]; positivity)
    linarith
  | bregman =>
    obtain ⟨hi, hle⟩ := sampled_breg_descent h opt h0 h2 hτ hτ' hB0 e
    refine ⟨hi, scalar_step hκ1 hB hv (by rw [hg]; positivity) hdom (hle.trans ?_)⟩
    rw [← hκ, hκτ, hg] at *
    have := mul_nonneg hτ.le hg1
    linarith

/-! ### Continuity of the iteration -/

section Cont

variable {X : Type*} [TopologicalSpace X]

section
open scoped Matrix.Norms.L2Operator
theorem continuous_sqrt {f : X → Mat d} (hf : Continuous f) (h : ∀ x, (f x).PosDef) :
    Continuous fun x => CFC.sqrt (f x) :=
  CFC.continuousOn_sqrt.comp_continuous hf fun x => Matrix.nonneg_iff_posSemidef.2 (h x).posSemidef

theorem continuous_exp {f : X → Mat d} (hf : Continuous f) :
    Continuous fun x => NormedSpace.exp (f x) := by
  let : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  exact NormedSpace.exp_continuous.comp hf
end

theorem continuous_inv {f : X → Mat d} (hf : Continuous f) (h : ∀ x, (f x).PosDef) :
    Continuous fun x => (f x)⁻¹ := by
  have : (fun x => (f x)⁻¹) = fun x => ((f x).det)⁻¹ • (f x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [this]
  exact (hf.matrix_det.inv₀ fun x => (h x).det_pos.ne').smul hf.matrix_adjugate

theorem continuous_act {f : X → Mat d} {g : X → Vec d} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => act (f x) (g x) := by
  have : (fun x => act (f x) (g x)) = fun x => WithLp.toLp 2 (f x *ᵥ (g x).ofLp) := by
    funext x; ext i; simp [act]
  rw [this]
  exact (PiLp.continuous_toLp 2 _).comp (hf.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hg))

theorem continuous_hess (hV : ContDiff ℝ 2 V) : Continuous (hess V) := by
  have h1 : Continuous fun θ => fderiv ℝ (fderiv ℝ V) θ :=
    (hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  refine continuous_matrix fun i j => ?_
  simp only [hess, Matrix.of_apply]
  fun_prop

theorem continuous_gradient (hV : ContDiff ℝ 2 V) : Continuous (gradient V) :=
  (InnerProductSpace.toDual ℝ (Vec d)).symm.continuous.comp (hV.continuous_fderiv (by norm_num))

variable {a : X → Param d} {ξ : X → Fin B → Vec d}

theorem continuous_samplePt (ha : Continuous a) (hp : ∀ x, (a x).2.PosDef) {z : X → Vec d}
    (hz : Continuous z) : Continuous fun x => samplePt (a x) (z x) :=
  ha.fst.add (continuous_act (continuous_sqrt ha.snd hp) hz)

theorem continuous_step (hV : ContDiff ℝ 2 V)
    (hH : ∀ (a : Param d) (ξ : Fin B → Vec d), 0 ≤ hessHat V a ξ)
    {τ : ℝ} (hτ : 0 < τ) (u : Update) (e : Estimator)
    (ha : Continuous a) (hp : ∀ x, (a x).2.PosDef) (hξ : Continuous ξ) :
    Continuous fun x => sampledStep u e V τ (a x) (ξ x) := by
  have hR := continuous_sqrt ha.snd hp
  have hS (j) := continuous_samplePt ha hp ((continuous_apply j).comp hξ)
  have hH' : Continuous fun x => hessHat V (a x) (ξ x) :=
    (continuous_finsetSum _ fun j _ => (continuous_hess hV).comp (hS j)).const_smul (B : ℝ)⁻¹
  have hg : Continuous fun x => scoreHat e V (a x) (ξ x) := by
    refine ((continuous_finsetSum _ fun j _ => ?_).const_smul (B : ℝ)⁻¹).neg
    cases e with
    | plain => exact (continuous_gradient hV).comp (hS j)
    | stl =>
      exact ((continuous_gradient hV).comp (hS j)).sub
        (continuous_act (continuous_inv hR fun x => sqrt_posDef (hp x))
          ((continuous_apply j).comp hξ))
  have hm : Continuous fun x => (a x).1 + τ • act (a x).2 (scoreHat e V (a x) (ξ x)) :=
    ha.fst.add ((continuous_act ha.snd hg).const_smul τ)
  cases u with
  | riemannian =>
    refine hm.prodMk ((hR.matrix_mul (continuous_exp ?_)).matrix_mul hR)
    exact (continuous_const.sub ((hR.matrix_mul hH').matrix_mul hR)).const_smul τ
  | bregman =>
    refine hm.prodMk (Continuous.const_smul (continuous_inv ?_ fun x => ?_) (1 + τ))
    · exact (continuous_inv ha.snd hp).add (hH'.const_smul τ)
    · exact (hp x).inv.add_posSemidef ((Matrix.nonneg_iff_posSemidef.1 (hH _ _)).smul hτ.le)

end Cont

/-- The gap is measurable along a continuous family of parameters. -/
theorem gap_measurable (hV : UniformCurvature V) (opt : Param d) {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {a : X → Param d}
    (ha : Continuous a) (hp : ∀ x, (a x).2.PosDef) :
    StronglyMeasurable fun x => gap V opt (a x) := by
  obtain ⟨α, β, h⟩ := normalized hV
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hS : Continuous fun x => CFC.sqrt (a x).2 := continuous_sqrt ha.snd hp
  have he : ∀ x, ∫ θ, V θ ∂law (a x) =
      ∫ z, V ((a x).1 + act (CFC.sqrt (a x).2) z) ∂stdG d := by
    intro x
    have e : CFC.sqrt (a x).2 * (CFC.sqrt (a x).2)ᵀ = (a x).2 := by
      rw [(posDef_isSymm (sqrt_posDef (hp x))).eq, sqrt_mul_sqrt (hp x)]
    have e' : law (a x) = law ((a x).1, CFC.sqrt (a x).2 * (CFC.sqrt (a x).2)ᵀ) := by rw [e]
    rw [e', law_factor]
    exact integral_map (by exact (continuous_const.add
      (continuous_act continuous_const continuous_id)).aemeasurable)
      h.contDiff.continuous.aestronglyMeasurable
  simp only [gap, hc _ (hp _), energy, he]
  refine ((StronglyMeasurable.sub ?_ ?_).add stronglyMeasurable_const).sub stronglyMeasurable_const
  · refine StronglyMeasurable.integral_prod_right
      (f := fun x z => V ((a x).1 + act (CFC.sqrt (a x).2) z)) ?_
    exact (h.contDiff.continuous.comp ((ha.fst.comp continuous_fst).add
      (continuous_act (hS.comp continuous_fst) continuous_snd))).stronglyMeasurable
  · exact ((ha.snd.matrix_det.measurable.log).div_const 2).stronglyMeasurable

/-! ### Transfer of one step to general coordinates -/

theorem smul_mono_left {A : Mat d} (hA : 0 ≤ A) {x y : ℝ} (h : x ≤ y) : x • A ≤ y • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.1 hA).smul (sub_nonneg.2 h)

theorem inv_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d))⁻¹ = c⁻¹ • (1 : Mat d) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_mul, one_smul]

/-- The inverse-Hessian initialization lies in the band. -/
theorem band_init (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) {α β : ℝ}
    (h : Normalized (pullV V S 0) α β) (x : Vec d) :
    Band α β (pullA S 0 (x, (hess V x)⁻¹)) := by
  have hβ := h.pos.trans_le h.le
  have e : (pullA S 0 (x, (hess V x)⁻¹)).2 = (hess (pullV V S 0) (act S⁻¹ (x - 0)))⁻¹ := by
    rw [← hess_inv_pull hS hV.contDiff]; rfl
  obtain ⟨h1, h2⟩ := h.bounds (act S⁻¹ (x - 0))
  have hp (c : ℝ) (hc : 0 < c) : (c • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul hc
  have hM : (hess (pullV V S 0) (act S⁻¹ (x - 0))).PosDef := by
    have := (hp α h.pos).add_posSemidef (Matrix.le_iff.1 h1)
    rwa [add_sub_cancel] at this
  rw [Band, e]
  refine ⟨hM.inv, ?_, ?_⟩
  · refine (smul_mono_left zero_le_one (inv_anti₀ hβ (by linarith))).trans ?_
    rw [← inv_smul_one hβ]
    exact inv_anti hM h2
  · rw [← inv_smul_one h.pos]
    exact inv_anti (hp α h.pos) h1

theorem band_step_pull (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) {α β τ : ℝ}
    (h : Normalized (pullV V S 0) α β) (hB : 0 < B) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹)
    {a : Param d} (ha : Band α β (pullA S 0 a)) (u : Update) (e : Estimator)
    (ξ : Fin B → Vec d) : Band α β (pullA S 0 (sampledStep u e V τ a ξ)) := by
  obtain ⟨T, -, hT⟩ := sampledStep_pull (B := B) hV hS 0 ((pullA_posDef hS).1 ha.1) hτ u e
  rw [← hT ξ]
  exact band_step h hB hτ hτ' ha u e _

theorem one_step [NeZero d] (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) {α β : ℝ}
    (h : Normalized (pullV V S 0) α β) (hκ : β / α = kappaAff V)
    {opt : Param d} (ho : IsOptimal V opt) (hB : 4 * kappaAff V ≤ B) {a : Param d}
    (ha : Band α β (pullA S 0 a)) (u : Update) (e : Estimator) :
    Integrable (fun ξ : Fin B → Vec d =>
        gap V opt (sampledStep u e V (8 * kappaAff V)⁻¹ a ξ)) (batch d B) ∧
      ∫ ξ : Fin B → Vec d, gap V opt (sampledStep u e V (8 * kappaAff V)⁻¹ a ξ) ∂batch d B ≤
        (1 - 1 / (16 * kappaAff V ^ 2)) * gap V opt a +
          7 * d * varFactor e (vAff V) / (128 * kappaAff V * B) := by
  have hκ1 := one_le_kappaAff hV
  have hB0 : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  have hτ : 0 < (8 * kappaAff V)⁻¹ := by positivity
  have hτ' : (8 * kappaAff V)⁻¹ ≤ (β / α)⁻¹ := by
    rw [hκ]; exact inv_anti₀ (by linarith) (by linarith)
  have hk : kappaAff (pullV V S 0) = kappaAff V := kappaAff_pull hV hS 0
  have hp := (pullA_posDef hS).1 ha.1
  have H := one_step_normalized (B := B) h (hk.trans hκ.symm)
    (isOptimal_pull (b := 0) hS hV.contDiff ho) (by rwa [hk]) ha u e
  rw [vAff, hk, gap_pull hS hV.contDiff ho.posDef hp] at H
  obtain ⟨T, hTm, hT⟩ := sampledStep_pull (B := B) hV hS 0 hp hτ u e
  have e1 : (fun ξ : Fin B → Vec d => gap V opt (sampledStep u e V (8 * kappaAff V)⁻¹ a ξ)) =
      fun ξ => gap (pullV V S 0) (pullA S 0 opt)
        (sampledStep u e (pullV V S 0) (8 * kappaAff V)⁻¹ (pullA S 0 a) (T ξ)) := by
    funext ξ
    rw [hT ξ, gap_pull hS hV.contDiff ho.posDef
      ((pullA_posDef hS).1 (band_step_pull hV hS h hB0 hτ hτ' ha u e ξ).1)]
  have hi := H.1
  rw [← hTm.map_eq] at hi
  have e2 := integral_map hTm.measurable.aemeasurable hi.aestronglyMeasurable
  rw [hTm.map_eq] at e2
  rw [e1]
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hTm.measurable.aemeasurable).1 hi, ?_⟩
  rw [← e2]
  exact H.2

/-! ### Iteration -/

/-- The `n`-th iterate only depends on the first `n` batches. -/
theorem sampledIter_congr (u : Update) (e : Estimator) (τ : ℝ) (a₀ : Param d)
    {x y : ℕ → Fin B → Vec d} {n : ℕ} (h : ∀ k < n, x k = y k) :
    sampledIter u e V τ a₀ x n = sampledIter u e V τ a₀ y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sampledIter, sampledIter, ih fun k hk => h k (by omega), h n (by omega)]

theorem iter_band (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det) {α β τ : ℝ}
    (h : Normalized (pullV V S 0) α β) (hB : 0 < B) (hτ : 0 < τ) (hτ' : τ ≤ (β / α)⁻¹)
    {a₀ : Param d} (ha : Band α β (pullA S 0 a₀)) (u : Update) (e : Estimator)
    (x : ℕ → Fin B → Vec d) (n : ℕ) : Band α β (pullA S 0 (sampledIter u e V τ a₀ x n)) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact band_step_pull hV hS h hB hτ hτ' ih u e _

theorem iter_continuous (hV : UniformCurvature V) {τ : ℝ} (hτ : 0 < τ) {a₀ : Param d}
    (u : Update) (e : Estimator) {n : ℕ}
    (hp : ∀ (x : ℕ → Fin B → Vec d) n, (sampledIter u e V τ a₀ x n).2.PosDef) :
    Continuous fun x : ℕ → Fin B → Vec d => sampledIter u e V τ a₀ x n := by
  obtain ⟨α, β, h⟩ := normalized hV
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_step hV.contDiff (hessHat_nonneg h) hτ u e ih (hp · n) (continuous_apply n)

theorem isProb_batch : IsProbabilityMeasure (batch d B) := by unfold batch; infer_instance

/-- One step of the recursion for the expected gap: integrate out the fresh batch. -/
theorem expected_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin B → Vec d} (hm : ∀ n, Measurable (ξ n))
    (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ) (hV : UniformCurvature V)
    {opt : Param d} (ho : IsOptimal V opt) (u : Update) (e : Estimator) {τ q r : ℝ} (hτ : 0 < τ)
    {a₀ : Param d} (hp : ∀ (x : ℕ → Fin B → Vec d) n, (sampledIter u e V τ a₀ x n).2.PosDef)
    (hstep : ∀ (x : ℕ → Fin B → Vec d) n,
      Integrable (fun y => gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ x n) y))
        (batch d B) ∧
      ∫ y, gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ x n) y) ∂batch d B ≤
        q * gap V opt (sampledIter u e V τ a₀ x n) + r)
    {n : ℕ} (hi : Integrable (fun ω => gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) n)) μ) :
    Integrable (fun ω => gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) (n + 1))) μ ∧
      ∫ ω, gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) (n + 1)) ∂μ ≤
        q * ∫ ω, gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) n) ∂μ + r := by
  have := isProb_batch (d := d) (B := B)
  obtain ⟨α, β, h⟩ := normalized hV
  -- the past, padded by zeros
  set P : Ω → ℕ → Fin B → Vec d := fun ω k => if k < n then ξ k ω else 0 with hP
  have hPm : Measurable P := measurable_pi_iff.2 fun k => by
    by_cases hk : k < n
    · simpa [hP, hk] using hm k
    · simp [hP, hk]
  have hPξ : ∀ ω, sampledIter u e V τ a₀ (P ω) n = sampledIter u e V τ a₀ (fun k => ξ k ω) n :=
    fun ω => sampledIter_congr u e τ a₀ fun k hk => by simp [hP, hk]
  have hPi : IndepFun P (ξ n) μ := by
    have h1 := hind.indepFun_finset (Finset.range n) {n} (by simp) hm
    refine h1.comp (φ := fun y k => if hk : k ∈ Finset.range n then y ⟨k, hk⟩ else 0)
      (ψ := fun y => y ⟨n, Finset.mem_singleton_self n⟩) ?_ (measurable_pi_apply _) |>.congr ?_ ?_
    · refine measurable_pi_iff.2 fun k => ?_
      by_cases hk : k ∈ Finset.range n
      · simpa [hk] using measurable_pi_apply _
      · simp [hk]
    · refine Filter.Eventually.of_forall fun ω => ?_
      funext k
      simp [hP]
    · exact Filter.Eventually.of_forall fun ω => rfl
  have hlaw := hPi.map_prod_eq_prod_map_map hPm.aemeasurable (hm n).aemeasurable
  rw [hξ n] at hlaw
  have := Measure.isProbabilityMeasure_map (μ := μ) hPm.aemeasurable
  set ν := μ.map P with hν
  have hAc : Continuous fun x : ℕ → Fin B → Vec d => sampledIter u e V τ a₀ x n :=
    iter_continuous hV hτ u e hp
  -- the two integrands
  have hG := gap_measurable hV opt hAc fun x => hp x n
  have hF : StronglyMeasurable fun p : (ℕ → Fin B → Vec d) × (Fin B → Vec d) =>
      gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ p.1 n) p.2) := by
    refine gap_measurable hV opt (continuous_step hV.contDiff (hessHat_nonneg h) hτ u e
      (hAc.comp continuous_fst) (fun p => hp p.1 n) continuous_snd) fun p => ?_
    have := hp (Function.update p.1 n p.2) (n + 1)
    rwa [sampledIter, sampledIter_congr u e τ a₀ (y := p.1)
      fun k hk => Function.update_of_ne hk.ne _ _, Function.update_self] at this
  have hF0 : ∀ (x : ℕ → Fin B → Vec d) (y : Fin B → Vec d),
      0 ≤ gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ x n) y) := by
    intro x y
    refine gap_nonneg ho ?_
    have := hp (Function.update x n y) (n + 1)
    rwa [sampledIter, sampledIter_congr u e τ a₀ (y := x)
      fun k hk => Function.update_of_ne hk.ne _ _, Function.update_self] at this
  have hGi : Integrable (fun x => gap V opt (sampledIter u e V τ a₀ x n)) ν := by
    rw [hν, integrable_map_measure hG.aestronglyMeasurable hPm.aemeasurable]
    simpa only [Function.comp_def, hPξ] using hi
  have hGe : ∫ x, gap V opt (sampledIter u e V τ a₀ x n) ∂ν =
      ∫ ω, gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) n) ∂μ := by
    rw [hν, integral_map hPm.aemeasurable hG.aestronglyMeasurable]
    simp only [hPξ]
  have hdom : Integrable (fun x => q * gap V opt (sampledIter u e V τ a₀ x n) + r) ν :=
    (hGi.const_mul q).add (integrable_const r)
  have hFi : Integrable (fun p : (ℕ → Fin B → Vec d) × (Fin B → Vec d) =>
      gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ p.1 n) p.2)) (ν.prod (batch d B)) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun x => (hstep x n).1, ?_⟩
    refine hdom.mono' hF.norm.integral_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (hF0 _ _)]
    exact (hstep x n).2
  have hcomp : (fun ω => gap V opt (sampledIter u e V τ a₀ (fun k => ξ k ω) (n + 1))) =
      (fun p : (ℕ → Fin B → Vec d) × (Fin B → Vec d) =>
        gap V opt (sampledStep u e V τ (sampledIter u e V τ a₀ p.1 n) p.2)) ∘
        fun ω => (P ω, ξ n ω) := by
    funext ω
    simp only [Function.comp, hPξ, sampledIter]
  have hpm : AEMeasurable (fun ω => (P ω, ξ n ω)) μ := (hPm.prodMk (hm n)).aemeasurable
  rw [hcomp]
  constructor
  · rw [← integrable_map_measure hF.aestronglyMeasurable hpm, hlaw]
    exact hFi
  · have := integral_map hpm hF.aestronglyMeasurable
    simp only [Function.comp_def]
    rw [← this, hlaw, integral_prod _ hFi, ← hGe, ← integral_const_mul]
    calc _ ≤ ∫ x, (q * gap V opt (sampledIter u e V τ a₀ x n) + r) ∂ν :=
          integral_mono hFi.integral_prod_left hdom fun x => (hstep x n).2
      _ = _ := by
        rw [integral_add (hGi.const_mul q) (integrable_const r)]; simp

/-- `16 κ² r` is the residual of (5.4). -/
theorem residual_eq {κ D B' : ℝ} (hκ : 0 < κ) (hB : 0 < B') (e : Estimator) :
    (1 - 1 / (16 * κ ^ 2)) * (7 * D / (32 * B') * residual e κ) +
      7 * D * varFactor e ((κ - 1) ^ 2 / (4 * κ)) / (128 * κ * B') =
      7 * D / (32 * B') * residual e κ := by
  cases e <;> simp only [residual, varFactor] <;> field_simp <;> ring

theorem pow_le_exp {c : ℝ} (hc : c ≤ 1) (n : ℕ) : (1 - c) ^ n ≤ Real.exp (-n * c) := by
  calc (1 - c) ^ n ≤ Real.exp (-c) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) n
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

end StochasticAux

section Convergence

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → Fin B → Vec d}

/-- Theorem 5.3, (5.4). -/
theorem stochastic_convergence (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (hB : 4 * kappaAff V ≤ B) (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B)
    (hind : iIndepFun ξ μ) (u : Update) (e : Estimator) (m₀ : Vec d) (n : ℕ) :
    Integrable (fun ω => gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹)
        (fun k => ξ k ω) n)) μ ∧
      ∫ ω, gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹)
        (fun k => ξ k ω) n) ∂μ ≤
        Real.exp (-n / (16 * kappaAff V ^ 2)) * gap V opt (m₀, (hess V m₀)⁻¹)
          + 7 * d / (32 * B) * residual e (kappaAff V) := by
  have hκ1 := one_le_kappaAff hV
  have hBr : (0 : ℝ) < B := by linarith
  have hB0 : 0 < B := by exact_mod_cast hBr
  obtain ⟨Q, hQ, hκ'⟩ := exists_kappaAff hV
  have hS : IsUnit (CFC.sqrt Q).det := (sqrt_posDef hQ).det_pos.ne'.isUnit
  have h := normalized_pull hV hQ 0
  have hτ : 0 < (8 * kappaAff V)⁻¹ := by positivity
  have hτ' : (8 * kappaAff V)⁻¹ ≤ (betaRel V Q / alphaRel V Q)⁻¹ := by
    rw [← kappaRel, hκ']; exact inv_anti₀ (by linarith) (by linarith)
  have hinit := StochasticAux.band_init hV hS h m₀
  have hband := StochasticAux.iter_band (B := B) hV hS h hB0 hτ hτ' hinit u e
  have hp := fun x n => (pullA_posDef hS).1 (hband x n).1
  have hstep := fun x n => StochasticAux.one_step (B := B) hV hS h hκ' ho hB (hband x n) u e
  have hc : 1 / (16 * kappaAff V ^ 2) ≤ 1 := by
    rw [div_le_one₀ (by positivity)]; nlinarith
  have hΔ := StochasticAux.gap_nonneg ho ((pullA_posDef hS).1 hinit.1)
  suffices H : Integrable (fun ω => gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹
      (m₀, (hess V m₀)⁻¹) (fun k => ξ k ω) n)) μ ∧
      ∫ ω, gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹)
        (fun k => ξ k ω) n) ∂μ ≤
        (1 - 1 / (16 * kappaAff V ^ 2)) ^ n * gap V opt (m₀, (hess V m₀)⁻¹)
          + 7 * d / (32 * B) * residual e (kappaAff V) by
    refine ⟨H.1, H.2.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (StochasticAux.pow_le_exp hc n) hΔ
    rw [mul_one_div] at this
    linarith
  induction n with
  | zero =>
    refine ⟨by simp only [sampledIter]; exact integrable_const _, ?_⟩
    have : 0 ≤ residual e (kappaAff V) := by cases e <;> simp only [residual] <;> positivity
    have : 0 ≤ 7 * d / (32 * B) * residual e (kappaAff V) := by positivity
    simp only [sampledIter, integral_const, probReal_univ, one_smul, pow_zero, one_mul]
    linarith
  | succ n ih =>
    obtain ⟨h1, h2⟩ := StochasticAux.expected_step hm hξ hind hV ho u e hτ hp hstep ih.1
    refine ⟨h1, h2.trans ?_⟩
    have h3 := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.2 hc)
    have h4 := StochasticAux.residual_eq (D := d) (by linarith : 0 < kappaAff V) hBr e
    rw [← vAff] at h4
    rw [pow_succ' _ n]
    linarith

/-- Theorem 5.3, the prescribed batch size and iteration count. -/
theorem stochastic_complexity (hV : UniformCurvature V) {opt : Param d} (ho : IsOptimal V opt)
    (m₀ : Vec d) {ε : ℝ} (hε : 0 < ε) (hε' : ε < gap V opt (m₀, (hess V m₀)⁻¹))
    (hB : B = ⌈4 * kappaAff V * (1 + kappaAff V * d / (2 * ε))⌉₊) {N : ℕ}
    (hN : N = ⌈16 * kappaAff V ^ 2 *
      Real.log (2 * gap V opt (m₀, (hess V m₀)⁻¹) / ε)⌉₊)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B)
    (hind : iIndepFun ξ μ) (u : Update) (e : Estimator) :
    ∫ ω, gap V opt (sampledIter u e V (8 * kappaAff V)⁻¹ (m₀, (hess V m₀)⁻¹)
        (fun k => ξ k ω) N) ∂μ ≤ ε ∧
      (1 + N * B : ℝ) ≤ 100 * ((kappaAff V ^ 3 + kappaAff V ^ 4 * d / ε) *
        Real.log (2 * gap V opt (m₀, (hess V m₀)⁻¹) / ε)) := by
  have hκ := one_le_kappaAff hV
  set κ := kappaAff V with hκd
  set Δ := gap V opt (m₀, (hess V m₀)⁻¹) with hΔ
  have hΔ0 : 0 < Δ := hε.trans hε'
  have hκ0 : 0 < κ := by linarith
  have hd : (0 : ℝ) ≤ d := by positivity
  have hx : 0 ≤ κ * d / ε := by positivity
  have hBl : 4 * κ * (1 + κ * d / (2 * ε)) ≤ B := by rw [hB]; exact Nat.le_ceil _
  have hBu : (B : ℝ) < 4 * κ * (1 + κ * d / (2 * ε)) + 1 := by
    rw [hB]; exact Nat.ceil_lt_add_one (by positivity)
  have hBe : 4 * κ * (1 + κ * d / (2 * ε)) = 4 * κ + 2 * κ * (κ * d / ε) := by field_simp; ring
  rw [hBe] at hBl hBu
  have hB4 : 4 * κ ≤ B := by nlinarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hL2 : Real.log 2 ≤ Real.log (2 * Δ / ε) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hε]; linarith
  have hl2 := Real.log_two_gt_d9
  set L := Real.log (2 * Δ / ε) with hL
  have hL0 : 0 < L := by linarith
  have hNl : 16 * κ ^ 2 * L ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hNu : (N : ℝ) < 16 * κ ^ 2 * L + 1 := by
    rw [hN]; exact Nat.ceil_lt_add_one (by positivity)
  constructor
  · refine (stochastic_convergence hV ho hB4 hm hξ hind u e m₀ N).2.trans ?_
    have h1 : Real.exp (-N / (16 * κ ^ 2)) * Δ ≤ ε / 2 := by
      have : Real.exp (-N / (16 * κ ^ 2)) ≤ Real.exp (-L) := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc _ ≤ Real.exp (-L) * Δ := by gcongr
        _ = ε / 2 := by
          rw [Real.exp_neg, hL, Real.exp_log (by positivity)]
          field_simp
    have h2 : residual e κ ≤ 4 * κ ^ 2 := by
      cases e <;> simp only [residual] <;> nlinarith
    have h3 : 7 * d / (32 * B) * residual e κ ≤ ε / 2 := by
      calc 7 * d / (32 * B) * residual e κ ≤ 7 * d / (32 * B) * (4 * κ ^ 2) := by gcongr
        _ = 7 * κ ^ 2 * d / (8 * B) := by field_simp; ring
        _ ≤ ε / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : κ ^ 2 * d = κ * (κ * d / ε) * ε := by field_simp
          have h4 : 2 * κ * (κ * d / ε) ≤ B := by linarith
          nlinarith [mul_le_mul_of_nonneg_right h4 hε.le]
    linarith
  · have hy : κ ^ 4 * d / ε = κ ^ 3 * (κ * d / ε) := by ring
    rw [hy]
    generalize κ * d / ε = x at *
    have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
    have hκ3 : κ ^ 2 ≤ κ ^ 3 := by nlinarith
    have hL1 : 1 ≤ 1.5 * L := by linarith
    have h1 : 1 ≤ 1.5 * (κ ^ 2 * L) := by nlinarith
    have h2 : (N : ℝ) ≤ 17.5 * (κ ^ 2 * L) := by linarith
    have h3 : (B : ℝ) ≤ 5 * κ + 2 * κ * x := by linarith
    have h4 : (N * B : ℝ) ≤ 17.5 * (κ ^ 2 * L) * (5 * κ + 2 * κ * x) := by gcongr
    have h5 : κ ^ 2 * L ≤ κ ^ 3 * L := by gcongr
    have h6 : 0 ≤ κ ^ 3 * x * L := by positivity
    nlinarith

end Convergence

end FisherRaoGVI
