module

public import FisherRaoGVI.Stochastic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic

/-! # Proposition C.1 for whole trajectories -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d B : ℕ} {V : Vec d → ℝ}

namespace EquivarianceAux

/-! ### Helpers copied from `Stochastic` -/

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


/-- The orthogonal factor coupling the batches. -/
noncomputable def orth (S : Mat d) (a : Param d) : Mat d :=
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
noncomputable def couple (S : Mat d) (a : Param d) (ξ : Fin B → Vec d) : Fin B → Vec d :=
  fun j => act (orth S a) (ξ j)

theorem couple_measurePreserving (hS : IsUnit S.det) (ha : a.2.PosDef) :
    MeasurePreserving (couple S a) (batch d B) (batch d B) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_act (orth_mul_transpose hS ha)

end Coupling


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


/-- The `n`-th iterate only depends on the first `n` batches. -/
theorem sampledIter_congr (u : Update) (e : Estimator) (τ : ℝ) (a₀ : Param d)
    {x y : ℕ → Fin B → Vec d} {n : ℕ} (h : ∀ k < n, x k = y k) :
    sampledIter u e V τ a₀ x n = sampledIter u e V τ a₀ y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sampledIter, sampledIter, ih fun k hk => h k (by omega), h n (by omega)]


theorem isProb_batch : IsProbabilityMeasure (batch d B) := by unfold batch; infer_instance

/-! ### The coupled trajectory -/

section Trajectory

variable {S : Mat d} {τ : ℝ} {a₀ : Param d}

theorem iter_posDef (hV : UniformCurvature V) (ha : a₀.2.PosDef) (hτ : 0 < τ)
    (u : Update) (e : Estimator) (x : ℕ → Fin B → Vec d) (n : ℕ) :
    (sampledIter u e V τ a₀ x n).2.PosDef := by
  obtain ⟨α, β, h⟩ := normalized hV
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [sampledIter]
    generalize sampledIter u e V τ a₀ x n = a at ih
    have h0 := hessHat_nonneg h a (x n)
    cases u with
    | riemannian => exact riemStep_posDef ih (isSymm_of_nonneg h0)
    | bregman => exact (bregStep_inv ih h0 hτ).1

theorem iter_continuous (hV : UniformCurvature V) (ha : a₀.2.PosDef) (hτ : 0 < τ)
    (u : Update) (e : Estimator) (n : ℕ) :
    Continuous fun x : ℕ → Fin B → Vec d => sampledIter u e V τ a₀ x n := by
  obtain ⟨α, β, h⟩ := normalized hV
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_step hV.contDiff (hessHat_nonneg h) hτ u e ih
      (iter_posDef hV ha hτ u e · n) (continuous_apply n)

theorem step_couple (hV : UniformCurvature V) (hS : IsUnit S.det) (b : Vec d) {a : Param d}
    (ha : a.2.PosDef) (hτ : 0 < τ) (u : Update) (e : Estimator) (ξ : Fin B → Vec d) :
    sampledStep u e (pullV V S b) τ (pullA S b a) (couple S a ξ) =
      pullA S b (sampledStep u e V τ a ξ) := by
  obtain ⟨α, β, h⟩ := normalized hV
  have h0 := hessHat_nonneg h a ξ
  have h1 := scoreHat_pull (b := b) hV.contDiff hS ha e ξ
  have h2 := hessHat_pull (b := b) hV.contDiff hS ha ξ
  unfold couple
  cases u with
  | riemannian =>
    simp only [sampledStep]
    rw [h1, h2, riemStep_pull hS ha τ _ (isSymm_of_nonneg h0)]
  | bregman =>
    simp only [sampledStep]
    rw [h1, h2, bregStep_pull hS ha hτ _ h0]

theorem continuous_couple (hS : IsUnit S.det) {X : Type*} [TopologicalSpace X] {a : X → Param d}
    {ξ : X → Fin B → Vec d} (ha : Continuous a) (hp : ∀ x, (a x).2.PosDef) (hξ : Continuous ξ) :
    Continuous fun x => couple S (a x) (ξ x) := by
  have hq : ∀ x, (S⁻¹ * (a x).2 * S⁻¹ᵀ).PosDef := fun x =>
    (pullA_posDef (b := (0 : Vec d)) hS).2 (hp x)
  have h1 : Continuous fun x => S⁻¹ * (a x).2 * S⁻¹ᵀ :=
    (continuous_const.matrix_mul ha.snd).matrix_mul continuous_const
  have h2 : Continuous fun x => orth S (a x) :=
    ((continuous_inv (continuous_sqrt h1 hq) fun x => sqrt_posDef (hq x)).matrix_mul
      continuous_const).matrix_mul (continuous_sqrt ha.snd hp)
  exact continuous_pi fun j => continuous_act h2 ((continuous_apply j).comp hξ)

/-- Rotating a fresh batch by a function of the past changes neither its law nor its independence
of the past. -/
theorem prob_inter {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [SFinite ν] {P : Ω → X} {η : Ω → Y}
    (hP : Measurable P) (hη : Measurable η) (hν : μ.map η = ν) (hi : IndepFun P η μ)
    {g : X → Y → Y} (hg : Measurable (Function.uncurry g)) (hgν : ∀ x, ν.map (g x) = ν)
    {s : Set X} (hs : MeasurableSet s) {t : Set Y} (ht : MeasurableSet t) :
    μ (P ⁻¹' s ∩ (fun ω => g (P ω) (η ω)) ⁻¹' t) = μ (P ⁻¹' s) * ν t := by
  have := Measure.isProbabilityMeasure_map (μ := μ) hP.aemeasurable
  have h1 : MeasurePreserving (fun ω => (P ω, η ω)) μ ((μ.map P).prod ν) :=
    ⟨hP.prodMk hη, by
      rw [hi.map_prod_eq_prod_map_map hP.aemeasurable hη.aemeasurable, hν]⟩
  have h2 := ((MeasurePreserving.id (μ.map P)).skew_product hg
    (Filter.Eventually.of_forall hgν)).comp h1
  have h3 := h2.measure_preimage (hs.prod ht).nullMeasurableSet
  rw [Measure.prod_prod, Measure.map_apply hP hs] at h3
  exact h3

end Trajectory


end EquivarianceAux

open EquivarianceAux in
/-- Proposition C.1. Driving the transformed algorithm by suitable independent Gaussian batches `ξ'`
reproduces the transformed iterates exactly, at every iteration. In particular the two trajectories
have the same law. -/
theorem sampledIter_pull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin B → Vec d} (hV : UniformCurvature V) {S : Mat d} (hS : IsUnit S.det)
    (b : Vec d) {a₀ : Param d} (ha : a₀.2.PosDef) {τ : ℝ} (hτ : 0 < τ) (hB : 0 < B)
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n, μ.map (ξ n) = batch d B) (hind : iIndepFun ξ μ)
    (u : Update) (e : Estimator) :
    ∃ ξ' : ℕ → Ω → Fin B → Vec d, (∀ n, Measurable (ξ' n)) ∧ (∀ n, μ.map (ξ' n) = batch d B) ∧
      iIndepFun ξ' μ ∧ ∀ ω n,
        sampledIter u e (pullV V S b) τ (pullA S b a₀) (fun k => ξ' k ω) n =
          pullA S b (sampledIter u e V τ a₀ (fun k => ξ k ω) n) := by
  have := isProb_batch (d := d) (B := B)
  -- the coupled batch as a function of the whole sequence
  set A : (ℕ → Fin B → Vec d) → ℕ → Param d := fun x n => sampledIter u e V τ a₀ x n with hA
  have hAp : ∀ x n, (A x n).2.PosDef := iter_posDef hV ha hτ u e
  have hAc : ∀ n, Continuous fun x => A x n := iter_continuous hV ha hτ u e
  have hAe : ∀ {x y : ℕ → Fin B → Vec d} {n : ℕ}, (∀ k < n, x k = y k) → A x n = A y n :=
    sampledIter_congr u e τ a₀
  set F : (ℕ → Fin B → Vec d) → ℕ → Fin B → Vec d := fun x n => couple S (A x n) (x n) with hF
  have hFm : ∀ n, Measurable fun x => F x n := fun n =>
    (continuous_couple hS (hAc n) (hAp · n) (continuous_apply n)).measurable
  have hξm : Measurable fun ω k => ξ k ω := measurable_pi_iff.2 hm
  have hm' : ∀ n, Measurable fun ω => F (fun k => ξ k ω) n := fun n => (hFm n).comp hξm
  -- the joint law
  have key : ∀ n (t : ℕ → Set (Fin B → Vec d)), (∀ k, MeasurableSet (t k)) →
      μ (⋂ k ∈ Finset.range n, (fun ω => F (fun k => ξ k ω) k) ⁻¹' t k) =
        ∏ k ∈ Finset.range n, batch d B (t k) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      -- the past, padded by zeros
      set P : Ω → ℕ → Fin B → Vec d := fun ω k => if k < n then ξ k ω else 0 with hP
      have hPm : Measurable P := measurable_pi_iff.2 fun k => by
        by_cases hk : k < n
        · simpa [hP, hk] using hm k
        · simp [hP, hk]
      have hPi : IndepFun P (ξ n) μ := by
        have h1 := hind.indepFun_finset (Finset.range n) {n} (by simp) hm
        refine h1.comp (φ := fun y k => if hk : k ∈ Finset.range n then y ⟨k, hk⟩ else 0)
          (ψ := fun y => y ⟨n, Finset.mem_singleton_self n⟩) ?_ (measurable_pi_apply _) |>.congr
            ?_ ?_
        · refine measurable_pi_iff.2 fun k => ?_
          by_cases hk : k ∈ Finset.range n
          · simpa [hk] using measurable_pi_apply _
          · simp [hk]
        · refine Filter.Eventually.of_forall fun ω => ?_
          funext k
          simp [hP]
        · exact Filter.Eventually.of_forall fun ω => rfl
      have hPA : ∀ ω k, k ≤ n → A (P ω) k = A (fun k => ξ k ω) k := fun ω k hk =>
        hAe fun j hj => by simp [hP, hj.trans_le hk]
      have hPF : ∀ ω k, k < n → F (P ω) k = F (fun k => ξ k ω) k := fun ω k hk => by
        simp only [hF, hPA ω k hk.le]
        simp [hP, hk]
      have hgm : Measurable (Function.uncurry fun (x : ℕ → Fin B → Vec d) (y : Fin B → Vec d) =>
          couple S (A x n) y) :=
        (continuous_couple hS ((hAc n).comp continuous_fst) (fun p => hAp p.1 n)
          continuous_snd).measurable
      have hs : MeasurableSet (⋂ k ∈ Finset.range n, (fun x => F x k) ⁻¹' t k) :=
        Finset.measurableSet_biInter _ fun k _ => hFm k (ht k)
      have h := prob_inter hPm (hm n) (hξ n) hPi hgm
        (fun x => (couple_measurePreserving hS (hAp x n)).map_eq) hs (ht n)
      have e1 : P ⁻¹' (⋂ k ∈ Finset.range n, (fun x => F x k) ⁻¹' t k) =
          ⋂ k ∈ Finset.range n, (fun ω => F (fun k => ξ k ω) k) ⁻¹' t k := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iInter, Finset.mem_range]
        exact forall₂_congr fun k hk => by rw [hPF ω k hk]
      simp only [hPA _ n le_rfl] at h
      rw [e1, ih] at h
      rw [Finset.prod_range_succ, ← h, Finset.range_add_one, Finset.set_biInter_insert,
        Set.inter_comm]
  have key' : ∀ (s : Finset ℕ) (t : ℕ → Set (Fin B → Vec d)), (∀ k ∈ s, MeasurableSet (t k)) →
      μ (⋂ k ∈ s, (fun ω => F (fun k => ξ k ω) k) ⁻¹' t k) = ∏ k ∈ s, batch d B (t k) := by
    intro s t ht
    classical
    obtain ⟨n, hn⟩ := s.exists_nat_subset_range
    have h := key n (fun k => if k ∈ s then t k else Set.univ) fun k => by
      by_cases hk : k ∈ s
      · simpa [hk] using ht k hk
      · simp [hk]
    have e1 : (⋂ k ∈ Finset.range n, (fun ω => F (fun k => ξ k ω) k) ⁻¹'
        (if k ∈ s then t k else Set.univ)) = ⋂ k ∈ s, (fun ω => F (fun k => ξ k ω) k) ⁻¹' t k := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro H k hk
        simpa [hk] using H k (hn hk)
      · intro H k _
        by_cases hk : k ∈ s
        · simpa [hk] using H k hk
        · simp [hk]
    rw [e1] at h
    rw [h, ← Finset.prod_subset hn fun k _ hk => by simp [hk]]
    exact Finset.prod_congr rfl fun k hk => by simp [hk]
  have hlaw : ∀ n (t : Set (Fin B → Vec d)), MeasurableSet t →
      μ ((fun ω => F (fun k => ξ k ω) n) ⁻¹' t) = batch d B t := fun n t ht => by
    simpa using key' {n} (fun _ => t) fun _ _ => ht
  refine ⟨fun n ω => F (fun k => ξ k ω) n, hm', fun n => ?_, ?_, fun ω n => ?_⟩
  · ext t ht
    rw [Measure.map_apply (hm' n) ht, hlaw n t ht]
  · refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun s t ht => ?_
    rw [key' s t ht]
    exact Finset.prod_congr rfl fun k hk => (hlaw k _ (ht k hk)).symm
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [sampledIter, ih]
      exact step_couple hV hS b (hAp _ n) hτ u e _

end FisherRaoGVI
