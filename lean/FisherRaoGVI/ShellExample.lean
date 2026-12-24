module

public import FisherRaoGVI.ShellDensity
public import FisherRaoGVI.LocalSpectral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-! # Theorem 6.5: calculus for shell potentials, used in `ShellPotential` and `ShellSpectral` -/

@[expose] public section

open scoped Matrix MatrixOrder ContDiff

namespace FisherRaoGVI

namespace ShellExampleAux

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### The profile -/

/-- A smooth bump on `[-1, 1]`, equal to one on `[-1/2, 1/2]`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `φ`. -/
noncomputable def ph (u : ℝ) : ℝ := bump u

/-- A primitive of `φ`. -/
noncomputable def ph1 (u : ℝ) : ℝ := ∫ s in (-1 : ℝ)..u, ph s

/-- A second primitive of `φ`. -/
noncomputable def ph2 (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, ph1 s

theorem ph_contDiff : ContDiff ℝ ∞ ph := bump.contDiff
theorem ph_nonneg (u : ℝ) : 0 ≤ ph u := bump.nonneg
theorem ph_le_one (u : ℝ) : ph u ≤ 1 := bump.le_one
theorem ph_one {u : ℝ} (h : |u| ≤ 1 / 2) : ph u = 1 :=
  bump.one_of_mem_closedBall (by simpa [Real.dist_eq, bump] using h)
theorem ph_zero {u : ℝ} (h : 1 ≤ |u|) : ph u = 0 :=
  bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using h)

theorem ph1_hasDerivAt (u : ℝ) : HasDerivAt ph1 (ph u) u :=
  (ph_contDiff.continuous.integral_hasStrictDerivAt (-1) u).hasDerivAt

theorem ph1_continuous : Continuous ph1 :=
  continuous_iff_continuousAt.2 fun u => (ph1_hasDerivAt u).continuousAt

theorem ph2_hasDerivAt (u : ℝ) : HasDerivAt ph2 (ph1 u) u :=
  (ph1_continuous.integral_hasStrictDerivAt 0 u).hasDerivAt

theorem ph2_contDiff : ContDiff ℝ ∞ ph2 := by
  have smooth {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ x, HasDerivAt F (f x) x) :
      ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt,
      by rwa [show deriv F = f from funext fun x => (hF x).deriv]⟩
  exact smooth (smooth ph_contDiff ph1_hasDerivAt) ph2_hasDerivAt

theorem ph1_mono : Monotone ph1 :=
  monotone_of_deriv_nonneg (fun u => (ph1_hasDerivAt u).differentiableAt) fun u => by
    rw [(ph1_hasDerivAt u).deriv]; exact ph_nonneg u

theorem ph1_zero {u : ℝ} (h : u ≤ -1) : ph1 u = 0 := by
  rw [ph1, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro s hs
    rw [Set.uIcc_of_ge h] at hs
    exact ph_zero (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])

theorem ph1_nonneg (u : ℝ) : 0 ≤ ph1 u := by
  rcases le_total u (-1) with h | h
  · rw [ph1_zero h]
  · rw [← ph1_zero (le_refl (-1))]; exact ph1_mono h

theorem ph1_le (u : ℝ) : ph1 u ≤ 2 := by
  have h1 : ph1 1 ≤ 2 := by
    have := intervalIntegral.integral_mono_on (a := -1) (b := 1) (by norm_num)
      (ph_contDiff.continuous.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) fun x _ => ph_le_one x
    refine this.trans ?_
    norm_num
  rcases le_total u 1 with h | h
  · exact (ph1_mono h).trans h1
  · have : ph1 u = ph1 1 := by
      rw [ph1, ph1, ← intervalIntegral.integral_add_adjacent_intervals
        (ph_contDiff.continuous.intervalIntegrable (μ := volume) (-1) 1)
        (ph_contDiff.continuous.intervalIntegrable (μ := volume) 1 u),
        intervalIntegral.integral_congr (a := 1) (g := fun _ => 0)]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le h] at hs
        exact ph_zero (hs.1.trans (le_abs_self _))
    rw [this]; exact h1

/-- The indicator of `(-1, ∞)`, which dominates `φ` and `ph1 / 2`. -/
noncomputable def ind (u : ℝ) : ℝ := if -1 < u then 1 else 0

theorem ind_nonneg (u : ℝ) : 0 ≤ ind u := by rw [ind]; split_ifs <;> norm_num
theorem ind_le_one (u : ℝ) : ind u ≤ 1 := by rw [ind]; split_ifs <;> norm_num

theorem ph_le_ind (u : ℝ) : ph u ≤ ind u := by
  rw [ind]; split_ifs with h
  · exact ph_le_one u
  · rw [ph_zero (by rw [abs_of_nonpos (by linarith)]; linarith)]

theorem ph1_le_ind (u : ℝ) : ph1 u ≤ 2 * ind u := by
  rw [ind]; split_ifs with h
  · linarith [ph1_le u]
  · rw [ph1_zero (by linarith)]; simp

/-! ### The potential and its first two derivatives -/

variable {k : ℕ}

/-- The inner product of the last `k` coordinates. -/
noncomputable def q (v w : Vec (k + 1)) : ℝ := ∑ i : Fin k, v i.succ * w i.succ

/-- The radius `√(k + |y|²)`. -/
noncomputable def rad (θ : Vec (k + 1)) : ℝ := √(k + q θ θ)

theorem q_comm (v w : Vec (k + 1)) : q v w = q w v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem q_nonneg (v : Vec (k + 1)) : 0 ≤ q v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem q_line (θ v w : Vec (k + 1)) (t : ℝ) : q (θ + t • v) w = q θ w + t * q v w := by
  simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem q_cauchy (v w : Vec (k + 1)) : q v w ^ 2 ≤ q v v * q w w := by
  simpa [q, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin k => v i.succ) fun i => w i.succ

theorem norm_sq_eq (v : Vec (k + 1)) : ‖v‖ ^ 2 = v 0 ^ 2 + q v v := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp [q, sq]

theorem q_continuous {X : Type*} [TopologicalSpace X] {f g : X → Vec (k + 1)} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => q (f x) (g x) := by
  unfold q; fun_prop

theorem rad_sq (θ : Vec (k + 1)) : rad θ ^ 2 = k + q θ θ :=
  Real.sq_sqrt (add_nonneg (Nat.cast_nonneg k) (q_nonneg θ))

theorem rad_ge (θ : Vec (k + 1)) : √k ≤ rad θ := Real.sqrt_le_sqrt (by linarith [q_nonneg θ])

theorem rad_pos [NeZero k] (θ : Vec (k + 1)) : 0 < rad θ :=
  (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))).trans_le (rad_ge θ)

theorem rad_continuous : Continuous (rad : Vec (k + 1) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_const.add (q_continuous continuous_id continuous_id))

/-- The argument `l (r(y) - r₀ + σ x)` of the profile. -/
noncomputable def arg (l r₀ σ : ℝ) (θ : Vec (k + 1)) : ℝ := l * (rad θ - r₀ + σ * θ 0)

/-- The shell potential. -/
noncomputable def pot (a b w l r₀ σ m : ℝ) (θ : Vec (k + 1)) : ℝ :=
  a / 2 * θ 0 ^ 2 + b / 2 * q θ θ + w * (ph2 (arg l r₀ σ θ) / l - σ * m * θ 0)

/-- Its first derivative. -/
noncomputable def D1 (a b w l r₀ σ m : ℝ) (θ v : Vec (k + 1)) : ℝ :=
  a * θ 0 * v 0 + b * q θ v +
    w * (ph1 (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0) - σ * m * v 0)

/-- Its second derivative. -/
noncomputable def D2 (a b w l r₀ σ : ℝ) (θ v z : Vec (k + 1)) : ℝ :=
  a * v 0 * z 0 + b * q v z +
    w * (l * ph (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0) * (q θ z / rad θ + σ * z 0) +
      ph1 (arg l r₀ σ θ) * (q v z / rad θ - q θ v * q θ z / rad θ ^ 3))

variable {a b w l r₀ σ m : ℝ}

theorem q_contDiff : ContDiff ℝ ∞ fun θ : Vec (k + 1) => q θ θ := by
  unfold q; fun_prop

theorem pot_contDiff [NeZero k] : ContDiff ℝ ∞ (pot (k := k) a b w l r₀ σ m) := by
  have hr : ContDiff ℝ ∞ (rad : Vec (k + 1) → ℝ) :=
    (contDiff_const.add q_contDiff).sqrt fun θ => by
      rw [← rad_sq]; exact (pow_pos (rad_pos θ) 2).ne'
  have h0 : ContDiff ℝ ∞ fun θ : Vec (k + 1) => θ 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ (arg (k := k) l r₀ σ) :=
    contDiff_const.mul ((hr.sub contDiff_const).add (contDiff_const.mul h0))
  exact ((contDiff_const.mul (h0.pow 2)).add (contDiff_const.mul q_contDiff)).add
    (contDiff_const.mul (((ph2_contDiff.comp h1).div_const l).sub (contDiff_const.mul h0)))

theorem fderiv_of_line {d : ℕ} {F : Vec d → ℝ} (hF : Differentiable ℝ F) {θ v : Vec d} {c : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (θ + t • v)) c 0) : fderiv ℝ F θ v = c := by
  have hl : HasDerivAt (fun s : ℝ => θ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have h2 : HasFDerivAt F (fderiv ℝ F θ) (θ + (0 : ℝ) • v) := by
    simpa using (hF θ).hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) hl).unique h

section lines

variable (θ v z : Vec (k + 1))

theorem line_zero : HasDerivAt (fun t : ℝ => (θ + t • v) 0) (v 0) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (θ 0)

theorem line_q : HasDerivAt (fun t : ℝ => q (θ + t • v) z) (q v z) 0 := by
  simp only [q_line θ v z]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q v z)).const_add (q θ z)

theorem line_qq : HasDerivAt (fun t : ℝ => q (θ + t • v) (θ + t • v)) (2 * q θ v) 0 := by
  have h : (fun t : ℝ => q (θ + t • v) (θ + t • v)) =
      fun t => (q θ θ + t * q v θ) + t * (q θ v + t * q v v) := by
    ext t
    rw [q_line θ, q_comm θ (θ + t • v), q_comm v (θ + t • v), q_line θ, q_line θ]
  rw [h]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (q v θ)).const_add (q θ θ)
  have h2 := (hasDerivAt_id (0 : ℝ)).mul
    (((hasDerivAt_id (0 : ℝ)).mul_const (q v v)).const_add (q θ v))
  refine (h1.add h2).congr_deriv ?_
  simp [q_comm v θ]; ring

variable [NeZero k]

theorem line_rad : HasDerivAt (fun t : ℝ => rad (θ + t • v)) (q θ v / rad θ) 0 := by
  have h := (line_qq θ v).const_add (k : ℝ)
  have h0 : (k : ℝ) + q (θ + (0 : ℝ) • v) (θ + (0 : ℝ) • v) ≠ 0 := by
    rw [zero_smul, add_zero, ← rad_sq]; exact (pow_pos (rad_pos θ) 2).ne'
  refine (h.sqrt h0).congr_deriv ?_
  simp only [zero_smul, add_zero]
  change _ / (2 * rad θ) = _
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem line_arg : HasDerivAt (fun t : ℝ => arg l r₀ σ (θ + t • v))
    (l * (q θ v / rad θ + σ * v 0)) 0 :=
  (((line_rad θ v).sub_const r₀).add ((line_zero θ v).const_mul σ)).const_mul l

theorem fderiv_pot (hl : l ≠ 0) :
    fderiv ℝ (pot a b w l r₀ σ m) θ v = D1 a b w l r₀ σ m θ v := by
  refine fderiv_of_line (pot_contDiff.differentiable (by simp)) ?_
  have h1 := ((line_zero θ v).pow 2).const_mul (a / 2)
  have h2 := (line_qq θ v).const_mul (b / 2)
  have h3 := ((ph2_hasDerivAt _).comp (0 : ℝ) (line_arg (l := l) (r₀ := r₀) (σ := σ) θ v)).div_const l
  have h4 := (line_zero θ v).const_mul (σ * m)
  refine ((h1.add h2).add ((h3.sub h4).const_mul w)).congr_deriv ?_
  simp only [zero_smul, add_zero, D1]
  field_simp
  ring

theorem fderiv_fderiv_pot (hl : l ≠ 0) :
    fderiv ℝ (fderiv ℝ (pot a b w l r₀ σ m)) θ v z = D2 a b w l r₀ σ θ v z := by
  have hd : ContDiff ℝ 1 (fderiv ℝ (pot (k := k) a b w l r₀ σ m)) :=
    (show ContDiff ℝ 2 _ by exact_mod_cast contDiff_infty.1 pot_contDiff 2).fderiv_right (by norm_num)
  have hd' := hd.differentiable one_ne_zero
  have e : fderiv ℝ (fderiv ℝ (pot a b w l r₀ σ m)) θ v z =
      fderiv ℝ (fun x => fderiv ℝ (pot a b w l r₀ σ m) x z) θ v := by
    have := (hd' θ).hasFDerivAt.clm_apply (hasFDerivAt_const z θ)
    rw [this.fderiv]; simp
  rw [e]
  refine fderiv_of_line (hd'.clm_apply (differentiable_const z)) ?_
  simp only [fderiv_pot _ _ hl, D1]
  have hr : rad (θ + (0 : ℝ) • v) ≠ 0 := (rad_pos _).ne'
  have h1 := ((line_zero θ v).const_mul a).mul_const (z 0)
  have h2 := (line_q θ v z).const_mul b
  have h3 := (ph1_hasDerivAt _).comp (0 : ℝ) (line_arg (l := l) (r₀ := r₀) (σ := σ) θ v)
  have h4 := ((line_q θ v z).div (line_rad θ v) hr).add_const (σ * z 0)
  refine ((h1.add h2).add (((h3.mul h4).sub_const (σ * m * z 0)).const_mul w)).congr_deriv ?_
  simp only [zero_smul, add_zero, D2, Function.comp_apply, Pi.div_apply]
  have := (rad_pos θ).ne'
  field_simp

end lines

/-! ### Loewner bounds and condition numbers -/

theorem le_of_quad {d : ℕ} {A B : Mat d} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : Fin d → ℝ, v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v) : A ≤ B := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      hA, hB]
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [h v]

theorem le_of_smul {d : ℕ} [NeZero d] {Q : Mat d} (hQ : Q.PosDef) {a b : ℝ}
    (h : a • Q ≤ b • Q) : a ≤ b := by
  have h1 := (Matrix.le_iff.1 h).trace_nonneg
  rw [← sub_smul, Matrix.trace_smul, smul_eq_mul] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hQ.trace_pos)

theorem kappaRel_le {d : ℕ} [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V) {Q : Mat d}
    (hQ : Q.PosDef) {α β : ℝ} (hα : 0 < α)
    (h : ∀ θ, α • Q ≤ hess V θ ∧ hess V θ ≤ β • Q) : kappaRel V Q⁻¹ ≤ β / α := by
  obtain ⟨hc, h0, hab⟩ := curvature_rel hV hQ.inv
  have e : (Q⁻¹)⁻¹ = Q :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQ.isUnit)
  simp only [CurvatureBounds, e] at hc
  have h1 : α ≤ alphaRel V Q⁻¹ := by
    refine le_csSup ⟨β, fun x hx => ?_⟩ fun θ => by rw [e]; exact (h θ).1
    have := hx 0
    rw [e] at this
    exact le_of_smul hQ (this.trans (h 0).2)
  have h2 : betaRel V Q⁻¹ ≤ β := by
    refine csInf_le ⟨α, fun x hx => ?_⟩ fun θ => by rw [e]; exact (h θ).2
    have := hx 0
    rw [e] at this
    exact le_of_smul hQ ((h 0).1.trans this)
  exact div_le_div₀ ((h0.le.trans hab).trans h2) h2 hα h1

theorem law_zero_one {d : ℕ} : law ((0, 1) : Param d) = stdG d := multivariateGaussian_zero_one

/-- Vanishing score and unit mean Hessian identify `(0, I)` as the minimizer. -/
theorem isOptimal_zero_one {d : ℕ} {V : Vec d → ℝ} {α β : ℝ} (h : Normalized V α β) (hα : α ≤ 1)
    (hs : score V (0, 1) = 0) (hH : meanHess V (0, 1) = 1) : IsOptimal V (0, 1) := by
  obtain ⟨opt, ho⟩ := exists_optimal h
  have hα' : 1 ≤ α⁻¹ := (one_le_inv₀ h.pos).2 hα
  have hg : gradNormSq V (0, 1) = 0 := by
    simp [gradNormSq, hs, hH, CFC.sqrt_one, frobSq]
  have := gradient_domination h ho (a := (0, 1)) one_pos le_rfl (one_smul ℝ _).le (by
    have := Matrix.PosSemidef.one (n := Fin d) (R := ℝ) |>.smul (sub_nonneg.2 hα')
    rwa [sub_smul, one_smul] at this)
  rw [hg, one_mul, inv_inv] at this
  have hgap : gap V opt (0, 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right this (by linarith [h.pos])
  refine ⟨Matrix.PosDef.one, fun b hb => le_trans ?_ (ho.le b hb)⟩
  simpa [gap] using hgap

theorem sum_single {d : ℕ} (v : Vec d) : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

theorem hess_bilin {d : ℕ} (V : Vec d → ℝ) (θ v w : Vec d) :
    fderiv ℝ (fderiv ℝ V) θ v w = v.ofLp ⬝ᵥ hess V θ *ᵥ w.ofLp := by
  change _ = ∑ i, v i * ∑ j, hess V θ i j * w j
  conv_lhs => rw [← sum_single v, ← sum_single w]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, hess, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gradient_entry {d : ℕ} (V : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    gradient V x i = fderiv ℝ V x (EuclideanSpace.single i 1) := by
  have : inner ℝ (gradient V x) (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ V x (EuclideanSpace.single i 1) := by
    simp only [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← this, EuclideanSpace.inner_single_right]
  simp

/-- The comparison matrix `diag(a, b I)`. -/
noncomputable def H0 (k : ℕ) (a b : ℝ) : Mat (k + 1) :=
  Matrix.diagonal (Fin.cons a fun _ => b)

theorem H0_quad (v : Vec (k + 1)) : v.ofLp ⬝ᵥ H0 k a b *ᵥ v.ofLp = a * v 0 ^ 2 + b * q v v := by
  simp only [H0, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, q, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem H0_isSymm : (H0 k a b).IsSymm := Matrix.diagonal_transpose _

theorem H0_posDef (ha : 0 < a) (hb : 0 < b) : (H0 k a b).PosDef :=
  Matrix.posDef_diagonal_iff.2 fun i => by
    induction i using Fin.cases <;> simpa

theorem D2_comm (θ v z : Vec (k + 1)) : D2 a b w l r₀ σ θ v z = D2 a b w l r₀ σ θ z v := by
  simp only [D2, q_comm v z]; ring

variable [NeZero k]

theorem hess_pot (hl : l ≠ 0) (θ : Vec (k + 1)) (i j : Fin (k + 1)) :
    hess (pot a b w l r₀ σ m) θ i j =
      D2 a b w l r₀ σ θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  fderiv_fderiv_pot _ _ _ hl

theorem hess_pot_isSymm (hl : l ≠ 0) (θ : Vec (k + 1)) :
    (hess (pot a b w l r₀ σ m) θ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hess_pot hl, hess_pot hl, D2_comm]

theorem radial_nonneg (θ v : Vec (k + 1)) : 0 ≤ q v v / rad θ - q θ v * q θ v / rad θ ^ 3 := by
  have hr := rad_pos θ
  have h1 := q_cauchy θ v
  have h2 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h3 := mul_le_mul_of_nonneg_right h2 (q_nonneg v)
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hr]
  nlinarith

theorem radial_le (θ v : Vec (k + 1)) :
    q v v / rad θ - q θ v * q θ v / rad θ ^ 3 ≤ q v v / √k := by
  have hr := rad_pos θ
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  have h1 := div_le_div_of_nonneg_left (q_nonneg v) hk (rad_ge θ)
  have h2 : 0 ≤ q θ v * q θ v / rad θ ^ 3 := div_nonneg (mul_self_nonneg _) (by positivity)
  linarith

theorem proj_sq_le (θ v : Vec (k + 1)) : (q θ v / rad θ) ^ 2 ≤ q v v := by
  have hr := rad_pos θ
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h2 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  nlinarith [q_cauchy θ v, mul_le_mul_of_nonneg_right h2 (q_nonneg v)]

theorem D2_lower (hw : 0 ≤ w) (hl : 0 ≤ l) (θ v : Vec (k + 1)) :
    a * v 0 ^ 2 + b * q v v ≤ D2 a b w l r₀ σ θ v v := by
  have h1 := mul_nonneg (ph1_nonneg (arg l r₀ σ θ)) (radial_nonneg θ v)
  have h2 := mul_nonneg (mul_nonneg hl (ph_nonneg (arg l r₀ σ θ)))
    (mul_self_nonneg (q θ v / rad θ + σ * v 0))
  have := mul_nonneg hw (add_nonneg h2 h1)
  simp only [D2]
  nlinarith

/-! ### Symmetry: stationarity and the mean Hessian -/

omit [NeZero k] in
theorem integral_isometry {d : ℕ} (e : Vec d ≃ₗᵢ[ℝ] Vec d) (F : Vec d → ℝ) :
    ∫ θ, F (e θ) ∂stdG d = ∫ θ, F θ ∂stdG d :=
  (⟨e.continuous.measurable, stdGaussian_map e⟩ : MeasurePreserving e (stdG d) (stdG d)).integral_comp
    e.toHomeomorph.measurableEmbedding F

/-- The reflection of the coordinate `i`. -/
noncomputable def flip {d : ℕ} (i : Fin d) : Vec d ≃ₗᵢ[ℝ] Vec d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j => if j = i then .neg ℝ else .refl ℝ ℝ

omit [NeZero k] in
theorem flip_apply {d : ℕ} (i j : Fin d) (θ : Vec d) :
    flip i θ j = if j = i then -θ j else θ j := by
  rw [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  change (if j = i then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ) (θ j) = _
  split_ifs <;> simp

/-- The transposition of two coordinates. -/
noncomputable def swp {d : ℕ} (i j : Fin d) : Vec d ≃ₗᵢ[ℝ] Vec d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

omit [NeZero k] in
theorem swp_apply {d : ℕ} (i j n : Fin d) (θ : Vec d) : swp i j θ n = θ (Equiv.swap i j n) := by
  rw [swp, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

omit [NeZero k] in
theorem q_eq (θ : Vec (k + 1)) : q θ θ = ‖θ‖ ^ 2 - θ 0 ^ 2 := by rw [norm_sq_eq]; ring

omit [NeZero k] in
/-- An isometry that fixes the coordinate `0` fixes the radius and the argument of the profile. -/
theorem invariant (e : Vec (k + 1) ≃ₗᵢ[ℝ] Vec (k + 1)) {θ : Vec (k + 1)} (h : e θ 0 = θ 0) :
    q (e θ) (e θ) = q θ θ ∧ rad (e θ) = rad θ ∧ arg l r₀ σ (e θ) = arg l r₀ σ θ := by
  have h1 : q (e θ) (e θ) = q θ θ := by rw [q_eq, q_eq, h, e.norm_map]
  have h2 : rad (e θ) = rad θ := by rw [rad, rad, h1]
  exact ⟨h1, h2, by rw [arg, arg, h, h2]⟩

omit [NeZero k] in
theorem flip_inv (i : Fin k) (θ : Vec (k + 1)) : flip i.succ θ 0 = θ 0 := by
  rw [flip_apply, if_neg (Fin.succ_ne_zero i).symm]

omit [NeZero k] in
theorem swp_inv (i j : Fin k) (θ : Vec (k + 1)) : swp i.succ j.succ θ 0 = θ 0 := by
  rw [swp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]

omit [NeZero k] in
theorem integral_odd (i : Fin k) {F : Vec (k + 1) → ℝ} (h : ∀ θ, F (flip i.succ θ) = -F θ) :
    ∫ θ, F θ ∂stdG (k + 1) = 0 := by
  have := integral_isometry (flip i.succ) F
  simp only [h, integral_neg] at this
  linarith

omit [NeZero k] in
theorem q_zero (v : Vec (k + 1)) : q v (EuclideanSpace.single 0 1) = 0 := by
  simp [q, Fin.succ_ne_zero]

omit [NeZero k] in
theorem q_succ (v : Vec (k + 1)) (i : Fin k) :
    q v (EuclideanSpace.single i.succ 1) = v i.succ := by
  simp [q, Fin.succ_inj]

omit [NeZero k] in
theorem single_zero (i : Fin k) : (EuclideanSpace.single i.succ (1 : ℝ) : Vec (k + 1)) 0 = 0 := by
  simp [(Fin.succ_ne_zero i).symm]

omit [NeZero k] in
theorem single_self : (EuclideanSpace.single 0 (1 : ℝ) : Vec (k + 1)) 0 = 1 := by simp

omit [NeZero k] in
theorem single_succ (i : Fin k) :
    (EuclideanSpace.single i.succ (1 : ℝ) : Vec (k + 1)) i.succ = 1 := by simp

/-- `E ψ'`. -/
noncomputable def mI (k : ℕ) (l r₀ σ : ℝ) : ℝ := ∫ θ : Vec (k + 1), ph1 (arg l r₀ σ θ) ∂stdG (k + 1)

/-- `A = E ψ''`. -/
noncomputable def aI (k : ℕ) (l r₀ σ : ℝ) : ℝ :=
  ∫ θ : Vec (k + 1), l * ph (arg l r₀ σ θ) ∂stdG (k + 1)

/-- The trace of the `y`-block of the Hessian of the profile. -/
noncomputable def trB (l r₀ σ : ℝ) (θ : Vec (k + 1)) : ℝ :=
  l * ph (arg l r₀ σ θ) * (q θ θ / rad θ ^ 2) +
    ph1 (arg l r₀ σ θ) * (k / rad θ - q θ θ / rad θ ^ 3)

/-- `B = E tr ∇²_yy U / k`. -/
noncomputable def bI (k : ℕ) (l r₀ σ : ℝ) : ℝ :=
  (∫ θ : Vec (k + 1), trB l r₀ σ θ ∂stdG (k + 1)) / k

omit [NeZero k] in
theorem arg_continuous : Continuous (arg (k := k) l r₀ σ) := by
  have := rad_continuous (k := k)
  unfold arg; fun_prop

omit [NeZero k] in
theorem ph_int : Integrable (fun θ : Vec (k + 1) => ph (arg l r₀ σ θ)) (stdG (k + 1)) :=
  .of_bound (ph_contDiff.continuous.comp arg_continuous).aestronglyMeasurable 1
    (.of_forall fun θ => by rw [Real.norm_of_nonneg (ph_nonneg _)]; exact ph_le_one _)

omit [NeZero k] in
theorem ph1_int : Integrable (fun θ : Vec (k + 1) => ph1 (arg l r₀ σ θ)) (stdG (k + 1)) :=
  .of_bound (ph1_continuous.comp arg_continuous).aestronglyMeasurable 2
    (.of_forall fun θ => by rw [Real.norm_of_nonneg (ph1_nonneg _)]; exact ph1_le _)

theorem score_pot (hl : l ≠ 0) : score (pot (k := k) a b w l r₀ σ (mI k l r₀ σ)) (0, 1) = 0 := by
  rw [score, law_zero_one, neg_eq_zero]
  by_cases h : Integrable (gradient (pot a b w l r₀ σ (mI k l r₀ σ))) (stdG (k + 1))
  · ext i
    have := (EuclideanSpace.proj i : Vec (k + 1) →L[ℝ] ℝ).integral_comp_comm h
    refine this.symm.trans ?_
    simp only [PiLp.proj_apply, gradient_entry, fderiv_pot _ _ hl]
    induction i using Fin.cases with
    | zero =>
      have e (θ : Vec (k + 1)) : D1 a b w l r₀ σ (mI k l r₀ σ) θ (EuclideanSpace.single 0 1) =
          a * θ 0 + w * σ * (ph1 (arg l r₀ σ θ) - mI k l r₀ σ) := by
        simp only [D1, q_zero, single_self]; ring
      simp only [e]
      have i1 : Integrable (fun θ : Vec (k + 1) => w * σ * (ph1 (arg l r₀ σ θ) - mI k l r₀ σ))
          (stdG (k + 1)) := (ph1_int.sub (integrable_const _)).const_mul _
      rw [integral_add ((integrable_entry 0).const_mul a) i1, integral_const_mul, integral_const_mul,
        integral_entry, integral_sub ph1_int (integrable_const _), ← mI]
      simp
    | succ i =>
      refine integral_odd i fun θ => ?_
      obtain ⟨-, h2, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (flip_inv i θ)
      simp only [D1, q_succ, single_zero, h2, h3, flip_apply, if_true]
      ring
  · exact integral_undef h

/-- The diagonal entries of the `y`-block of the Hessian of the profile. -/
noncomputable def entB (l r₀ σ : ℝ) (i : Fin k) (θ : Vec (k + 1)) : ℝ :=
  l * ph (arg l r₀ σ θ) * (θ i.succ / rad θ) ^ 2 +
    ph1 (arg l r₀ σ θ) * (1 / rad θ - θ i.succ * θ i.succ / rad θ ^ 3)

theorem entB_int (hl : 0 ≤ l) (i : Fin k) : Integrable (entB l r₀ σ i) (stdG (k + 1)) := by
  have hk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hr (θ : Vec (k + 1)) : rad θ ≠ 0 := (rad_pos θ).ne'
  have c1 := rad_continuous (k := k)
  have c2 : Continuous fun θ : Vec (k + 1) => ph (arg l r₀ σ θ) :=
    ph_contDiff.continuous.comp arg_continuous
  have c3 : Continuous fun θ : Vec (k + 1) => ph1 (arg l r₀ σ θ) := ph1_continuous.comp arg_continuous
  have c4 : Continuous fun θ : Vec (k + 1) => θ i.succ := by fun_prop
  refine .of_bound (Continuous.aestronglyMeasurable ?_) (l + 2) (.of_forall fun θ => ?_)
  · exact ((continuous_const.mul c2).mul ((c4.div c1 hr).pow 2)).add
      (c3.mul ((continuous_const.div c1 hr).sub ((c4.mul c4).div (c1.pow 3) fun θ => pow_ne_zero 3 (hr θ))))
  · have h1 := proj_sq_le θ (EuclideanSpace.single i.succ 1)
    have h2 := radial_nonneg θ (EuclideanSpace.single i.succ 1)
    have h3 := radial_le θ (EuclideanSpace.single i.succ 1)
    simp only [q_succ, PiLp.single_apply, if_true] at h1 h2 h3
    have h4 : 1 / √(k : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hk
    have h5 := mul_nonneg (mul_nonneg hl (ph_nonneg (arg l r₀ σ θ))) (sq_nonneg (θ i.succ / rad θ))
    have h6 := mul_nonneg (ph1_nonneg (arg l r₀ σ θ)) h2
    have h7 := mul_le_mul (mul_le_of_le_one_right hl (ph_le_one (arg l r₀ σ θ))) h1 (sq_nonneg _) hl
    have h8 := mul_le_mul (ph1_le (arg l r₀ σ θ)) (h3.trans h4) h2 zero_le_two
    rw [entB, Real.norm_of_nonneg (add_nonneg h5 h6)]
    linarith

theorem integral_entB (hl : 0 ≤ l) (i : Fin k) :
    ∫ θ, entB l r₀ σ i θ ∂stdG (k + 1) = bI k l r₀ σ := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have h (j : Fin k) : ∫ θ, entB l r₀ σ j θ ∂stdG (k + 1) = ∫ θ, entB l r₀ σ i θ ∂stdG (k + 1) := by
    rw [← integral_isometry (swp i.succ j.succ) (entB l r₀ σ i)]
    congr 1; ext θ
    obtain ⟨-, h2, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (swp_inv i j θ)
    simp only [entB, h2, h3, swp_apply, Equiv.swap_apply_left]
  have hs (θ : Vec (k + 1)) : trB l r₀ σ θ = ∑ j, entB l r₀ σ j θ := by
    simp only [entB, trB, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      div_pow, ← Finset.sum_div, q, ← sq]
    simp [div_eq_mul_inv]
  rw [bI, eq_div_iff hk]
  simp only [hs]
  rw [integral_finsetSum _ fun j _ => entB_int hl j, Finset.sum_congr rfl fun j _ => h j]
  simp [mul_comm]

theorem meanHess_pot (hl : 0 < l) (hA : a + w * (σ ^ 2 * aI k l r₀ σ) = 1)
    (hB : b + w * bI k l r₀ σ = 1) : meanHess (pot (k := k) a b w l r₀ σ m) (0, 1) = 1 := by
  have hodd (i : Fin k) : ∫ θ, D2 a b w l r₀ σ θ (EuclideanSpace.single i.succ 1)
      (EuclideanSpace.single 0 1) ∂stdG (k + 1) = 0 := by
    refine integral_odd i fun θ => ?_
    obtain ⟨-, h2, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (flip_inv i θ)
    simp only [D2, q_succ, q_zero, single_zero, h2, h3, flip_apply, if_true]
    ring
  ext i j
  simp only [meanHess, Matrix.of_apply, law_zero_one, hess_pot hl.ne']
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      have e (θ : Vec (k + 1)) : D2 a b w l r₀ σ θ (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1) = a + w * σ ^ 2 * (l * ph (arg l r₀ σ θ)) := by
        simp only [D2, q_zero, single_self]; ring
      simp only [e]
      rw [integral_add (integrable_const _) ((ph_int.const_mul l).const_mul _), integral_const_mul,
        ← aI]
      simp only [integral_const, probReal_univ, one_smul, Matrix.one_apply_eq]
      linarith
    | succ j =>
      simp only [D2_comm _ (EuclideanSpace.single 0 1)]
      rw [hodd, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => rw [hodd, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    | succ j =>
      by_cases hij : i = j
      · subst hij
        have e (θ : Vec (k + 1)) : D2 a b w l r₀ σ θ (EuclideanSpace.single i.succ 1)
            (EuclideanSpace.single i.succ 1) = b + w * entB l r₀ σ i θ := by
          simp only [D2, q_succ, single_zero, single_succ, entB]; ring
        simp only [e]
        rw [integral_add (integrable_const _) ((entB_int hl.le i).const_mul _), integral_const_mul,
          integral_entB hl.le]
        simpa using hB
      · rw [Matrix.one_apply_ne (fun h => hij (Fin.succ_injective _ h))]
        refine integral_odd i fun θ => ?_
        obtain ⟨-, h2, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (flip_inv i θ)
        have hji : ¬ j.succ = i.succ := fun h => hij (Fin.succ_injective _ h).symm
        simp only [D2, q_succ, single_zero, h2, h3, flip_apply, if_true, if_neg hji]
        simp [Fin.succ_inj, Ne.symm hij]
        ring

/-! ### The joint law of `(x, r)` and the one-dimensional estimates -/

omit [NeZero k] in
theorem lintegral_split {f : ℝ → ℝ} (hfm : Measurable f)
    (hlaw : (stdG k).map (fun y => √(k + ‖y‖ ^ 2)) =
      volume.withDensity (fun v => ENNReal.ofReal (f v)))
    {G : ℝ → ℝ → ENNReal} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ θ : Vec (k + 1), G (θ 0) (rad θ) ∂stdG (k + 1) =
      ∫⁻ t, (∫⁻ v, ENNReal.ofReal (f v) * G t v) ∂gaussianReal 0 1 := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).symm
  have hlp (n : ℕ) : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdG n) :=
    ⟨MeasurableEquiv.measurable _, map_pi_eq_stdGaussian⟩
  have hr : Measurable (rad : Vec (k + 1) → ℝ) := rad_continuous.measurable
  have h0 : Measurable fun θ : Vec (k + 1) => θ 0 :=
    (by fun_prop : Continuous fun θ : Vec (k + 1) => θ 0).measurable
  have m1 : Measurable fun θ : Vec (k + 1) => G (θ 0) (rad θ) := hG.comp (h0.prodMk hr)
  have m2 : Measurable fun y : Vec k => √(k + ‖y‖ ^ 2) := by fun_prop
  have m4 := m1.comp (hlp (k + 1)).measurable
  refine ((hlp (k + 1)).lintegral_comp m1).symm.trans ((hmp.lintegral_comp m4).symm.trans ?_)
  refine (lintegral_prod _ (m4.comp hmp.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun t => ?_
  have m3 : Measurable (G t) := hG.comp measurable_prodMk_left
  have e1 : ∫⁻ v, ENNReal.ofReal (f v) * G t v = ∫⁻ y : Vec k, G t √(k + ‖y‖ ^ 2) ∂stdG k := by
    rw [← lintegral_map m3 m2, hlaw, lintegral_withDensity_eq_lintegral_mul _
      hfm.ennreal_ofReal m3]
    rfl
  refine Eq.trans ?_ (((hlp k).lintegral_comp (m3.comp m2)).trans e1.symm)
  refine lintegral_congr fun y => ?_
  have e2 (j : Fin (k + 1)) : (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (t, y)) j =
        (Fin.cons t y : Fin (k + 1) → ℝ) j := by
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have e3 : q ((MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (t, y)))
      ((MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (t, y))) =
        ‖(MeasurableEquiv.toLp 2 (Fin k → ℝ)) y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, q]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2, Fin.cons_succ, sq]; rfl
  have e4 := e2 0
  rw [Fin.cons_zero] at e4
  exact congrArg₂ G e4 (congrArg (fun s => √((k : ℝ) + s)) e3)

/-- The event on which every lower bound is tested. -/
def good (k : ℕ) (l r₀ σ : ℝ) : Set (Vec (k + 1)) := {θ | |arg l r₀ σ θ| ≤ 1 / 2 ∧ |θ 0| ≤ 1}

omit [NeZero k] in
theorem good_measurable : MeasurableSet (good k l r₀ σ) :=
  (measurableSet_le arg_continuous.abs.measurable measurable_const).inter
    (measurableSet_le (by fun_prop : Continuous fun θ : Vec (k + 1) => |θ 0|).measurable
      measurable_const)

omit [NeZero k] in
/-- On the good event the radius is close to `r₀`. -/
theorem good_close {t v : ℝ} (hl : 0 < l) (hσ : 0 ≤ σ) (hlσ : l * σ ≤ 1)
    (h1 : |l * (v - r₀ + σ * t)| ≤ 1 / 2) (h2 : |t| ≤ 1) : |v - r₀| ≤ 3 / (2 * l) := by
  rw [abs_mul, abs_of_pos hl] at h1
  have h3 : |v - r₀| ≤ |v - r₀ + σ * t| + σ * |t| := by
    have := abs_sub (v - r₀ + σ * t) (σ * t)
    rwa [add_sub_cancel_right, abs_mul σ, abs_of_nonneg hσ] at this
  rw [le_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h2 hσ
  nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h4 _)) hl.le]

omit [NeZero k] in
theorem good_estimate {f : ℝ → ℝ} (hfm : Measurable f) (hf : ∀ v, 0 ≤ f v)
    (hlaw : (stdG k).map (fun y => √(k + ‖y‖ ^ 2)) =
      volume.withDensity (fun v => ENNReal.ofReal (f v)))
    (hl : 0 < l) (hσ : 0 ≤ σ) (hlσ : l * σ ≤ 1) {c : ℝ} (hc : 0 < c)
    (hcmp : ∀ v, |v| ≤ 3 / l → f r₀ / c ≤ f (r₀ + v)) :
    (gaussianReal 0 1).real (Set.Icc (-1) 1) / c * (f r₀ / l) ≤
      (stdG (k + 1)).real (good k l r₀ σ) := by
  have hr := div_nonneg (hf r₀) hc.le
  have inner (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ENNReal.ofReal (f r₀ / c * (1 / l)) ≤
      ∫⁻ v, ENNReal.ofReal (f v) *
        (if |l * (v - r₀ + σ * t)| ≤ 1 / 2 ∧ |t| ≤ 1 then 1 else 0) := by
    set s := Set.Icc (r₀ - σ * t - 1 / (2 * l)) (r₀ - σ * t + 1 / (2 * l)) with hs
    calc _ = ∫⁻ v in s, ENNReal.ofReal (f r₀ / c) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hr]
          congr 2; field_simp; ring
      _ = ∫⁻ v, s.indicator (fun _ => ENNReal.ofReal (f r₀ / c)) v :=
          (lintegral_indicator measurableSet_Icc _).symm
      _ ≤ _ := by
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ s
          · have h1 : |l * (v - r₀ + σ * t)| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_pos hl]
              have : |v - r₀ + σ * t| ≤ 1 / (2 * l) := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
              refine (mul_le_mul_of_nonneg_left this hl.le).trans_eq ?_
              field_simp
            have h2 : |t| ≤ 1 := abs_le.2 ht
            have h3 : |v - r₀| ≤ 3 / l := (good_close hl hσ hlσ h1 h2).trans (by
              rw [div_le_div_iff₀ (by positivity) hl]; nlinarith)
            have h4 := hcmp _ h3
            rw [add_sub_cancel] at h4
            rw [Set.indicator_of_mem hv, if_pos ⟨h1, h2⟩, mul_one]
            exact ENNReal.ofReal_le_ofReal h4
          · rw [Set.indicator_of_notMem hv]; exact zero_le
  have hG : Measurable (Function.uncurry fun t v : ℝ =>
      (if |l * (v - r₀ + σ * t)| ≤ 1 / 2 ∧ |t| ≤ 1 then 1 else 0 : ENNReal)) := by
    have h1 : Measurable fun p : ℝ × ℝ => |l * (p.2 - r₀ + σ * p.1)| := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => |p.1| := by fun_prop
    exact Measurable.ite ((measurableSet_le h1 (measurable_const (a := (1 / 2 : ℝ)))).inter
      (measurableSet_le h2 (measurable_const (a := (1 : ℝ))))) measurable_const measurable_const
  have h := lintegral_split hfm hlaw hG
  have e : ∫⁻ θ : Vec (k + 1), (if |l * (rad θ - r₀ + σ * θ 0)| ≤ 1 / 2 ∧ |θ 0| ≤ 1 then 1 else 0 :
      ENNReal) ∂stdG (k + 1) = stdG (k + 1) (good k l r₀ σ) := by
    rw [← lintegral_indicator_one good_measurable]
    refine lintegral_congr fun θ => ?_
    simp only [Set.indicator_apply, good, Set.mem_ofPred_eq, arg, Pi.one_apply]
  rw [e] at h
  have h5 : gaussianReal 0 1 (Set.Icc (-1) 1) * ENNReal.ofReal (f r₀ / c * (1 / l)) ≤
      stdG (k + 1) (good k l r₀ σ) := by
    rw [h, mul_comm, ← setLIntegral_const, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; exact inner t ht
    · rw [Set.indicator_of_notMem ht]; exact zero_le
  have h6 := ENNReal.toReal_mono (measure_ne_top _ _) h5
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h6
  refine le_trans (le_of_eq ?_) h6
  rw [measureReal_def]; ring

/-! ### The weights -/

/-- The parameters of the construction together with the two scalar estimates. -/
structure Data (k : ℕ) (l r₀ σ s C c F : ℝ) : Prop where
  k8 : 8 ≤ √(k : ℝ)
  l1 : 1 ≤ l
  lk : l ≤ √(k : ℝ)
  C1 : 1 ≤ C
  c0 : 0 < c
  s1 : 1 ≤ s
  hs : s * c = 6 * C
  σ0 : 0 < σ
  σ2 : σ ^ 2 = s / (l * √(k : ℝ))
  lσ : l * σ ≤ 1
  r0 : 0 < r₀
  r1 : 2 * (k : ℝ) - 2 ≤ r₀ ^ 2
  r2 : r₀ ^ 2 ≤ 4 * k
  F0 : 0 < F
  tail : ∫ θ : Vec (k + 1), ind (arg l r₀ σ θ) * (1 + θ 0 ^ 2) ∂stdG (k + 1) ≤ C * F
  good : c * F ≤ (stdG (k + 1)).real (good k l r₀ σ)

variable {s C c F : ℝ}

omit [NeZero k] in
theorem ind_int : Integrable (fun θ : Vec (k + 1) => ind (arg l r₀ σ θ) * (1 + θ 0 ^ 2))
    (stdG (k + 1)) := by
  have hind : Measurable ind := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have h : Integrable (fun θ : Vec (k + 1) => 1 + θ 0 ^ 2) (stdG (k + 1)) :=
    (integrable_const _).add (by simpa [sq] using integrable_entry_mul (d := k + 1) 0 0)
  refine h.mono' ((hind.comp arg_continuous.measurable).mul
    (by fun_prop : Continuous fun θ : Vec (k + 1) => 1 + θ 0 ^ 2).measurable).aestronglyMeasurable
    (.of_forall fun θ => ?_)
  have h1 : 0 ≤ 1 + θ 0 ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (ind_nonneg _) h1)]
  exact mul_le_of_le_one_left h1 (ind_le_one _)

omit [NeZero k] in
theorem Data.ph_upper (D : Data k l r₀ σ s C c F) :
    ∫ θ : Vec (k + 1), ph (arg l r₀ σ θ) ∂stdG (k + 1) ≤ C * F :=
  (integral_mono ph_int ind_int fun θ => (ph_le_ind _).trans
    (le_mul_of_one_le_right (ind_nonneg _) (by nlinarith [sq_nonneg (θ 0)]))).trans D.tail

omit [NeZero k] in
theorem Data.ph1_upper (D : Data k l r₀ σ s C c F) :
    ∫ θ : Vec (k + 1), ph1 (arg l r₀ σ θ) ∂stdG (k + 1) ≤ 2 * (C * F) := by
  refine (integral_mono ph1_int ((ind_int (l := l) (r₀ := r₀) (σ := σ)).const_mul 2) fun θ => (ph1_le_ind _).trans ?_).trans ?_
  · exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (ind_nonneg _) (by nlinarith [sq_nonneg (θ 0)])) zero_le_two
  · rw [integral_const_mul]; linarith [D.tail]

omit [NeZero k] in
theorem Data.ph_lower (D : Data k l r₀ σ s C c F) :
    c * F ≤ ∫ θ : Vec (k + 1), ph (arg l r₀ σ θ) ∂stdG (k + 1) := by
  refine D.good.trans ?_
  rw [← integral_indicator_one good_measurable]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator good_measurable) ph_int fun θ => ?_
  by_cases h : θ ∈ ShellExampleAux.good k l r₀ σ
  · rw [Set.indicator_of_mem h, ph_one h.1]; rfl
  · rw [Set.indicator_of_notMem h]; exact ph_nonneg _

theorem trB_bounds (hl : 0 ≤ l) (θ : Vec (k + 1)) :
    0 ≤ trB l r₀ σ θ ∧ trB l r₀ σ θ ≤ l * ph (arg l r₀ σ θ) + √k * ph1 (arg l r₀ σ θ) := by
  have hr := rad_pos θ
  have hq := q_nonneg θ
  have hrs := rad_sq θ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast NeZero.one_le
  have h1 : 0 ≤ q θ θ / rad θ ^ 2 := by positivity
  have h2 : q θ θ / rad θ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h3 : k / rad θ ≤ √k := by
    rw [div_le_iff₀ hr]
    nlinarith [Real.mul_self_sqrt hk0, mul_le_mul_of_nonneg_left (rad_ge θ) hk.le]
  have h4 : 0 ≤ q θ θ / rad θ ^ 3 := by positivity
  have h5 : q θ θ / rad θ ^ 3 ≤ k / rad θ := by
    rw [div_le_div_iff₀ (by positivity) hr]
    have : q θ θ ≤ k * rad θ ^ 2 := by nlinarith
    nlinarith
  have h6 := mul_nonneg hl (ph_nonneg (arg l r₀ σ θ))
  have h7 := ph1_nonneg (arg l r₀ σ θ)
  rw [trB]
  refine ⟨add_nonneg (mul_nonneg h6 h1) (mul_nonneg h7 (sub_nonneg.2 h5)),
    add_le_add (mul_le_of_le_one_right h6 h2) ?_⟩
  rw [mul_comm (√(k : ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith) h7

theorem Data.bI_bounds (D : Data k l r₀ σ s C c F) :
    0 ≤ bI k l r₀ σ ∧ bI k l r₀ σ ≤ 3 * (C * F) / √k := by
  have hl : 0 ≤ l := zero_le_one.trans D.l1
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.2 (NeZero.pos k)
  have hkk : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk0.le
  refine ⟨div_nonneg (integral_nonneg fun θ => (trB_bounds hl θ).1) hk0.le, ?_⟩
  have h := integral_mono_of_nonneg (μ := stdG (k + 1))
    (.of_forall fun θ => (trB_bounds (r₀ := r₀) (σ := σ) hl θ).1)
    ((ph_int.const_mul l).add (ph1_int.const_mul √(k : ℝ)))
    (.of_forall fun θ => (trB_bounds hl θ).2)
  simp only [Pi.add_apply] at h
  rw [integral_add (ph_int.const_mul l) (ph1_int.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have hCF : 0 ≤ C * F := mul_nonneg (zero_le_one.trans D.C1) D.F0.le
  have h1 := mul_le_mul_of_nonneg_left D.ph_upper hl
  have h2 := mul_le_mul_of_nonneg_left D.ph1_upper hk.le
  have h3 := mul_le_mul_of_nonneg_right D.lk hCF
  rw [bI, div_le_div_iff₀ hk0 hk]
  have h4 : ∫ θ : Vec (k + 1), trB l r₀ σ θ ∂stdG (k + 1) ≤ 3 * (C * F) * √k := by linarith
  calc _ ≤ 3 * (C * F) * √k * √k := mul_le_mul_of_nonneg_right h4 hk.le
    _ = _ := by rw [mul_assoc, hkk]

theorem Data.weights (D : Data k l r₀ σ s C c F) : ∃ a b w : ℝ, a = 1 / (4 * (l * √k)) ∧ 0 < w ∧
    1 / 2 ≤ b ∧ b ≤ 1 ∧ a + w * (σ ^ 2 * aI k l r₀ σ) = 1 ∧ b + w * bI k l r₀ σ = 1 ∧
    3 / 4 * (l * √k) ≤ w * l * F * (s * C) ∧ w * l * F * (s * c) ≤ l * √k := by
  have hl : 0 < l := zero_lt_one.trans_le D.l1
  have hk : 0 < √(k : ℝ) := by linarith [D.k8]
  have hs : 0 < s := zero_lt_one.trans_le D.s1
  have hC : 0 < C := zero_lt_one.trans_le D.C1
  have hc := D.c0
  have hF := D.F0
  set N := l * √(k : ℝ) with hN
  have hN1 : 1 ≤ N := by nlinarith [D.k8, D.l1]
  have hN0 : 0 < N := by linarith
  set P := ∫ θ : Vec (k + 1), ph (arg l r₀ σ θ) ∂stdG (k + 1) with hP
  have hP1 : c * F ≤ P := D.ph_lower
  have hP2 : P ≤ C * F := D.ph_upper
  have hP0 : 0 < P := (mul_pos hc hF).trans_le hP1
  have hA : aI k l r₀ σ = l * P := by rw [aI, integral_const_mul]
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / (4 * N) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 / 4 := by rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ : 0 < σ ^ 2 := pow_pos D.σ0 2
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - a) / (σ ^ 2 * (l * P)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact div_pos (by linarith) (by positivity)
  have hwA : w * (σ ^ 2 * (l * P)) = 1 - a := by
    rw [hw]; exact div_mul_cancel₀ _ (by positivity)
  -- `w s l P = (1 - a) N`
  have hwN : w * s * l * P = (1 - a) * N := by
    have h1 : s / N * N = s := div_mul_cancel₀ s hN0.ne'
    rw [← hwA, D.σ2, ← hN]
    linear_combination (-(w * l * P)) * h1
  have hu : w * l * F * (s * c) ≤ N := by
    have h1 : w * s * l * (c * F) ≤ w * s * l * P := mul_le_mul_of_nonneg_left hP1 (by positivity)
    have h2 : (1 - a) * N ≤ N := by nlinarith
    calc _ = w * s * l * (c * F) := by ring
      _ ≤ _ := h1.trans (hwN.trans_le h2)
  have hlo : 3 / 4 * N ≤ w * l * F * (s * C) := by
    have h1 : w * s * l * P ≤ w * s * l * (C * F) := mul_le_mul_of_nonneg_left hP2 (by positivity)
    have h2 : 3 / 4 * N ≤ (1 - a) * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
    calc _ ≤ w * s * l * (C * F) := h2.trans (hwN.symm.trans_le h1)
      _ = _ := by ring
  obtain ⟨hB0, hB1⟩ := D.bI_bounds
  have hwB : w * bI k l r₀ σ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hB1 hw0.le).trans ?_
    rw [D.hs] at hu
    rw [← mul_div_assoc, div_le_iff₀ hk]
    have h3 : l * (w * F * (6 * C)) ≤ l * √(k : ℝ) := by rw [← hN]; linarith
    linarith [le_of_mul_le_mul_left h3 hl]
  refine ⟨a, 1 - w * bI k l r₀ σ, w, ha, hw0, by linarith, ?_, ?_, by ring, hlo, hu⟩
  · linarith [mul_nonneg hw0.le hB0]
  · rw [hA, hwA]; ring

/-! ### Curvature bounds -/

omit [NeZero k] in
theorem H0_bounds (hab : a ≤ b) (hb1 : b ≤ 1) :
    a • (1 : Mat (k + 1)) ≤ H0 k a b ∧ H0 k a b ≤ (1 : ℝ) • (1 : Mat (k + 1)) := by
  have hsm (c : ℝ) : (c • (1 : Mat (k + 1))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hh (c : ℝ) (v : Fin (k + 1) → ℝ) : v ⬝ᵥ (c • (1 : Mat (k + 1))) *ᵥ v =
      c * ((WithLp.toLp 2 v : Vec (k + 1)) 0 ^ 2 + q (WithLp.toLp 2 v) (WithLp.toLp 2 v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec, ← norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hq (v : Fin (k + 1) → ℝ) : v ⬝ᵥ H0 k a b *ᵥ v =
      a * (WithLp.toLp 2 v : Vec (k + 1)) 0 ^ 2 + b * q (WithLp.toLp 2 v) (WithLp.toLp 2 v) :=
    H0_quad (WithLp.toLp 2 v)
  refine ⟨le_of_quad (hsm _) H0_isSymm fun v => ?_, le_of_quad H0_isSymm (hsm _) fun v => ?_⟩
  · rw [hq, hh]
    nlinarith [mul_le_mul_of_nonneg_right hab (q_nonneg (WithLp.toLp 2 v : Vec (k + 1)))]
  · rw [hq, hh]
    nlinarith [mul_le_mul_of_nonneg_right hb1 (q_nonneg (WithLp.toLp 2 v : Vec (k + 1))),
      mul_le_mul_of_nonneg_right (hab.trans hb1)
        (sq_nonneg ((WithLp.toLp 2 v : Vec (k + 1)) 0))]

/-! ### The two Rayleigh quotients -/

/-- The matrix `diag(0, I / √k)`. -/
noncomputable def matX (k : ℕ) : Mat (k + 1) := Matrix.diagonal (Fin.cons 0 fun _ => 1 / √(k : ℝ))

/-- The vector `(τ / 2, 0)`. -/
noncomputable def vecU (k : ℕ) (τ : ℝ) : Vec (k + 1) := EuclideanSpace.single 0 (τ / 2)

/-- The vector field `2 u + X z`. -/
noncomputable def ray (τ : ℝ) (z : Vec (k + 1)) : Vec (k + 1) :=
  (2 : ℝ) • vecU k τ + act (matX k) z

omit [NeZero k] in
theorem act_matX (z : Vec (k + 1)) (i : Fin (k + 1)) :
    act (matX k) z i = (Fin.cons 0 fun _ => 1 / √(k : ℝ) : Fin (k + 1) → ℝ) i * z i := by
  change (matX k *ᵥ z.ofLp) i = _
  rw [matX, Matrix.mulVec_diagonal]

omit [NeZero k] in
theorem ray_zero (τ : ℝ) (z : Vec (k + 1)) : ray τ z 0 = τ := by
  rw [ray, PiLp.add_apply, act_matX, PiLp.smul_apply, vecU]
  simp; ring

omit [NeZero k] in
theorem ray_succ (τ : ℝ) (z : Vec (k + 1)) (i : Fin k) : ray τ z i.succ = z i.succ / √k := by
  rw [ray, PiLp.add_apply, act_matX, PiLp.smul_apply, vecU]
  simp [Fin.succ_ne_zero, div_eq_inv_mul]

omit [NeZero k] in
theorem q_ray (τ : ℝ) (z : Vec (k + 1)) : q z (ray τ z) = q z z / √k := by
  simp only [q, ray_succ, Finset.sum_div, mul_div_assoc]

omit [NeZero k] in
theorem q_ray_ray (τ : ℝ) (z : Vec (k + 1)) : q (ray τ z) (ray τ z) = q z z / k := by
  simp only [q, ray_succ, Finset.sum_div, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg k)]

omit [NeZero k] in
theorem D2_ray (τ : ℝ) (z : Vec (k + 1)) : D2 a b w l r₀ σ z (ray τ z) (ray τ z) =
    a * τ ^ 2 + b * (q z z / k) + w * (l * ph (arg l r₀ σ z) * (q z z / √k / rad z + σ * τ) ^ 2 +
      ph1 (arg l r₀ σ z) * (q z z / k / rad z - (q z z / √k) ^ 2 / rad z ^ 3)) := by
  simp only [D2, q_ray, q_ray_ray, ray_zero]; ring

omit [NeZero k] in
theorem q_int : Integrable (fun z : Vec (k + 1) => q z z) (stdG (k + 1)) := by
  unfold q; exact integrable_finsetSum _ fun i _ => integrable_entry_mul _ _

omit [NeZero k] in
theorem q_integral : ∫ z : Vec (k + 1), q z z ∂stdG (k + 1) = k := by
  unfold q
  rw [integral_finsetSum _ fun i _ => integrable_entry_mul i.succ i.succ]
  simp [integral_entry_mul]

omit [NeZero k] in
theorem matX_transpose : (matX k)ᵀ = matX k := Matrix.diagonal_transpose _

theorem frobSq_matX : frobSq (matX k) = 1 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have h (i : Fin (k + 1)) : ∑ j, matX k i j ^ 2 =
      (Fin.cons 0 fun _ => 1 / √(k : ℝ) : Fin (k + 1) → ℝ) i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [matX, Matrix.diagonal_apply_eq]
    · intro j _ hj; rw [matX, Matrix.diagonal_apply_ne _ hj.symm]; simp
    · simp
  rw [frobSq, Finset.sum_congr rfl fun i _ => h i, Fin.sum_univ_succ]
  simp [hk]

/-- Both Rayleigh quotients in explicit form. -/
theorem rayleigh (hl : l ≠ 0) (hU : UniformCurvature (pot (k := k) a b w l r₀ σ m))
    (ho : IsOptimal (pot (k := k) a b w l r₀ σ m) (0, 1)) (τ : ℝ) {I : ℝ}
    (hI : I = ∫ z : Vec (k + 1), D2 a b w l r₀ σ z (ray τ z) (ray τ z) ∂stdG (k + 1)) :
    gammaStar (pot (k := k) a b w l r₀ σ m) * (τ ^ 2 / 4 + 1 / 2) ≤ I / 4 + 1 / 4 ∧
      I / 4 + 1 / 4 ≤ lambdaStar (pot (k := k) a b w l r₀ σ m) * (τ ^ 2 / 4 + 1 / 2) := by
  have h1 := Lstar_quadratic hU ho (Tan.mk (vecU k τ) (matX k))
  have h2 := Lstar_rayleigh hU ho (Tan.mk (vecU k τ) (matX k))
  have h3 : ‖Tan.mk (vecU k τ) (matX k)‖ ^ 2 = τ ^ 2 / 4 + 1 / 2 := by
    rw [Tan.norm_sq, Tan.vec_mk, Tan.mat_mk matX_transpose, frobSq_matX, vecU]
    simp [div_pow]; ring
  have h4 (z : Vec (k + 1)) : inner ℝ (ray τ z) (act (hess (pot a b w l r₀ σ m) z) (ray τ z)) =
      D2 a b w l r₀ σ z (ray τ z) (ray τ z) := by
    rw [← fderiv_fderiv_pot (m := m) _ _ _ hl, hess_bilin, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Tan.vec_mk, Tan.mat_mk matX_transpose, frobSq_matX] at h1
  have h5 : ∫ z : Vec (k + 1), inner ℝ ((2 : ℝ) • vecU k τ + act (matX k) z)
      (act (hess (pot a b w l r₀ σ m) z) ((2 : ℝ) • vecU k τ + act (matX k) z)) ∂stdG (k + 1) = I := by
    rw [hI]; exact integral_congr_ae (.of_forall h4)
  rw [h5] at h1
  rwa [h1, h3] at h2

/-- The profile `g(v) = (v² - k) / (√k v)` of the second trial vector. -/
noncomputable def gg (k : ℕ) (v : ℝ) : ℝ := (v ^ 2 - k) / √k / v

omit [NeZero k] in
theorem gg_rad (z : Vec (k + 1)) : q z z / √k / rad z = gg k (rad z) := by
  rw [gg, rad_sq, add_sub_cancel_left]

/-- `|g(v) - g(r₀)| ≤ 2 |v - r₀| / √k` for `v, r₀ ≥ √k`. -/
theorem gg_lip {v : ℝ} (h1 : √(k : ℝ) ≤ v) (h2 : √(k : ℝ) ≤ r₀) :
    (gg k v - gg k r₀) ^ 2 ≤ 4 / k * (v - r₀) ^ 2 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hkk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hv : 0 < v := hk.trans_le h1
  have hr : 0 < r₀ := hk.trans_le h2
  have e : gg k v - gg k r₀ = (v - r₀) * ((1 + k / (v * r₀)) / √k) := by
    rw [gg, gg]; field_simp; ring
  have h3 : k / (v * r₀) ≤ 1 := by
    rw [div_le_one (by positivity), ← hkk, sq]; exact mul_le_mul h1 h2 hk.le hv.le
  have h4 : 0 ≤ k / (v * r₀) := by positivity
  rw [e, mul_pow, div_pow, hkk, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (by nlinarith) hk0.le

omit [NeZero k] in
theorem Data.big_k (D : Data k l r₀ σ s C c F) : 64 ≤ (k : ℝ) ∧ √(k : ℝ) ≤ r₀ := by
  have h1 : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have h2 : 64 ≤ (k : ℝ) := by nlinarith [D.k8]
  exact ⟨h2, Real.sqrt_le_iff.2 ⟨D.r0.le, by linarith [D.r1]⟩⟩

omit [NeZero k] in
theorem Data.gg_bounds (D : Data k l r₀ σ s C c F) : 1 / 4 ≤ gg k r₀ ∧ gg k r₀ ≤ 3 := by
  obtain ⟨hk64, hr0⟩ := D.big_k
  have hk : 0 < √(k : ℝ) := by linarith [D.k8]
  have hkk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hr := D.r0
  have h1 : r₀ ≤ 2 * √(k : ℝ) := abs_le_of_sq_le_sq' (by nlinarith [D.r2]) (by positivity) |>.2
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have h3 := mul_le_mul_of_nonneg_left hr0 hk.le
  rw [gg, div_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [D.r1, D.r2]

end ShellExampleAux

end FisherRaoGVI
