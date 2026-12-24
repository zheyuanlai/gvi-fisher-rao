module

public import FisherRaoGVI.Existence
public import FisherRaoGVI.KL
public import FisherRaoGVI.Kappa
public import FisherRaoGVI.LocalSpectral
public import FisherRaoGVI.ShellPotential
public import FisherRaoGVI.Stein
public import FisherRaoGVI.Taylor
public import Mathlib.Tactic

/-! # Appendix D.4: curvature, conditioning and extreme Rayleigh quotients of the shell potential -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

open ShellExampleAux ShellPotentialAux

namespace ShellSpectralAux

variable {k : ℕ} [NeZero k] {h σ : ℝ}

/-! ### Curvature -/

section curvature
variable {a w l r₀ m : ℝ}

/-- Upper bound relative to `H₀ = diag(a, I / 2)`, by weighted Cauchy-Schwarz. -/
theorem D2_upper' (hw : 0 ≤ w) (hl : 0 ≤ l) (ha : 0 < a) (θ v : Vec (k + 1)) :
    D2 a (1 / 2) w l r₀ σ θ v v ≤
      (1 + w * (l * (2 + σ ^ 2 / a) + 4 / √k)) * (a * v 0 ^ 2 + 1 / 2 * q v v) := by
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  have hq := q_nonneg v
  have h1 : ph1 (arg l r₀ σ θ) * (q v v / rad θ - q θ v * q θ v / rad θ ^ 3) ≤ 2 * (q v v / √k) :=
    mul_le_mul (ph1_le _) (radial_le θ v) (radial_nonneg θ v) zero_le_two
  have h1' : 2 * (q v v / √k) ≤ 4 / √k * (a * v 0 ^ 2 + 1 / 2 * q v v) := by
    have : 0 ≤ 4 / √k * (a * v 0 ^ 2) := by positivity
    calc _ = 4 / √k * (1 / 2 * q v v) := by ring
      _ ≤ _ := by linarith
  have h2 : (q θ v / rad θ + σ * v 0) ^ 2 ≤ (2 + σ ^ 2 / a) * (a * v 0 ^ 2 + 1 / 2 * q v v) := by
    set A := q θ v / rad θ
    have e1 : (2 + σ ^ 2 / a) * (a * v 0 ^ 2 + 1 / 2 * A ^ 2) - (A + σ * v 0) ^ 2 =
        (σ * A - 2 * a * v 0) ^ 2 / (2 * a) := by field_simp; ring
    have e2 : 0 ≤ (σ * A - 2 * a * v 0) ^ 2 / (2 * a) := by positivity
    have e3 := mul_le_mul_of_nonneg_left (proj_sq_le θ v) (by positivity : 0 ≤ 2 + σ ^ 2 / a)
    linarith
  have h3 : l * (ph (arg l r₀ σ θ) * (q θ v / rad θ + σ * v 0) ^ 2) ≤
      l * ((2 + σ ^ 2 / a) * (a * v 0 ^ 2 + 1 / 2 * q v v)) :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg _) (ph_le_one _)).trans h2) hl
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 (h1.trans h1')) hw
  simp only [D2]
  linarith

theorem pot_bounds' (hw : 0 ≤ w) (hl : 0 < l) (ha : 0 < a) (θ : Vec (k + 1)) :
    H0 k a (1 / 2) ≤ hess (pot a (1 / 2) w l r₀ σ m) θ ∧
      hess (pot a (1 / 2) w l r₀ σ m) θ ≤
        (1 + w * (l * (2 + σ ^ 2 / a) + 4 / √k)) • H0 k a (1 / 2) := by
  have hq (v : Fin (k + 1) → ℝ) : v ⬝ᵥ hess (pot a (1 / 2) w l r₀ σ m) θ *ᵥ v =
      D2 a (1 / 2) w l r₀ σ θ (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
    rw [← fderiv_fderiv_pot (m := m) _ _ _ hl.ne', hess_bilin]
  have hh (v : Fin (k + 1) → ℝ) : v ⬝ᵥ (H0 k a (1 / 2)) *ᵥ v =
      a * (WithLp.toLp 2 v : Vec (k + 1)) 0 ^ 2 +
        1 / 2 * q (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
    rw [← H0_quad]
  refine ⟨le_of_quad H0_isSymm (hess_pot_isSymm hl.ne' θ) fun v => ?_,
    le_of_quad (hess_pot_isSymm hl.ne' θ)
      (by rw [Matrix.IsSymm, Matrix.transpose_smul, H0_isSymm]) fun v => ?_⟩
  · rw [hq, hh]; exact D2_lower hw hl.le _ _
  · rw [hq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hh]; exact D2_upper' hw hl.le ha _ _

/-- The upper curvature constant relative to `H₀`. -/
noncomputable def Gam (k : ℕ) (a w l σ : ℝ) : ℝ := 1 + w * (l * (2 + σ ^ 2 / a) + 4 / √k)

theorem pot_curvature' (hw : 0 ≤ w) (hl : 0 < l) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    Normalized (pot (k := k) a (1 / 2) w l r₀ σ m) a (Gam k a w l σ) ∧
      UniformCurvature (pot (k := k) a (1 / 2) w l r₀ σ m) ∧
      kappaAff (pot (k := k) a (1 / 2) w l r₀ σ m) ≤ Gam k a w l σ := by
  have hΓ1 : 1 ≤ Gam k a w l σ := by
    rw [Gam]; have : 0 ≤ w * (l * (2 + σ ^ 2 / a) + 4 / √k) := by positivity
    linarith
  have h1 := pot_bounds' (k := k) (r₀ := r₀) (σ := σ) (m := m) hw hl ha
  rw [← Gam] at h1
  obtain ⟨h2, h3⟩ := H0_bounds (k := k) ha2 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h4 : Gam k a w l σ • H0 k a (1 / 2) ≤ Gam k a w l σ • (1 : Mat (k + 1)) := by
    rw [Matrix.le_iff, ← smul_sub]
    rw [one_smul] at h3
    exact (Matrix.le_iff.1 h3).smul (by linarith)
  have hN : Normalized (pot (k := k) a (1 / 2) w l r₀ σ m) a (Gam k a w l σ) :=
    ⟨by exact_mod_cast contDiff_infty.1 pot_contDiff 2, ha, by linarith,
      fun θ => ⟨h2.trans (h1 θ).1, (h1 θ).2.trans h4⟩⟩
  have hU : UniformCurvature (pot (k := k) a (1 / 2) w l r₀ σ m) :=
    ⟨hN.contDiff, a, _, hN.pos, hN.le, fun θ => by simpa using hN.bounds θ⟩
  have hQ : (H0 k a (1 / 2)).PosDef := H0_posDef ha (by norm_num)
  refine ⟨hN, hU, (kappaAff_le hU hQ.inv).trans ?_⟩
  simpa using kappaRel_le hU hQ one_pos fun θ => by rw [one_smul]; exact h1 θ

omit [NeZero k] in
/-- The best constants of a uniformly convex potential as quadratic-form bounds. -/
theorem best {V : Vec (k + 1) → ℝ} (hU : UniformCurvature V) (θ v : Vec (k + 1)) :
    alphaRel V 1 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) θ v v ∧
      fderiv ℝ (fderiv ℝ V) θ v v ≤ betaRel V 1 * ‖v‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hU Matrix.PosDef.one
  have hN : Normalized V (alphaRel V 1) (betaRel V 1) :=
    ⟨hU.contDiff, h2, h3, fun θ => by simpa using h1 θ⟩
  exact ⟨TaylorAux.quad_lower hN θ v, TaylorAux.quad_upper hN θ v⟩

/-- `α_⋆ = a`, attained where the shell is inactive. -/
theorem alpha_eq (hw : 0 ≤ w) (hl : 0 < l) (ha : 0 < a) (ha2 : a ≤ 1 / 2) (hσ : 0 < σ) :
    alphaRel (pot (k := k) a (1 / 2) w l r₀ σ m) 1 = a := by
  obtain ⟨hN, hU, -⟩ := pot_curvature' (k := k) (r₀ := r₀) (σ := σ) (m := m) hw hl ha ha2
  refine le_antisymm ?_ ?_
  · let M : ℝ := (1 / l + |√(k : ℝ) - r₀|) / σ
    let θ : Vec (k + 1) := EuclideanSpace.single 0 (-M)
    have h0 : θ 0 = -M := by simp [θ]
    have hq : q θ θ = 0 := by simp [θ, q, Fin.succ_ne_zero]
    have hA : arg l r₀ σ θ ≤ -1 := by
      rw [arg, rad, hq, add_zero, h0]
      have h1 : σ * -M = -(1 / l + |√(k : ℝ) - r₀|) := by simp only [M]; field_simp
      rw [h1]
      have h2 : √(k : ℝ) - r₀ + -(1 / l + |√(k : ℝ) - r₀|) ≤ -(1 / l) := by
        linarith [le_abs_self (√(k : ℝ) - r₀)]
      refine (mul_le_mul_of_nonneg_left h2 hl.le).trans_eq ?_
      field_simp
    have h1 := (best hU θ (EuclideanSpace.single 0 1)).1
    rw [fderiv_fderiv_pot _ _ _ hl.ne'] at h1
    have h2 : 1 ≤ |arg l r₀ σ θ| := by rw [abs_of_nonpos (by linarith)]; linarith
    simpa [D2, ph_zero h2, ph1_zero hA, q_zero] using h1
  · refine le_csSup ⟨Gam k a w l σ, fun x hx => ?_⟩ fun θ => by simpa using (hN.bounds θ).1
    have := (hx 0).trans (by simpa using (hN.bounds 0).2)
    rw [inv_one] at this
    exact le_of_smul Matrix.PosDef.one this

/-- The rank-one term at `x = 0`, `r(y) = r₀` bounds `β_⋆` from below. -/
theorem beta_ge (hh : 0 ≤ h) (hw : 0 ≤ w) (hl : 0 < l) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    w * l / 2 ≤ betaRel (pot (k := k) a (1 / 2) w l (shellRadius k h) σ m) 1 := by
  obtain ⟨-, hU, -⟩ := pot_curvature' (k := k) (r₀ := shellRadius k h) (σ := σ) (m := m) hw hl ha
    ha2
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  let i0 : Fin k := ⟨0, NeZero.pos k⟩
  let θ : Vec (k + 1) := EuclideanSpace.single i0.succ √(k + h)
  have h0 : θ 0 = 0 := by simp [θ, (Fin.succ_ne_zero i0).symm]
  have hn : ‖θ‖ ^ 2 = k + h := by
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hq : q θ θ = k + h := by rw [q_eq, h0, hn]; ring
  have hr : rad θ = shellRadius k h := by rw [rad, hq, shellRadius]; congr 1; ring
  have hA : arg l (shellRadius k h) σ θ = 0 := by rw [arg, hr, h0]; ring
  have h1 := (best hU θ θ).2
  rw [fderiv_fderiv_pot _ _ _ hl.ne', hn] at h1
  have h2 : w * (l * ((k + h) / shellRadius k h) ^ 2) ≤
      D2 a (1 / 2) w l (shellRadius k h) σ θ θ θ := by
    have p1 := mul_nonneg (ph1_nonneg (arg l (shellRadius k h) σ θ)) (radial_nonneg θ θ)
    have p2 := mul_nonneg hw p1
    simp only [D2, hA, ph_one (show |(0 : ℝ)| ≤ 1 / 2 by norm_num), h0, hr, hq] at p2 ⊢
    nlinarith
  have h3 : (k + h) / 2 ≤ ((k + h) / shellRadius k h) ^ 2 := by
    rw [div_pow, radius_sq hh, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h4 : w * l / 2 * (k + h) ≤ betaRel (pot (k := k) a (1 / 2) w l (shellRadius k h) σ m) 1 *
      (k + h) := by
    calc _ = w * (l * ((k + h) / 2)) := by ring
      _ ≤ _ := by gcongr
      _ ≤ _ := h2.trans h1
  exact le_of_mul_le_mul_right h4 (by positivity)

end curvature

/-! ### Second moments over the shell -/

section moments
variable {l r₀ : ℝ}

omit [NeZero k] in
theorem ind_entry_int (i j : Fin (k + 1)) :
    Integrable (fun z => ind (arg l r₀ σ z) * (z i * z j)) (stdG (k + 1)) := by
  refine (integrable_entry_mul i j).norm.mono' ?_ (.of_forall fun z => ?_)
  · exact ((ind_measurable.comp arg_continuous.measurable).mul
      (by fun_prop : Continuous fun z : Vec (k + 1) => z i * z j).measurable).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (ind_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ind_le_one _)

omit [NeZero k] in
/-- Reflections kill the mixed second moments. -/
theorem ind_mixed {i j : Fin (k + 1)} (hij : i ≠ j) :
    ∫ z, ind (arg l r₀ σ z) * (z i * z j) ∂stdG (k + 1) = 0 := by
  have key (i : Fin k) (j : Fin (k + 1)) (h : j ≠ i.succ) :
      ∫ z, ind (arg l r₀ σ z) * (z i.succ * z j) ∂stdG (k + 1) = 0 := by
    refine integral_odd i fun θ => ?_
    obtain ⟨-, -, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (flip_inv i θ)
    simp only [h3, flip_apply, if_true, if_neg h]; ring
  induction i using Fin.cases with
  | succ i => exact key i j hij.symm
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      rw [← key j 0 hij]
      exact integral_congr_ae (.of_forall fun z => by simp only; ring)

/-- By exchangeability every second moment is at most `m`. -/
theorem ind_diag {m : ℝ}
    (h0 : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * (z 0 * z 0) ∂stdG (k + 1) ≤ m)
    (h1 : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * q z z ∂stdG (k + 1) ≤ k * m) (i : Fin (k + 1)) :
    ∫ z, ind (arg l r₀ σ z) * (z i * z i) ∂stdG (k + 1) ≤ m := by
  induction i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
    have hs (j : Fin k) : ∫ z, ind (arg l r₀ σ z) * (z j.succ * z j.succ) ∂stdG (k + 1) =
        ∫ z, ind (arg l r₀ σ z) * (z i.succ * z i.succ) ∂stdG (k + 1) := by
      rw [← integral_isometry (swp i.succ j.succ)
        (fun z => ind (arg l r₀ σ z) * (z i.succ * z i.succ))]
      congr 1; ext θ
      obtain ⟨-, -, h3⟩ := invariant (l := l) (r₀ := r₀) (σ := σ) _ (swp_inv i j θ)
      simp only [h3, swp_apply, Equiv.swap_apply_left]
    have e : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * q z z ∂stdG (k + 1) =
        k * ∫ z, ind (arg l r₀ σ z) * (z i.succ * z i.succ) ∂stdG (k + 1) := by
      simp only [q, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => ind_entry_int j.succ j.succ,
        Finset.sum_congr rfl fun j _ => hs j]
      simp
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 hk0

/-- `E[1_shell ‖X Z‖²] ≤ m ‖X‖_F²`. -/
theorem ind_act {m : ℝ} (h0 : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * (z 0 * z 0) ∂stdG (k + 1) ≤ m)
    (h1 : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * q z z ∂stdG (k + 1) ≤ k * m) (X : Mat (k + 1)) :
    ∫ z, ind (arg l r₀ σ z) * ‖act X z‖ ^ 2 ∂stdG (k + 1) ≤ m * frobSq X := by
  have e (z : Vec (k + 1)) : ind (arg l r₀ σ z) * ‖act X z‖ ^ 2 =
      ∑ i, ∑ j, ∑ n, X i j * X i n * (ind (arg l r₀ σ z) * (z j * z n)) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SteinAux.act_apply, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [e]
  have hi (i j n : Fin (k + 1)) := (ind_entry_int (l := l) (r₀ := r₀) (σ := σ) j n).const_mul
    (X i j * X i n)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun n _ => hi i j n, frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun n _ => hi i j n, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun n _ => hi i j n, Finset.sum_eq_single j]
  · rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left (ind_diag h0 h1 j) (mul_self_nonneg (X i j))
    linarith
  · intro n _ hn
    rw [integral_const_mul, ind_mixed hn.symm, mul_zero]
  · simp

end moments

/-! ### The quadratic form of `ℒ_⋆` -/

section rayleigh
variable {a b w l r₀ m : ℝ}

theorem quadratic (hl : l ≠ 0) (hU : UniformCurvature (pot (k := k) a b w l r₀ σ m))
    (ho : IsOptimal (pot (k := k) a b w l r₀ σ m) (0, 1)) (ξ : Tan (k + 1)) :
    inner ℝ (Lstar (pot (k := k) a b w l r₀ σ m) ξ) ξ =
      (∫ z, D2 a b w l r₀ σ z ((2 : ℝ) • ξ.vec + act ξ.mat z) ((2 : ℝ) • ξ.vec + act ξ.mat z)
        ∂stdG (k + 1)) / 4 + frobSq ξ.mat / 4 := by
  rw [Lstar_quadratic hU ho]
  congr 2
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [← fderiv_fderiv_pot (m := m) _ _ _ hl, hess_bilin, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The quadratic form on `(τ/2, 0, X_k)`. -/
theorem quadratic_ray (hl : 0 < l)
    (hU : UniformCurvature (pot (k := k) a b w l r₀ σ m))
    (ho : IsOptimal (pot (k := k) a b w l r₀ σ m) (0, 1)) (τ : ℝ) :
    inner ℝ (Lstar (pot (k := k) a b w l r₀ σ m) (Tan.mk (vecU k τ) (matX k)))
        (Tan.mk (vecU k τ) (matX k)) =
      a * τ ^ 2 / 4 + b / 4 + 1 / 4 +
        w * (∫ z : Vec (k + 1), l * ph (arg l r₀ σ z) * (gg k (rad z) + σ * τ) ^ 2
          ∂stdG (k + 1)) / 4 +
        w * (∫ z : Vec (k + 1), ph1 (arg l r₀ σ z) * (q z z / rad z ^ 3) ∂stdG (k + 1)) / 4 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hkk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hr (θ : Vec (k + 1)) : rad θ ≠ 0 := (rad_pos θ).ne'
  have e (z : Vec (k + 1)) (a b w : ℝ) : D2 a b w l r₀ σ z (ray τ z) (ray τ z) =
      (a * τ ^ 2 + b * (q z z / k)) + w * (l * ph (arg l r₀ σ z) * (gg k (rad z) + σ * τ) ^ 2 +
        ph1 (arg l r₀ σ z) * (q z z / rad z ^ 3)) := by
    have e1 : q z z / k / rad z - (q z z / √k) ^ 2 / rad z ^ 3 = q z z / rad z ^ 3 := by
      have h2 : (k : ℝ) = rad z ^ 2 - q z z := by rw [rad_sq]; ring
      have := hr z
      rw [div_pow, hkk]
      field_simp
      linear_combination (-(q z z)) * h2
    rw [D2_ray, gg_rad, e1]
  have i3 : Integrable (fun z : Vec (k + 1) => ph1 (arg l r₀ σ z) * (q z z / rad z ^ 3))
      (stdG (k + 1)) := by
    have c1 := rad_continuous (k := k)
    have c3 : Continuous fun θ : Vec (k + 1) => ph1 (arg l r₀ σ θ) :=
      ph1_continuous.comp arg_continuous
    have c4 : Continuous fun θ : Vec (k + 1) => q θ θ := q_contDiff.continuous
    refine .of_bound (c3.mul (c4.div (c1.pow 3) fun θ => pow_ne_zero 3 (hr θ))).aestronglyMeasurable
      (2 * (1 / √k)) (.of_forall fun z => ?_)
    have h0 := rad_pos z
    have h1 : 0 ≤ q z z / rad z ^ 3 := div_nonneg (q_nonneg z) (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (ph1_nonneg _) h1)]
    refine mul_le_mul (ph1_le _) ?_ h1 zero_le_two
    rw [div_le_div_iff₀ (by positivity) hk, one_mul]
    have h3 : q z z ≤ rad z ^ 2 := by rw [rad_sq]; linarith
    calc _ ≤ rad z ^ 2 * rad z := mul_le_mul h3 (rad_ge z) hk.le (sq_nonneg _)
      _ = _ := by ring
  have i0 : Integrable (fun z : Vec (k + 1) => ‖ray τ z‖ ^ 2) (stdG (k + 1)) :=
    KLAux.integrable_norm_sq_affine _ _
  have hc : Continuous (ray (k := k) τ) :=
    continuous_const.add (ExistenceAux.act_continuous _)
  have i2 : Integrable (fun z : Vec (k + 1) => l * ph (arg l r₀ σ z) * (gg k (rad z) + σ * τ) ^ 2)
      (stdG (k + 1)) := by
    have := (D2_int (r₀ := r₀) (σ := σ) le_rfl le_rfl zero_le_one hl.le hc i0).sub i3
    refine this.congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, e]; ring
  have i1 : Integrable (fun z : Vec (k + 1) => a * τ ^ 2 + b * (q z z / k)) (stdG (k + 1)) :=
    (integrable_const _).add ((q_int.div_const _).const_mul b)
  have i4 : Integrable (fun z : Vec (k + 1) => w * (l * ph (arg l r₀ σ z) *
      (gg k (rad z) + σ * τ) ^ 2 + ph1 (arg l r₀ σ z) * (q z z / rad z ^ 3))) (stdG (k + 1)) :=
    (i2.add i3).const_mul w
  rw [quadratic hl.ne' hU ho, Tan.vec_mk, Tan.mat_mk matX_transpose, frobSq_matX]
  have e2 : ∫ z : Vec (k + 1), D2 a b w l r₀ σ z ((2 : ℝ) • vecU k τ + act (matX k) z)
      ((2 : ℝ) • vecU k τ + act (matX k) z) ∂stdG (k + 1) = a * τ ^ 2 + b +
      w * (∫ z : Vec (k + 1), l * ph (arg l r₀ σ z) * (gg k (rad z) + σ * τ) ^ 2 ∂stdG (k + 1)) +
      w * (∫ z : Vec (k + 1), ph1 (arg l r₀ σ z) * (q z z / rad z ^ 3) ∂stdG (k + 1)) := by
    refine (integral_congr_ae (.of_forall fun z => e z a b w)).trans ?_
    rw [integral_add i1 i4, integral_const_mul, integral_add i2 i3,
      integral_add (integrable_const _) ((q_int.div_const _).const_mul b), integral_const_mul b,
      integral_div, q_integral, div_self hk0.ne']
    simp; ring
  rw [e2]; ring

/-- `‖(τ/2, 0, X_k)‖_⋆² = τ² / 4 + 1/2`. -/
theorem norm_ray (τ : ℝ) : ‖Tan.mk (vecU k τ) (matX k)‖ ^ 2 = τ ^ 2 / 4 + 1 / 2 := by
  rw [Tan.norm_sq, Tan.vec_mk, Tan.mat_mk matX_transpose, frobSq_matX, vecU]
  simp [div_pow]; ring

omit [NeZero k] in
/-- An upper bound for the quadratic form bounds `Λ_⋆`. -/
theorem lambda_le {V : Vec (k + 1) → ℝ} (hU : UniformCurvature V) (ho : IsOptimal V (0, 1)) {M : ℝ}
    (H : ∀ ξ : Tan (k + 1), inner ℝ (Lstar V ξ) ξ ≤ M * ‖ξ‖ ^ 2) : lambdaStar V ≤ M := by
  obtain ⟨ξ, hξ⟩ := (lambdaStar_isGreatest hU ho).1.exists_hasEigenvector
  have h1 := H ξ
  have h2 : Lstar V ξ = lambdaStar V • ξ := hξ.apply_eq_smul
  rw [h2, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos (norm_pos_iff.2 hξ.2) 2)

/-- Upper bound for the whole quadratic form from the second moments over the shell. -/
theorem quadratic_le (hl : 0 < l) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hw : 0 ≤ w)
    (hU : UniformCurvature (pot (k := k) a (1 / 2) w l r₀ σ m))
    (ho : IsOptimal (pot (k := k) a (1 / 2) w l r₀ σ m) (0, 1)) {M : ℝ}
    (hM : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) ∂stdG (k + 1) ≤ M)
    (h0 : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * (z 0 * z 0) ∂stdG (k + 1) ≤ M)
    (h1 : ∫ z : Vec (k + 1), ind (arg l r₀ σ z) * q z z ∂stdG (k + 1) ≤ k * M) (ξ : Tan (k + 1)) :
    inner ℝ (Lstar (pot (k := k) a (1 / 2) w l r₀ σ m) ξ) ξ ≤
      (2 + 2 * (w * (l * (2 + 2 * σ ^ 2) + 2 / √k) * M)) * ‖ξ‖ ^ 2 := by
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  obtain ⟨u, hu⟩ : ∃ u, u = (2 : ℝ) • ξ.vec := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ξ.mat := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = w * (l * (2 + 2 * σ ^ 2) + 2 / √k) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hF : 0 ≤ frobSq X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖ξ‖ ^ 2 = ‖ξ.vec‖ ^ 2 + frobSq X / 2 := by rw [Tan.norm_sq, hX]
  have hun : ‖u‖ ^ 2 = 4 * ‖ξ.vec‖ ^ 2 := by
    rw [hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; norm_num
  rw [quadratic hl.ne' hU ho, ← hu, ← hX, ← hL]
  have pw (z : Vec (k + 1)) : D2 a (1 / 2) w l r₀ σ z (u + act X z) (u + act X z) ≤
      ‖u + act X z‖ ^ 2 +
        L * (2 * ‖u‖ ^ 2 * ind (arg l r₀ σ z) + 2 * (ind (arg l r₀ σ z) * ‖act X z‖ ^ 2)) := by
    generalize hv : u + act X z = v
    have hq := q_nonneg v
    have hs := sq_nonneg (v 0)
    have hi := ind_nonneg (arg l r₀ σ z)
    have e1 : ‖v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖act X z‖ ^ 2 := by
      rw [← hv]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u (act X z)) 2
      nlinarith [sq_nonneg (‖u‖ - ‖act X z‖)]
    have e2 : (q z v / rad z + σ * v 0) ^ 2 ≤ (2 + 2 * σ ^ 2) * ‖v‖ ^ 2 := by
      rw [norm_sq_eq]
      nlinarith [proj_sq_le z v, sq_nonneg (q z v / rad z - σ * v 0), mul_nonneg (sq_nonneg σ) hq]
    have e3 : ph (arg l r₀ σ z) * (q z v / rad z + σ * v 0) ^ 2 ≤
        ind (arg l r₀ σ z) * ((2 + 2 * σ ^ 2) * ‖v‖ ^ 2) :=
      mul_le_mul (ph_le_ind _) e2 (sq_nonneg _) hi
    have e4 : ph1 (arg l r₀ σ z) * (q v v / rad z - q z v * q z v / rad z ^ 3) ≤
        2 * ind (arg l r₀ σ z) * (‖v‖ ^ 2 / √k) :=
      mul_le_mul (ph1_le_ind _) ((radial_le z v).trans
        (div_le_div_of_nonneg_right (q_le_norm v) hk.le)) (radial_nonneg z v) (by positivity)
    have e5 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e3 hl.le) e4) hw
    have e6 : w * (l * (ind (arg l r₀ σ z) * ((2 + 2 * σ ^ 2) * ‖v‖ ^ 2)) +
        2 * ind (arg l r₀ σ z) * (‖v‖ ^ 2 / √k)) = L * (ind (arg l r₀ σ z) * ‖v‖ ^ 2) := by
      rw [hL]; ring
    have e7 : L * (ind (arg l r₀ σ z) * ‖v‖ ^ 2) ≤
        L * (ind (arg l r₀ σ z) * (2 * ‖u‖ ^ 2 + 2 * ‖act X z‖ ^ 2)) := by gcongr
    have e8 : a * v 0 ^ 2 + 1 / 2 * q v v ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_eq]; nlinarith [mul_le_mul_of_nonneg_right ha1 hs]
    simp only [D2]
    linarith
  have j0 : Integrable (fun z => ‖u + act X z‖ ^ 2) (stdG (k + 1)) :=
    KLAux.integrable_norm_sq_affine _ _
  have j1 : Integrable (fun z : Vec (k + 1) => ind (arg l r₀ σ z)) (stdG (k + 1)) :=
    .of_bound (ind_measurable.comp arg_continuous.measurable).aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_of_nonneg (ind_nonneg _)]; exact ind_le_one _)
  have j2 : Integrable (fun z : Vec (k + 1) => ind (arg l r₀ σ z) * ‖act X z‖ ^ 2)
      (stdG (k + 1)) := by
    have := KLAux.integrable_norm_sq_affine (0 : Vec (k + 1)) X
    simp only [zero_add] at this
    refine this.mono' ((ind_measurable.comp arg_continuous.measurable).mul
      ((ExistenceAux.act_continuous X).norm.pow 2).measurable).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ind_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (ind_le_one _)
  have j3 : Integrable (fun z : Vec (k + 1) => L * (2 * ‖u‖ ^ 2 * ind (arg l r₀ σ z) +
      2 * (ind (arg l r₀ σ z) * ‖act X z‖ ^ 2))) (stdG (k + 1)) :=
    ((j1.const_mul (2 * ‖u‖ ^ 2)).add (j2.const_mul 2)).const_mul L
  have hv : Continuous fun z => u + act X z := continuous_const.add (ExistenceAux.act_continuous X)
  have I := integral_mono (D2_int (r₀ := r₀) (σ := σ) ha (by norm_num) hw hl.le hv j0)
    (j0.add j3) pw
  simp only [Pi.add_apply] at I
  rw [integral_add j0 j3, integral_norm_sq_affine, integral_const_mul,
    integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul] at I
  have I1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2 * ‖u‖ ^ 2)
  have I2 := ind_act h0 h1 X
  have hM0 : 0 ≤ M := (integral_nonneg fun z => ind_nonneg _).trans hM
  have I3 := mul_le_mul_of_nonneg_left
    (add_le_add I1 (mul_le_mul_of_nonneg_left I2 zero_le_two)) hL0
  rw [hun] at I I3
  rw [hn]
  have h5 : 0 ≤ L * M := mul_nonneg hL0 hM0
  nlinarith [mul_nonneg h5 hF, mul_nonneg h5 (sq_nonneg ‖ξ.vec‖), sq_nonneg ‖ξ.vec‖]

end rayleigh

/-! ### Assembly -/

/-- The scalar inequalities used below, with one constant `E`. -/
structure Nums (E : ℝ) (k : ℕ) (h σ : ℝ) : Prop where
  E1 : 1 ≤ E
  h1 : 1 ≤ h
  hk : h ≤ k
  σ0 : 0 < σ
  w0 : 0 < wt k h σ
  ω0 : 0 < hazard k h
  p0 : 0 < tailProb k h
  p1 : tailProb k h ≤ 1
  wω_up : wt k h σ * hazard k h * tailProb k h ≤ E * h
  wω_lo : h ≤ E * (wt k h σ * hazard k h * tailProb k h)
  w_up : wt k h σ * tailProb k h ≤ E * √k
  σ_up : h * σ ^ 2 ≤ E
  σ_lo : 1 ≤ E * (h * σ ^ 2)
  ω_lo : 1 ≤ E * hazard k h
  ω_lo' : h ≤ E * (hazard k h * √k)
  ratio : Comparable E (shellA k h σ / shellB k h σ) h
  r_up : shellRadius k h ≤ E * √k
  mass : Mass E k h σ
  rad_good : ∀ θ ∈ good k (hazard k h) (shellRadius k h) σ, 6 / 5 * √(k : ℝ) ≤ rad θ

variable {k : ℕ} [NeZero k] {h σ : ℝ}

theorem exists_nums {c : ℝ} (hc : 1 ≤ c) : ∃ ε E : ℝ, 0 < ε ∧ 1 ≤ E ∧
    ∀ (k : ℕ) [NeZero k] (l h : ℝ), RadialBounds c k l h → 100 * c ^ 4 ≤ k → 1 ≤ l → l ≤ ε * k →
      (∃ σ, ShellTuned k h σ) ∧
        ∀ σ, ShellTuned k h σ → Comparable E (σ ^ 2) h⁻¹ ∧ Nums E k h σ := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_params hc
  have hcb := cb_pos
  have hc0 : 0 < c := by linarith
  have hKb : 1 ≤ Kb c K := by rw [Kb]; linarith [(by positivity : 0 ≤ 8 * c * K / cb)]
  have hKb0 : 0 < Kb c K := by linarith
  have hC : 0 < 4 * K * Kb c K * c := by positivity
  have hcKb : 0 < 4 * c * Kb c K := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = K + 4 * c * Kb c K + 4 * K * Kb c K * c + c ^ 2 + c := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by linarith
  refine ⟨ε, E, hε, hE1, fun k _ l h R hk hl hlk => ?_⟩
  obtain ⟨D, M, σ₀, T₀, -⟩ := H k l h R hk hl hlk
  refine ⟨⟨σ₀, T₀⟩, fun σ T => ?_⟩
  have hh := R.h_pos
  have M1 := M σ T.pos.le T.small
  have HB := mass_B hK M1 D T.pos.le T.small
  have hp := R.tail_pos
  have hω := hazard_pos (k := k) hh.le
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hB := shellB_pos (k := k) hh.le σ
  have hZ := Zb_pos
  have hw : 0 < wt k h σ := by rw [wt]; positivity
  have hww : wt k h σ * (2 * shellB k h σ * Zb) = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨b1, b2⟩ := HB
  have b1' : tailProb k h ≤ Kb c K * (shellB k h σ * √k) := by
    rw [div_div, div_le_iff₀ (by positivity)] at b1; linarith
  have b2' : shellB k h σ * √k ≤ Kb c K * tailProb k h := by
    rw [← mul_div_assoc, le_div_iff₀ hx] at b2; exact b2
  have hwB : wt k h σ * shellB k h σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left one_le_Zb (mul_pos hw hB).le
    nlinarith
  have hwB' : 1 ≤ 4 * (wt k h σ * shellB k h σ) := by
    have := mul_le_mul_of_nonneg_left Zb_le (mul_pos hw hB).le
    nlinarith
  have w_up : wt k h σ * tailProb k h ≤ Kb c K * √k := by
    calc _ ≤ wt k h σ * (Kb c K * (shellB k h σ * √k)) := by gcongr
      _ = Kb c K * √k * (wt k h σ * shellB k h σ) := by ring
      _ ≤ Kb c K * √k * 1 := by gcongr
      _ = _ := mul_one _
  have w_lo : √(k : ℝ) ≤ 4 * Kb c K * (wt k h σ * tailProb k h) := by
    calc _ ≤ √(k : ℝ) * (4 * (wt k h σ * shellB k h σ)) := le_mul_of_one_le_right hx.le hwB'
      _ = 4 * wt k h σ * (shellB k h σ * √k) := by ring
      _ ≤ 4 * wt k h σ * (Kb c K * tailProb k h) := by gcongr
      _ = _ := by ring
  obtain ⟨o1, o2⟩ := R.hazard_scale
  have o1' : h ≤ c * (hazard k h * √k) := by
    rw [div_div, div_le_iff₀ (by positivity)] at o1; linarith
  have o2' : hazard k h * √k ≤ c * h := by
    rw [← mul_div_assoc, le_div_iff₀ hx] at o2; exact o2
  have s0 : (0 : ℝ) < σ ^ 2 := pow_pos T.pos 2
  have hr := mass_ratio hK R D (mass_A hK M1 D) ⟨b1, b2⟩
  have hr0 : 0 < 2 * K * Kb c K * c := by positivity
  -- the tuning forces `σ² ≍ h⁻¹`
  obtain ⟨s1, s2⟩ : Comparable (4 * K * Kb c K * c) (σ ^ 2) h⁻¹ := by
    obtain ⟨r1, r2⟩ := hr
    rw [div_le_iff₀ hr0] at r1
    have hq : 1 / (4 * h) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith [D.h1])
    have hq0 : 0 < 1 / (4 * h) := by positivity
    have t : σ ^ 2 * (shellA k h σ / shellB k h σ) = 2 * (1 - 1 / (4 * h)) := by
      rw [← mul_div_assoc, T.tuned, mul_div_assoc, div_self hB.ne', mul_one]
    constructor
    · rw [div_le_iff₀ hC, inv_eq_one_div, div_le_iff₀ hh]
      have := mul_le_mul_of_nonneg_left r2 s0.le
      rw [t] at this
      linarith
    · rw [← div_eq_mul_inv, le_div_iff₀ hh]
      have := mul_le_mul_of_nonneg_left r1 s0.le
      calc _ ≤ σ ^ 2 * (shellA k h σ / shellB k h σ) * (2 * K * Kb c K * c) := by linarith
        _ ≤ 2 * (2 * K * Kb c K * c) := by rw [t]; gcongr; linarith
        _ = _ := by ring
  have hE2 : Kb c K ≤ E := by nlinarith
  refine ⟨comp_mono hC (by linarith) (inv_nonneg.2 hh.le) ⟨s1, s2⟩,
    ⟨hE1, D.h1, D.hk, T.pos, hw, hω, hp, measureReal_le_one, ?_, ?_,
      w_up.trans (by gcongr), ?_, ?_, ?_, ?_, comp_mono hr0 (by linarith) hh.le hr, ?_,
      ⟨M1.int, M1.upper.trans ?_, le_trans ?_ M1.lower⟩,
      fun θ hθ => (D.rad_good T.pos.le T.small hθ).1⟩⟩
  · calc _ = wt k h σ * tailProb k h * hazard k h := by ring
      _ ≤ Kb c K * √k * hazard k h := by gcongr
      _ = Kb c K * (hazard k h * √k) := by ring
      _ ≤ Kb c K * (c * h) := by gcongr
      _ = c * Kb c K * h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hh.le
  · calc _ ≤ c * (hazard k h * √k) := o1'
      _ ≤ c * (hazard k h * (4 * Kb c K * (wt k h σ * tailProb k h))) := by gcongr
      _ = 4 * c * Kb c K * (wt k h σ * hazard k h * tailProb k h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc _ ≤ h * (4 * K * Kb c K * c * h⁻¹) := by gcongr
      _ = 4 * K * Kb c K * c := by field_simp
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ hC] at s1
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * (σ ^ 2 * (4 * K * Kb c K * c)) := by gcongr
      _ = 4 * K * Kb c K * c * (h * σ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have := D.ω_lo
    rw [div_le_iff₀ hc2] at this
    calc _ ≤ c ^ 2 * hazard k h := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hω.le
  · exact o1'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact D.r_up.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  · exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  · exact div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)

theorem gg_bounds (h1 : 1 ≤ h) (hk : h ≤ k) :
    1 / 2 ≤ gg k (shellRadius k h) ∧ gg k (shellRadius k h) ≤ 2 := by
  have hh : 0 ≤ h := by linarith
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hr := radius_pos (k := k) hh
  have hr2 := radius_sq (k := k) hh
  have e1 : shellRadius k h ≤ 2 * √(k : ℝ) :=
    abs_le_of_sq_le_sq' (by rw [hr2, mul_pow, hxx]; linarith) (by positivity) |>.2
  have e2 := (radius_gt (k := k) hh).le
  have e3 : √(k : ℝ) * shellRadius k h ≤ √(k : ℝ) * (2 * √k) := by gcongr
  have e4 : √(k : ℝ) * √k ≤ √(k : ℝ) * shellRadius k h := by gcongr
  rw [gg, div_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), hr2]
  constructor <;> nlinarith

/-- The conclusions with explicit constants in `E`. -/
structure Concl (E : ℝ) (k : ℕ) (h σ : ℝ) : Prop where
  curvature : UniformCurvature (shellV k h σ)
  optimal : IsOptimal (shellV k h σ) (0, 1)
  alpha : alphaRel (shellV k h σ) 1 = 1 / (4 * h)
  beta : Comparable (11 * E ^ 2) (betaRel (shellV k h σ) 1) (h / tailProb k h)
  kappa_aff : Comparable (11 * E ^ 2) (kappaAff (shellV k h σ)) (h / tailProb k h)
  gamma_lo : 1 / (4 * h) ≤ gammaStar (shellV k h σ)
  norm_up : ‖Tan.mk (shellDir k h σ) (shellX k)‖ ^ 2 ≤ 2 * E * h
  norm_lo : h / (16 * E) ≤ ‖Tan.mk (shellDir k h σ) (shellX k)‖ ^ 2
  quad_up : inner ℝ (Lstar (shellV k h σ) (Tan.mk (shellDir k h σ) (shellX k)))
    (Tan.mk (shellDir k h σ) (shellX k)) ≤ 4 * E ^ 3
  lambda_up : lambdaStar (shellV k h σ) ≤ 50 * E ^ 5 * h
  cov_norm : ‖Tan.mk 0 (shellX k)‖ ^ 2 = 1 / 2
  cov_lo : h / (36 * E ^ 2) ≤
    inner ℝ (Lstar (shellV k h σ) (Tan.mk 0 (shellX k))) (Tan.mk 0 (shellX k))

omit [NeZero k] in
theorem shellDir_eq (k : ℕ) (h σ : ℝ) :
    shellDir k h σ = vecU k (-gg k (shellRadius k h) / σ) := by
  rw [shellDir, vecU, gg]
  congr 1
  ring

omit [NeZero k] in
theorem vecU_zero (k : ℕ) : vecU k 0 = 0 := by rw [vecU]; ext i; simp

theorem optimal (hh : 1 ≤ h) (T : ShellTuned k h σ) :
    UniformCurvature (shellV k h σ) ∧ IsOptimal (shellV k h σ) (0, 1) := by
  have hh0 : 0 ≤ h := by linarith
  have hB := shellB_pos (k := k) hh0 σ
  have hZ := Zb_pos
  have hw : 0 < wt k h σ := by rw [wt]; positivity
  have ha : 1 / (4 * h) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hE := shellV_eq (k := k) hh0 σ
  obtain ⟨hN, hU, -⟩ := pot_curvature' (k := k) (r₀ := shellRadius k h) (σ := σ)
    (m := mI k (hazard k h) (shellRadius k h) σ) hw.le (hazard_pos (k := k) hh0)
    (by positivity : 0 < 1 / (4 * h)) (by linarith)
  rw [← hE] at hN hU
  refine ⟨hU, isOptimal_zero_one hN (by linarith) ?_ (shellV_meanHess hh0 T)⟩
  rw [score, law_zero_one, shellV_meanGrad hh0, neg_zero]

section nums
variable {E : ℝ}

/-- The basic positivity facts. -/
theorem Nums.basic (N : Nums E k h σ) : 0 < E ∧ 0 < h ∧ (0 : ℝ) < k ∧ 1 ≤ (k : ℝ) ∧ 0 < √(k : ℝ) ∧
    1 ≤ √(k : ℝ) ∧ √(k : ℝ) ^ 2 = k ∧ 0 < 1 / (4 * h) ∧ 1 / (4 * h) ≤ 1 / 4 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le (n := k)
  have hh : 0 < h := by linarith [N.h1]
  exact ⟨by linarith [N.E1], hh, by linarith, hk1, Real.sqrt_pos.2 (by linarith),
    Real.one_le_sqrt.2 hk1, Real.sq_sqrt (by linarith), by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith [N.h1])⟩

theorem Nums.gam (N : Nums E k h σ) :
    Gam k (1 / (4 * h)) (wt k h σ) (hazard k h) σ ≤ 11 * E ^ 2 * (h / tailProb k h) := by
  obtain ⟨hE0, hh, hk0, hk1, hx, hx1, hxx, ha0, ha⟩ := N.basic
  have hE := N.E1
  have hw := N.w0
  have hω := N.ω0
  have hp := N.p0
  have hσ := N.σ0
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hE12 : E ≤ E ^ 2 := by simpa using pow_le_pow_right₀ hE (show 1 ≤ 2 by norm_num)
  have e1 : σ ^ 2 / (1 / (4 * h)) ≤ 4 * E := by
    rw [div_div_eq_mul_div, div_one]; linarith [N.σ_up]
  have e2 : wt k h σ * hazard k h ≤ E * (h / tailProb k h) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]; exact N.wω_up
  have hhp : 1 ≤ h / tailProb k h := by
    rw [le_div_iff₀ hp]; linarith [N.p1, N.h1]
  have e3 : wt k h σ * (4 / √k) ≤ 4 * E * (h / tailProb k h) := by
    have : wt k h σ ≤ E * √k / tailProb k h := by rw [le_div_iff₀ hp]; exact N.w_up
    calc _ ≤ E * √k / tailProb k h * (4 / √k) := by gcongr
      _ = 4 * E * (1 / tailProb k h) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact div_le_div_of_nonneg_right N.h1 hp.le
  have e4 : wt k h σ * hazard k h * (2 + σ ^ 2 / (1 / (4 * h))) ≤
      E * (h / tailProb k h) * (2 + 4 * E) := by gcongr
  have hH : 0 ≤ h / tailProb k h := by linarith
  rw [Gam]
  calc _ = 1 + wt k h σ * hazard k h * (2 + σ ^ 2 / (1 / (4 * h))) + wt k h σ * (4 / √k) := by ring
    _ ≤ h / tailProb k h + E * (h / tailProb k h) * (2 + 4 * E) + 4 * E * (h / tailProb k h) :=
        add_le_add (add_le_add hhp e4) e3
    _ = (1 + 6 * E + 4 * E ^ 2) * (h / tailProb k h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hH

theorem Nums.rank_up (N : Nums E k h σ) : wt k h σ * ∫ z : Vec (k + 1), hazard k h *
      ph (arg (hazard k h) (shellRadius k h) σ z) *
      (gg k (rad z) + σ * (-gg k (shellRadius k h) / σ)) ^ 2 ∂stdG (k + 1) ≤ 4 * E ^ 3 := by
  obtain ⟨hE0, hh, hk0, hk1, hx, hx1, hxx, ha0, ha⟩ := N.basic
  have hE := N.E1
  have hw := N.w0
  have hω := N.ω0
  have hp := N.p0
  have hσ := N.σ0
  have := N.mass.le (F := fun z => hazard k h * ph (arg (hazard k h) (shellRadius k h) σ z) *
    (gg k (rad z) + σ * (-gg k (shellRadius k h) / σ)) ^ 2) (C := 4 / k * (hazard k h)⁻¹)
    (by positivity) (fun z => mul_nonneg (mul_nonneg hω.le (ph_nonneg _)) (sq_nonneg _))
    fun z => by
      have e1 := gg_lip (k := k) (rad_ge z) (radius_gt (k := k) hh.le).le
      have e2 : gg k (rad z) + σ * (-gg k (shellRadius k h) / σ) =
          gg k (rad z) - gg k (shellRadius k h) := by field_simp; ring
      rw [e2, dom]
      have e3 : (hazard k h * (rad z - shellRadius k h)) ^ 2 ≤ (1 + z 0 ^ 2) *
          (1 + (hazard k h * (rad z - shellRadius k h)) ^ 2) := by
        nlinarith [sq_nonneg (z 0), sq_nonneg (hazard k h * (rad z - shellRadius k h)),
          mul_nonneg (sq_nonneg (z 0)) (sq_nonneg (hazard k h * (rad z - shellRadius k h)))]
      have e4 := mul_le_mul (ph_le_ind (arg (hazard k h) (shellRadius k h) σ z)) e3 (sq_nonneg _)
        (ind_nonneg _)
      have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 4 / k * (hazard k h)⁻¹)
      refine (mul_le_mul_of_nonneg_left e1 (mul_nonneg hω.le (ph_nonneg _))).trans
        (le_trans (le_of_eq ?_) e5)
      field_simp
  have hωi : (hazard k h)⁻¹ ≤ E := by
    rw [inv_le_iff_one_le_mul₀ hω]; linarith [N.ω_lo]
  calc _ ≤ wt k h σ * (4 / k * (hazard k h)⁻¹ * E * tailProb k h) := by gcongr
    _ = 4 / k * (hazard k h)⁻¹ * E * (wt k h σ * tailProb k h) := by ring
    _ ≤ 4 / k * E * E * (E * √k) :=
        mul_le_mul (by gcongr) N.w_up (by positivity) (by positivity)
    _ = 4 * E ^ 3 * (√k / k) := by ring
    _ ≤ 4 * E ^ 3 * 1 := by
        gcongr
        rw [div_le_one hk0]; nlinarith
    _ = _ := mul_one _

theorem Nums.trace_up (N : Nums E k h σ) :
    wt k h σ * ∫ z : Vec (k + 1), ph1 (arg (hazard k h) (shellRadius k h) σ z) *
      (q z z / rad z ^ 3) ∂stdG (k + 1) ≤ 2 * E ^ 2 := by
  obtain ⟨hE0, hh, hk0, hk1, hx, hx1, hxx, ha0, ha⟩ := N.basic
  have hE := N.E1
  have hw := N.w0
  have hω := N.ω0
  have hp := N.p0
  have hσ := N.σ0
  have := N.mass.le (F := fun z => ph1 (arg (hazard k h) (shellRadius k h) σ z) *
    (q z z / rad z ^ 3)) (C := 2 / √k) (by positivity)
    (fun z => mul_nonneg (ph1_nonneg _) (div_nonneg (q_nonneg _) (pow_nonneg (rad_pos z).le 3)))
    fun z => by
      have hr := rad_pos z
      have e1 := (ph1_le_ind (arg (hazard k h) (shellRadius k h) σ z)).trans
        (mul_le_mul_of_nonneg_left (ind_le_dom z) (by norm_num))
      have e2 : q z z / rad z ^ 3 ≤ 1 / √k := by
        rw [div_le_div_iff₀ (by positivity) hx, one_mul]
        have h3 : q z z ≤ rad z ^ 2 := by rw [rad_sq]; linarith
        calc _ ≤ rad z ^ 2 * rad z := mul_le_mul h3 (rad_ge z) hx.le (sq_nonneg _)
          _ = _ := by ring
      refine (mul_le_mul e1 e2 (div_nonneg (q_nonneg _) (pow_nonneg hr.le 3))
        (mul_nonneg (by norm_num) (dom_nonneg z))).trans_eq ?_
      ring
  calc _ ≤ wt k h σ * (2 / √k * E * tailProb k h) := by gcongr
    _ = 2 / √k * E * (wt k h σ * tailProb k h) := by ring
    _ ≤ 2 / √k * E * (E * √k) := mul_le_mul_of_nonneg_left N.w_up (by positivity)
    _ = _ := by field_simp

theorem Nums.rank_lo (N : Nums E k h σ) :
    h / (9 * E ^ 2) ≤ wt k h σ * ∫ z : Vec (k + 1), hazard k h *
      ph (arg (hazard k h) (shellRadius k h) σ z) * (gg k (rad z) + σ * 0) ^ 2 ∂stdG (k + 1) := by
  obtain ⟨hE0, hh, hk0, hk1, hx, hx1, hxx, ha0, ha⟩ := N.basic
  have hE := N.E1
  have hw := N.w0
  have hω := N.ω0
  have hp := N.p0
  have hσ := N.σ0
  -- integrable, since it is part of the quadratic form
  have hi : Integrable (fun z : Vec (k + 1) => hazard k h *
      ph (arg (hazard k h) (shellRadius k h) σ z) * (gg k (rad z) + σ * 0) ^ 2)
      (stdG (k + 1)) := by
    have c0 : Continuous (ray (k := k) 0) := continuous_const.add (ExistenceAux.act_continuous _)
    have i0 : Integrable (fun z : Vec (k + 1) => ‖ray 0 z‖ ^ 2) (stdG (k + 1)) :=
      KLAux.integrable_norm_sq_affine _ _
    have i1 := D2_int (r₀ := shellRadius k h) (σ := σ) le_rfl le_rfl zero_le_one hω.le c0 i0
    refine i1.mono' ?_ (.of_forall fun z => ?_)
    · have c1 := rad_continuous (k := k)
      have c2 := ph_contDiff.continuous.comp (arg_continuous (k := k) (l := hazard k h)
        (r₀ := shellRadius k h) (σ := σ))
      have c3 : Continuous fun z : Vec (k + 1) => gg k (rad z) := by
        unfold gg
        exact (((c1.pow 2).sub continuous_const).div_const _).div c1 fun z => (rad_pos z).ne'
      exact ((continuous_const.mul c2).mul ((c3.add continuous_const).pow 2)).aestronglyMeasurable
    · have p1 := mul_nonneg (ph1_nonneg (arg (hazard k h) (shellRadius k h) σ z))
        (radial_nonneg z (ray 0 z))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hω.le (ph_nonneg _)) (sq_nonneg _))]
      simp only [D2, q_ray, ray_zero] at p1 ⊢
      rw [gg_rad]
      nlinarith
  have h1 := N.mass.ge (a := hazard k h * (1 / 9)) (by positivity) hi
    (fun z => mul_nonneg (mul_nonneg hω.le (ph_nonneg _)) (sq_nonneg _)) fun z hz => by
      rw [ph_one hz.1, mul_one, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ hω.le
      have h11 := N.rad_good z hz
      have hr := rad_pos z
      have h12 : 1 / 3 ≤ gg k (rad z) := by
        rw [gg, div_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hx.le (sub_nonneg.2 h11), sq_nonneg (rad z - 6 / 5 * √(k : ℝ))]
      nlinarith
  calc _ ≤ E * (wt k h σ * hazard k h * tailProb k h) / (9 * E ^ 2) := by
        gcongr; exact N.wω_lo
    _ = wt k h σ * (hazard k h * (1 / 9) * (tailProb k h / E)) := by field_simp
    _ ≤ _ := by gcongr

theorem Nums.lambda_up (N : Nums E k h σ) (hU : UniformCurvature (shellV k h σ))
    (ho : IsOptimal (shellV k h σ) (0, 1)) (ξ : Tan (k + 1)) :
    inner ℝ (Lstar (shellV k h σ) ξ) ξ ≤ 50 * E ^ 5 * h * ‖ξ‖ ^ 2 := by
  obtain ⟨hE0, hh, hk0, hk1, hx, hx1, hxx, ha0, ha⟩ := N.basic
  have hE := N.E1
  have hw := N.w0
  have hω := N.ω0
  have hp := N.p0
  have hσ := N.σ0
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hE12 : E ≤ E ^ 2 := by simpa using pow_le_pow_right₀ hE (show 1 ≤ 2 by norm_num)
  have hE23 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
  have hV := shellV_eq (k := k) hh.le σ
  have m1 := N.mass.le (F := fun z => ind (arg (hazard k h) (shellRadius k h) σ z)) zero_le_one
    (fun z => ind_nonneg _) fun z => by rw [one_mul]; exact ind_le_dom z
  have m2 := N.mass.le (F := fun z => ind (arg (hazard k h) (shellRadius k h) σ z) * (z 0 * z 0))
    zero_le_one (fun z => mul_nonneg (ind_nonneg _) (mul_self_nonneg _)) fun z => by
      rw [one_mul, dom]
      refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
      nlinarith [sq_nonneg (z 0), sq_nonneg (hazard k h * (rad z - shellRadius k h)),
        mul_nonneg (sq_nonneg (z 0)) (sq_nonneg (hazard k h * (rad z - shellRadius k h)))]
  have m3 := N.mass.le (F := fun z => ind (arg (hazard k h) (shellRadius k h) σ z) * q z z)
    (C := 4 * E ^ 2 * k) (by positivity) (fun z => mul_nonneg (ind_nonneg _) (q_nonneg _))
    fun z => by
      rw [dom, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
      obtain ⟨X, hX⟩ : ∃ X, X = hazard k h * (rad z - shellRadius k h) := ⟨_, rfl⟩
      have hr0 := radius_pos (k := k) hh.le
      have e1 : shellRadius k h ^ 2 ≤ E ^ 2 * k := by
        have := pow_le_pow_left₀ hr0.le N.r_up 2
        rwa [mul_pow, hxx] at this
      have e2 : (rad z - shellRadius k h) ^ 2 ≤ E ^ 2 * k * X ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one N.ω_lo 2)
          (sq_nonneg (rad z - shellRadius k h))
        have h4 : (E * hazard k h) ^ 2 * (rad z - shellRadius k h) ^ 2 = E ^ 2 * 1 * X ^ 2 := by
          rw [hX]; ring
        rw [h4, one_pow, one_mul] at h3
        refine h3.trans ?_
        gcongr
      have e3 : q z z ≤ 2 * shellRadius k h ^ 2 + 2 * (rad z - shellRadius k h) ^ 2 := by
        have := rad_sq z
        nlinarith [sq_nonneg (rad z - 2 * shellRadius k h)]
      rw [← hX]
      have e4 : 1 + X ^ 2 ≤ (1 + z 0 ^ 2) * (1 + X ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg (z 0)])
      have e5 : 0 ≤ E ^ 2 * (k : ℝ) := by positivity
      calc _ ≤ 4 * E ^ 2 * k * (1 + X ^ 2) := by nlinarith [mul_nonneg e5 (sq_nonneg X)]
        _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
  have hEp : 1 * E * tailProb k h ≤ 4 * E ^ 3 * tailProb k h :=
    mul_le_mul_of_nonneg_right (by linarith) hp.le
  have h2 := quadratic_le (k := k) (σ := σ) (r₀ := shellRadius k h)
    (m := mI k (hazard k h) (shellRadius k h) σ) hω ha0.le (by linarith) hw.le
    (by rw [← hV]; exact hU) (by rw [← hV]; exact ho) (M := 4 * E ^ 3 * tailProb k h)
    (m1.trans hEp) (m2.trans hEp) (m3.trans_eq (by ring)) ξ
  rw [← hV] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have s1 : σ ^ 2 ≤ E := by nlinarith [N.σ_up, N.h1]
  have s2 : wt k h σ * (2 / √k) * tailProb k h ≤ 2 * E * h := by
    calc _ = 2 / √k * (wt k h σ * tailProb k h) := by ring
      _ ≤ 2 / √k * (E * √k) := mul_le_mul_of_nonneg_left N.w_up (by positivity)
      _ = 2 * E * 1 := by field_simp
      _ ≤ _ := by gcongr; exact N.h1
  have s3 : wt k h σ * (hazard k h * (2 + 2 * σ ^ 2)) * tailProb k h ≤ 4 * E ^ 2 * h := by
    calc _ = wt k h σ * hazard k h * tailProb k h * (2 + 2 * σ ^ 2) := by ring
      _ ≤ E * h * (2 * E + 2 * E) := by
          refine mul_le_mul N.wω_up (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have s4 : 2 * E * h ≤ 2 * E ^ 2 * h := by gcongr
  calc _ = 2 + 8 * E ^ 3 * (wt k h σ * (hazard k h * (2 + 2 * σ ^ 2)) * tailProb k h +
        wt k h σ * (2 / √k) * tailProb k h) := by ring
    _ ≤ 2 + 8 * E ^ 3 * (4 * E ^ 2 * h + 2 * E ^ 2 * h) := by
        have := mul_le_mul_of_nonneg_left (add_le_add s3 (s2.trans s4))
          (by positivity : 0 ≤ 8 * E ^ 3)
        linarith
    _ = 2 * (1 * 1) + 48 * E ^ 5 * h := by ring
    _ ≤ 2 * (E ^ 5 * h) + 48 * E ^ 5 * h := by
        gcongr
        · exact one_le_pow₀ hE
        · exact N.h1
    _ = _ := by ring

end nums

theorem conclusions {E : ℝ} (N : Nums E k h σ) (T : ShellTuned k h σ) : Concl E k h σ := by
  obtain ⟨hU, ho⟩ := optimal N.h1 T
  have hE := N.E1
  have hE0 : 0 < E := by linarith
  have hh : 0 < h := by linarith [N.h1]
  have hw := N.w0
  have hω := N.ω0
  have hp := N.p0
  have hσ := N.σ0
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le (n := k)
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hx1 : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hk1
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have ha0 : 0 < 1 / (4 * h) := by positivity
  have ha : 1 / (4 * h) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith [N.h1])
  have hV := shellV_eq (k := k) hh.le σ
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hE23 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
  have hE12 : E ≤ E ^ 2 := by simpa using pow_le_pow_right₀ hE (show 1 ≤ 2 by norm_num)
  obtain ⟨g1, g2⟩ := gg_bounds N.h1 N.hk
  have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
  have hinv_up : 1 / σ ^ 2 ≤ E * h := by rw [div_le_iff₀ hσ2]; linarith [N.σ_lo]
  have hinv_lo : h / E ≤ 1 / σ ^ 2 := by rw [div_le_div_iff₀ hE0 hσ2]; linarith [N.σ_up]
  have hτ2 : (-gg k (shellRadius k h) / σ) ^ 2 = gg k (shellRadius k h) ^ 2 * (1 / σ ^ 2) := by
    rw [div_pow, neg_sq]; ring
  have hg1 : 1 / 4 ≤ gg k (shellRadius k h) ^ 2 := by nlinarith
  have hg2 : gg k (shellRadius k h) ^ 2 ≤ 4 := by nlinarith
  obtain ⟨-, -, hkaff⟩ := pot_curvature' (k := k) (r₀ := shellRadius k h) (σ := σ)
    (m := mI k (hazard k h) (shellRadius k h) σ) hw.le hω ha0 (by linarith)
  have hα := alpha_eq (k := k) (r₀ := shellRadius k h)
    (m := mI k (hazard k h) (shellRadius k h) σ) hw.le hω ha0 (by linarith) hσ
  have hβ := beta_ge (k := k) (σ := σ) (m := mI k (hazard k h) (shellRadius k h) σ) hh.le hw.le
    hω ha0 (by linarith)
  rw [← hV] at hkaff hα hβ
  have hsc := spectral_comparison hU ho
  have hG := N.gam
  have hβ' : h / tailProb k h / (11 * E ^ 2) ≤ betaRel (shellV k h σ) 1 := by
    refine le_trans ?_ hβ
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := N.wω_lo
    have h3 : 0 ≤ wt k h σ * hazard k h * tailProb k h := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hE12 h3]
  -- the quadratic form
  have key := fun τ => quadratic_ray (k := k) (σ := σ) (r₀ := shellRadius k h)
    (m := mI k (hazard k h) (shellRadius k h) σ) hω (by rw [← hV]; exact hU)
    (by rw [← hV]; exact ho) τ
  rw [← hV] at key
  have I2 := N.trace_up
  have I2' : 0 ≤ wt k h σ * ∫ z : Vec (k + 1), ph1 (arg (hazard k h) (shellRadius k h) σ z) *
      (q z z / rad z ^ 3) ∂stdG (k + 1) :=
    mul_nonneg hw.le (integral_nonneg fun z => mul_nonneg (ph1_nonneg _)
      (div_nonneg (q_nonneg _) (pow_nonneg (rad_pos z).le 3)))
  have I1 := N.rank_up
  have I3 := N.rank_lo
  have hMle := N.lambda_up hU ho
  have hX : shellX k = matX k := rfl
  refine ⟨hU, ho, hα, ⟨hβ', hsc.2.2.2.trans (hkaff.trans hG)⟩,
    ⟨hβ'.trans hsc.2.2.2, hkaff.trans hG⟩, hα ▸ hsc.1, ?_, ?_, ?_, lambda_le hU ho hMle, ?_, ?_⟩
  · rw [shellDir_eq, hX, norm_ray, hτ2]
    have := mul_le_mul hg2 hinv_up (by positivity) (by norm_num)
    nlinarith [N.h1]
  · rw [shellDir_eq, hX, norm_ray, hτ2]
    have := mul_le_mul hg1 hinv_lo (by positivity) (by positivity)
    have e : h / (16 * E) = 1 / 4 * (h / E) / 4 := by field_simp; norm_num
    rw [e]; linarith
  · rw [shellDir_eq, hX, key]
    have e1 : 1 / (4 * h) * (-gg k (shellRadius k h) / σ) ^ 2 ≤ E := by
      rw [hτ2]
      calc _ ≤ 1 / (4 * h) * (4 * (E * h)) := by gcongr
        _ = _ := by field_simp
    linarith
  · have := norm_ray (k := k) 0
    rw [vecU_zero] at this
    rw [hX, this]; norm_num
  · have := key 0
    rw [vecU_zero] at this
    rw [hX, this]
    have e : h / (36 * E ^ 2) = h / (9 * E ^ 2) / 4 := by field_simp; norm_num
    rw [e]
    have e0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [e0, mul_zero]
    linarith

end ShellSpectralAux

open ShellSpectralAux

/-- `∇²V_{k,ℓ} ≽ diag((4h)⁻¹, I_k / 2)`, with equality where `r(y) - r₀ + σ x ≤ -ω⁻¹`. -/
theorem shellV_hess_lower {k : ℕ} [NeZero k] {h σ : ℝ} (hh : 0 < h) (θ : Vec (k + 1)) :
    Matrix.diagonal (Fin.cons (1 / (4 * h)) fun _ => 1 / 2) ≤ hess (shellV k h σ) θ ∧
      (shellCoord h σ θ ≤ -(hazard k h)⁻¹ →
        hess (shellV k h σ) θ = Matrix.diagonal (Fin.cons (1 / (4 * h)) fun _ => 1 / 2)) := by
  have hω := hazard_pos (k := k) hh.le
  have hB := shellB_pos (k := k) hh.le σ
  have hZ := Zb_pos
  have hw : 0 < wt k h σ := by rw [wt]; positivity
  rw [shellV_eq hh.le]
  refine ⟨(pot_bounds' hw.le hω (by positivity) θ).1, fun hc => ?_⟩
  have h1 : arg (hazard k h) (shellRadius k h) σ θ ≤ -1 := by
    have := mul_le_mul_of_nonneg_left hc hω.le
    rwa [mul_neg, mul_inv_cancel₀ hω.ne'] at this
  have h2 : 1 ≤ |arg (hazard k h) (shellRadius k h) σ θ| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  refine le_antisymm (le_of_quad (hess_pot_isSymm hω.ne' θ) H0_isSymm fun v => ?_)
    (pot_bounds' hw.le hω (by positivity) θ).1
  have e1 := hess_bilin (pot (1 / (4 * h)) (1 / 2) (wt k h σ) (hazard k h) (shellRadius k h) σ
    (mI k (hazard k h) (shellRadius k h) σ)) θ (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  have e2 := H0_quad (a := 1 / (4 * h)) (b := 1 / 2) (WithLp.toLp 2 v : Vec (k + 1))
  rw [fderiv_fderiv_pot _ _ _ hω.ne'] at e1
  refine (e1.symm.trans_le (le_of_eq ?_)).trans_eq e2.symm
  rw [D2, ph_zero h2, ph1_zero h1]; ring

/-- The exact quadratic form `Q_⋆(u, X_k) = ⟨ℒ_⋆(u, X_k), (u, X_k)⟩_⋆` on the direction
(D.16). -/
theorem shell_quadratic {k : ℕ} [NeZero k] {h σ : ℝ} (hh : 1 ≤ h) (T : ShellTuned k h σ) :
    inner ℝ (Lstar (shellV k h σ) (Tan.mk (shellDir k h σ) (shellX k)))
        (Tan.mk (shellDir k h σ) (shellX k)) =
      ‖shellDir k h σ‖ ^ 2 / (4 * h) + 3 / 8 +
        1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
          ((rad θ ^ 2 - k) / (√k * rad θ) -
            (shellRadius k h ^ 2 - k) / (√k * shellRadius k h)) ^ 2 ∂stdG (k + 1) +
        1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellSlope (hazard k h) (shellCoord h σ θ) *
          (q θ θ / rad θ ^ 3) ∂stdG (k + 1) := by
  have hh0 : 0 ≤ h := by linarith
  obtain ⟨hU, ho⟩ := optimal hh T
  have hB := shellB_pos (k := k) hh0 σ
  have hZ := Zb_pos
  have hσ := T.pos
  have hV := shellV_eq (k := k) hh0 σ
  have key := quadratic_ray (k := k) (σ := σ) (r₀ := shellRadius k h)
    (m := mI k (hazard k h) (shellRadius k h) σ) (hazard_pos (k := k) hh0) (by rw [← hV]; exact hU)
    (by rw [← hV]; exact ho) (-gg k (shellRadius k h) / σ)
  rw [← hV, ← shellDir_eq] at key
  have e1 : ∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
      ((rad θ ^ 2 - k) / (√k * rad θ) - (shellRadius k h ^ 2 - k) / (√k * shellRadius k h)) ^ 2
        ∂stdG (k + 1) = (∫ θ : Vec (k + 1), hazard k h *
      ph (arg (hazard k h) (shellRadius k h) σ θ) *
      (gg k (rad θ) + σ * (-gg k (shellRadius k h) / σ)) ^ 2 ∂stdG (k + 1)) / Zb := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    have e : σ * (-gg k (shellRadius k h) / σ) = -gg k (shellRadius k h) := by field_simp
    simp only [shellCurv_eq, e]
    simp only [gg, ← div_div]
    rw [show hazard k h * shellCoord h σ θ = arg (hazard k h) (shellRadius k h) σ θ from rfl]
    ring
  have e2 : ∫ θ : Vec (k + 1), shellSlope (hazard k h) (shellCoord h σ θ) *
      (q θ θ / rad θ ^ 3) ∂stdG (k + 1) =
      (∫ θ : Vec (k + 1), ph1 (arg (hazard k h) (shellRadius k h) σ θ) *
        (q θ θ / rad θ ^ 3) ∂stdG (k + 1)) / Zb := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [shellSlope_eq]
    rw [show hazard k h * shellCoord h σ θ = arg (hazard k h) (shellRadius k h) σ θ from rfl]
    ring
  have e3 : ‖shellDir k h σ‖ ^ 2 = (-gg k (shellRadius k h) / σ) ^ 2 / 4 := by
    rw [shellDir_eq, vecU, PiLp.norm_single, Real.norm_eq_abs, sq_abs]; ring
  rw [show shellX k = matX k from rfl, key, e1, e2, e3, wt]
  field_simp
  ring

/-- The tuning (D.14) has a solution, and every solution satisfies (D.18) to (D.22). -/
theorem shell_estimates_tuned {c : ℝ} (hc : 1 ≤ c) : ∃ ε c' : ℝ, 0 < ε ∧ 1 ≤ c' ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → c' ≤ k → 1 ≤ l → l ≤ ε * k →
      (∃ σ, ShellTuned k h σ) ∧ ∀ σ, ShellTuned k h σ → ShellEstimates c' k l h σ := by
  obtain ⟨ε, E, hε, hE, H⟩ := exists_nums hc
  have hc0 : 0 < c := by linarith
  have hE0 : 0 < E := by linarith
  have hE5 : 1 ≤ E ^ 5 := one_le_pow₀ hE
  have hE2 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE (by norm_num)
  have hE4 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE (by norm_num)
  have hE15 : E ≤ E ^ 5 := by simpa using pow_le_pow_right₀ hE (show 1 ≤ 5 by norm_num)
  have hc4 : 0 < 100 * c ^ 4 := by positivity
  have hcE : 0 < 44 * c ^ 3 * E ^ 2 := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 100 * E ^ 5 + 44 * c ^ 3 * E ^ 2 + 100 * c ^ 4 + c := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨ε, C, hε, by linarith, fun k l h R hk hl hlk => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  obtain ⟨hex, H'⟩ := H k l h R (by linarith) hl hlk
  refine ⟨hex, fun σ T => ?_⟩
  obtain ⟨hσ, N⟩ := H' σ T
  have Q := conclusions N T
  have hh : 0 < h := R.h_pos
  have hp := R.tail_pos
  have hl0 : 0 < l := by linarith
  have hhp : 0 < h / tailProb k h := by positivity
  have hγ := gammaStar_le_one Q.curvature Q.optimal
  have hn0 : 0 < ‖Tan.mk (shellDir k h σ) (shellX k)‖ ^ 2 :=
    lt_of_lt_of_le (by positivity) Q.norm_lo
  have ray1 := Lstar_rayleigh Q.curvature Q.optimal (Tan.mk (shellDir k h σ) (shellX k))
  have ray2 := Lstar_rayleigh Q.curvature Q.optimal (Tan.mk 0 (shellX k))
  have hquot : inner ℝ (Lstar (shellV k h σ) (Tan.mk (shellDir k h σ) (shellX k)))
      (Tan.mk (shellDir k h σ) (shellX k)) / ‖Tan.mk (shellDir k h σ) (shellX k)‖ ^ 2 ≤
        64 * E ^ 4 * h⁻¹ := by
    rw [div_le_iff₀ hn0]
    calc _ ≤ 4 * E ^ 3 := Q.quad_up
      _ = 64 * E ^ 4 * h⁻¹ * (h / (16 * E)) := by field_simp; norm_num
      _ ≤ _ := by gcongr; exact Q.norm_lo
  have hγ2 : gammaStar (shellV k h σ) ≤ 64 * E ^ 4 * h⁻¹ := ((le_div_iff₀ hn0).2 ray1.1).trans hquot
  have h1C : h⁻¹ / C ≤ 1 / (4 * h) := by
    rw [← one_div, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hcov : h / C ≤ inner ℝ (Lstar (shellV k h σ) (Tan.mk 0 (shellX k))) (Tan.mk 0 (shellX k)) /
      ‖Tan.mk 0 (shellX k)‖ ^ 2 := by
    rw [Q.cov_norm, le_div_iff₀ (by norm_num)]
    refine le_trans ?_ Q.cov_lo
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)
  have hn2 : 0 < ‖Tan.mk 0 (shellX k)‖ ^ 2 := by rw [Q.cov_norm]; norm_num
  have hΛ : lambdaStar (shellV k h σ) ≤ C * h :=
    Q.lambda_up.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  have hcΛ := (div_le_iff₀ hn2).2 ray2.2
  have hβ := comp_mono (b := C) (by positivity) (by linarith) hhp.le Q.beta
  refine ⟨T, comp_mono hE0 (by linarith) (inv_nonneg.2 hh.le) hσ,
    comp_mono hc0 (by linarith) (Real.sqrt_nonneg _) R.h_scale, shellV_contDiff hh.le σ,
    Q.curvature, Q.optimal, by rw [Q.alpha, one_div], hβ, ?_,
    comp_mono (by positivity) (by linarith) hhp.le Q.kappa_aff,
    comp_mono hc0 (by linarith) (by positivity) R.tail_scale, ?_, ⟨hcov.trans hcΛ, hΛ⟩,
    ⟨h1C.trans (Q.gamma_lo.trans ((le_div_iff₀ hn0).2 ray1.1)), hquot.trans ?_⟩,
    ⟨hcov, hcΛ.trans hΛ⟩⟩
  · -- `κ_⋆ ≍ k ℓ^{3/2} e^ℓ`
    have e1 : kappaRel (shellV k h σ) 1 = 4 * h * betaRel (shellV k h σ) 1 := by
      rw [kappaRel, Q.alpha]; field_simp
    have hs : 0 < √(k * l) := Real.sqrt_pos.2 (by positivity)
    have hexp := Real.exp_pos l
    have ht : 0 < Real.exp (-l) / √l := by positivity
    have h1 := comp_mul hc0 hc0 hs (inv_pos.2 ht) R.h_scale (comp_inv hc0 ht R.tail_scale)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h1
    have h2 := comp_trans (by positivity) Q.beta h1
    have h3 := comp_mul hc0 (by positivity) hs (by positivity) R.h_scale h2
    have e2 : √(k * l) * (√(k * l) / (Real.exp (-l) / √l)) = k * l ^ (3 / 2 : ℝ) * Real.exp l := by
      have p1 : √(k * l) * √(k * l) = k * l := Real.mul_self_sqrt (by positivity)
      have p2 : l ^ (3 / 2 : ℝ) = l * √l := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hl0,
          Real.rpow_one]
      rw [p2, Real.exp_neg, ← mul_div_assoc, p1]
      field_simp
    rw [e2] at h3
    have hR : 0 < k * l ^ (3 / 2 : ℝ) * Real.exp l := by positivity
    rw [e1]
    have h4 : c * (11 * E ^ 2 * (c * c)) = 11 * c ^ 3 * E ^ 2 := by ring
    rw [h4] at h3
    obtain ⟨h5, h6⟩ := h3
    constructor
    · have h7 : k * l ^ (3 / 2 : ℝ) * Real.exp l / C ≤
          k * l ^ (3 / 2 : ℝ) * Real.exp l / (11 * c ^ 3 * E ^ 2) :=
        div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
      have h8 : 0 ≤ h * betaRel (shellV k h σ) 1 := le_trans (by positivity) h5
      linarith
    · calc _ = 4 * (h * betaRel (shellV k h σ) 1) := by ring
        _ ≤ 4 * (11 * c ^ 3 * E ^ 2 * (k * l ^ (3 / 2 : ℝ) * Real.exp l)) := by gcongr
        _ = 44 * c ^ 3 * E ^ 2 * (k * l ^ (3 / 2 : ℝ) * Real.exp l) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR.le
  · -- `γ_⋆⁻¹ ≍ h`
    constructor
    · have h1 := inv_anti₀ hγ.1 hγ2
      refine le_trans ?_ h1
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      gcongr
      linarith
    · have h1 := inv_anti₀ (by positivity) Q.gamma_lo
      rw [one_div, inv_inv] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  · exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hh.le)

/-- The shell analysis of Appendix D.4: for `k` large and `1 ≤ ℓ ≤ ε k` the tuning (D.14) has a
solution `σ`, and the shell potential satisfies (D.18) to (D.22). -/
theorem shell_estimates {c : ℝ} (hc : 1 ≤ c) : ∃ ε c' : ℝ, 0 < ε ∧ 1 ≤ c' ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → c' ≤ k → 1 ≤ l → l ≤ ε * k →
      ∃ σ : ℝ, ShellEstimates c' k l h σ := by
  obtain ⟨ε, c', hε, hc', H⟩ := shell_estimates_tuned hc
  refine ⟨ε, c', hε, hc', fun k l h R hk hl hlk => ?_⟩
  obtain ⟨⟨σ, T⟩, H'⟩ := H k l h R hk hl hlk
  exact ⟨σ, H' σ T⟩

/-- The middle terms of (D.20): `β_⋆ ≍ ω / B_σ` and `κ_⋆ ≍ h² / p_tail`. -/
theorem shell_condition {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ →
        Comparable C (betaRel (shellV k h σ) 1) (hazard k h / shellB k h σ) ∧
        Comparable C (kappaRel (shellV k h σ) 1) (h ^ 2 / tailProb k h) := by
  obtain ⟨ε, E, hε, hE, H⟩ := exists_nums hc
  have hE0 : 0 < E := by linarith
  have hc0 : 0 < c := by linarith
  have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  have hE2 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
  have hc4 : 0 < 100 * c ^ 4 := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 44 * E ^ 3 + 100 * c ^ 4 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨ε, C, hε, by linarith, fun k l h R hk hl hlk σ T => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have N := ((H k l h R (by linarith) hl hlk).2 σ T).2
  have Q := conclusions N T
  have hh := R.h_pos
  have hp := R.tail_pos
  have hω := N.ω0
  have hw := N.w0
  have hB := shellB_pos (k := k) hh.le σ
  have hZ := Zb_pos
  have hhp : 0 < h / tailProb k h := by positivity
  have e : hazard k h / shellB k h σ = 2 * Zb * (wt k h σ * hazard k h) := by rw [wt]; field_simp
  have hwω : 0 < wt k h σ * hazard k h := by positivity
  have e1 : 2 * (wt k h σ * hazard k h) ≤ hazard k h / shellB k h σ := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right one_le_Zb hwω.le]
  have e2 : hazard k h / shellB k h σ ≤ 4 * (wt k h σ * hazard k h) := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right Zb_le hwω.le]
  have hωB : 0 < hazard k h / shellB k h σ := by positivity
  have ha : 1 / (4 * h) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [N.h1])
  have hβ : wt k h σ * hazard k h / 2 ≤ betaRel (shellV k h σ) 1 := by
    rw [shellV_eq hh.le]; exact beta_ge hh.le hw.le hω (by positivity) ha
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine le_trans ?_ hβ
    rw [div_le_iff₀ hC0]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 8 ≤ C) hwω.le]
  · refine Q.beta.2.trans ?_
    have h1 : h / tailProb k h ≤ E * (wt k h σ * hazard k h) := by
      rw [div_le_iff₀ hp]; linarith [N.wω_lo]
    calc _ ≤ 11 * E ^ 2 * (E * (wt k h σ * hazard k h)) := by gcongr
      _ = 11 * E ^ 3 * (wt k h σ * hazard k h) := by ring
      _ ≤ 11 * E ^ 3 * (hazard k h / shellB k h σ) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hωB.le
  · have e3 : kappaRel (shellV k h σ) 1 = 4 * h * betaRel (shellV k h σ) 1 := by
      rw [kappaRel, Q.alpha]; field_simp
    have e4 : h ^ 2 / tailProb k h = h * (h / tailProb k h) := by ring
    obtain ⟨b1, b2⟩ := Q.beta
    rw [e3, e4]
    constructor
    · calc _ ≤ h * (h / tailProb k h) / (11 * E ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = h * (h / tailProb k h / (11 * E ^ 2)) := by ring
        _ ≤ h * betaRel (shellV k h σ) 1 := by gcongr
        _ ≤ _ := by
          have : 0 ≤ h * betaRel (shellV k h σ) 1 :=
            mul_nonneg hh.le (le_trans (by positivity) b1)
          linarith
    · calc _ ≤ 4 * h * (11 * E ^ 2 * (h / tailProb k h)) := by gcongr
        _ = 44 * E ^ 2 * (h * (h / tailProb k h)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- `‖(0, X_k)‖_⋆² = 1/2`. -/
theorem shellX_norm (k : ℕ) [NeZero k] : ‖(Tan.mk 0 (shellX k) : Tan (k + 1))‖ ^ 2 = 1 / 2 := by
  have := norm_ray (k := k) 0
  rw [vecU_zero] at this
  rw [show shellX k = matX k from rfl, this]; norm_num

/-- The sizes of the direction (D.16): `‖u‖² ≍ σ⁻² ≍ h` and
`‖(u, X_k)‖_⋆² ≍ h`. -/
theorem shellDir_norm {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ →
        Comparable C (‖shellDir k h σ‖ ^ 2) (σ ^ 2)⁻¹ ∧ Comparable C (σ ^ 2)⁻¹ h ∧
        Comparable C (‖Tan.mk (shellDir k h σ) (shellX k)‖ ^ 2) h := by
  obtain ⟨ε, E, hε, hE, H⟩ := exists_nums hc
  have hc4 : 0 < 100 * c ^ 4 := by
    have : 0 < c := by linarith
    positivity
  have hE0 : 0 < E := by linarith
  refine ⟨ε, 16 * E + 100 * c ^ 4, hε, by linarith, fun k l h R hk hl hlk σ T => ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  obtain ⟨hσ, N⟩ := (H k l h R (by linarith) hl hlk).2 σ T
  have Q := conclusions N T
  have hh := R.h_pos
  have hs : 0 < (σ ^ 2)⁻¹ := inv_pos.2 (pow_pos T.pos 2)
  obtain ⟨g1, g2⟩ := gg_bounds N.h1 N.hk
  have e : ‖shellDir k h σ‖ ^ 2 = gg k (shellRadius k h) ^ 2 / 4 * (σ ^ 2)⁻¹ := by
    rw [shellDir_eq, vecU, PiLp.norm_single, Real.norm_eq_abs, sq_abs]; ring
  refine ⟨comp_mono (a := 16) (by norm_num) (by linarith) hs.le ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hs.le
  · rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) hs.le
  · have h1 := comp_inv hE0 (inv_pos.2 hh) hσ
    rw [inv_inv] at h1
    exact comp_mono hE0 (by linarith) hh.le h1
  · exact (div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)).trans Q.norm_lo
  · exact Q.norm_up.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)

/-- `E[ψ'' ‖Y‖⁴ / (k r(Y)²)] ≍ A_σ`, uniformly for `ω σ ≤ 1`. -/
theorem shell_fourth_moment {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, 0 ≤ σ → hazard k h * σ ≤ 1 →
        Comparable C (∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
          (q θ θ ^ 2 / (k * rad θ ^ 2)) ∂stdG (k + 1)) (shellA k h σ) := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_params hc
  have hc0 : 0 < c := by linarith
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hc24 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc (by norm_num)
  have hK0 : 0 < K := by linarith
  have hc4 : 0 < 100 * c ^ 4 := by positivity
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  refine ⟨ε, 100 * c ^ 4 * K ^ 2, hε, by nlinarith, fun k l h R hk hl hlk σ hσ hωσ => ?_⟩
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le (n := k)
  obtain ⟨D, M, -⟩ := H k l h R (le_trans (le_mul_of_one_le_right hc4.le hK2) hk) hl hlk
  replace M := M σ hσ hωσ
  have hh := R.h_pos
  have hω := hazard_pos (k := k) hh.le
  have hp := R.tail_pos
  have hZ := Zb_pos
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have HA := mass_A hK M D
  have HA0 : 0 < shellA k h σ := comp_pos (by positivity) (by positivity) HA
  have hr0 := radius_pos (k := k) hh.le
  have hωi : ((hazard k h)⁻¹) ≤ c ^ 2 := by
    have := D.ω_lo
    rw [div_le_iff₀ (by positivity)] at this
    rw [inv_le_iff_one_le_mul₀ hω]; linarith
  have eg (θ : Vec (k + 1)) : q θ θ ^ 2 / (k * rad θ ^ 2) = gg k (rad θ) ^ 2 := by
    rw [← gg_rad, div_pow, div_pow, hxx, div_div]
  have cv (θ : Vec (k + 1)) : 0 ≤ shellCurv (hazard k h) (shellCoord h σ θ) :=
    shellCurv_nonneg hω.le _
  -- pointwise upper bound
  have up (θ : Vec (k + 1)) : shellCurv (hazard k h) (shellCoord h σ θ) *
      (q θ θ ^ 2 / (k * rad θ ^ 2)) ≤ 4 * c ^ 4 * hazard k h * dom h σ θ := by
    have hr := rad_pos θ
    obtain ⟨X, hX⟩ : ∃ X, X = hazard k h * (rad θ - shellRadius k h) := ⟨_, rfl⟩
    have e1 : shellCurv (hazard k h) (shellCoord h σ θ) ≤
        hazard k h * ind (arg (hazard k h) (shellRadius k h) σ θ) := by
      rw [shellCurv_eq]
      exact (div_le_self (mul_nonneg hω.le (ph_nonneg _)) one_le_Zb).trans
        (mul_le_mul_of_nonneg_left (ph_le_ind _) hω.le)
    have e2 : shellRadius k h ^ 2 ≤ c ^ 2 * k := by
      have := pow_le_pow_left₀ hr0.le D.r_up 2
      rwa [mul_pow, hxx] at this
    have e3 : (rad θ - shellRadius k h) ^ 2 ≤ c ^ 4 * k * X ^ 2 := by
      have : rad θ - shellRadius k h = (hazard k h)⁻¹ * X := by rw [hX]; field_simp
      rw [this, mul_pow]
      have h1 := pow_le_pow_left₀ (inv_nonneg.2 hω.le) hωi 2
      calc _ ≤ (c ^ 2) ^ 2 * X ^ 2 := by gcongr
        _ = c ^ 4 * 1 * X ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e4 : q θ θ ^ 2 / (k * rad θ ^ 2) ≤ 4 * c ^ 4 * ((1 + θ 0 ^ 2) * (1 + X ^ 2)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : q θ θ ≤ rad θ ^ 2 := by rw [rad_sq]; linarith
      have h2 : q θ θ ^ 2 ≤ rad θ ^ 2 * rad θ ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h1 (q_nonneg θ) (sq_nonneg _)
      have h3 : rad θ ^ 2 ≤ 4 * c ^ 4 * k * (1 + X ^ 2) := by
        have h4 : rad θ ^ 2 ≤ 2 * shellRadius k h ^ 2 + 2 * (rad θ - shellRadius k h) ^ 2 := by
          nlinarith [sq_nonneg (rad θ - 2 * shellRadius k h)]
        have h5 : c ^ 2 * k ≤ c ^ 4 * k := by gcongr
        nlinarith [(by positivity : 0 ≤ c ^ 4 * k * X ^ 2), (by positivity : 0 ≤ c ^ 4 * (k : ℝ))]
      have h6 : 1 + X ^ 2 ≤ (1 + θ 0 ^ 2) * (1 + X ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg (θ 0)])
      calc _ ≤ 4 * c ^ 4 * k * (1 + X ^ 2) * rad θ ^ 2 := h2.trans (by gcongr)
        _ ≤ 4 * c ^ 4 * k * ((1 + θ 0 ^ 2) * (1 + X ^ 2)) * rad θ ^ 2 := by gcongr
        _ = _ := by ring
    rw [dom, ← hX]
    refine (mul_le_mul e1 e4 (by positivity) (mul_nonneg hω.le (ind_nonneg _))).trans_eq ?_
    ring
  have nn (θ : Vec (k + 1)) : 0 ≤ shellCurv (hazard k h) (shellCoord h σ θ) *
      (q θ θ ^ 2 / (k * rad θ ^ 2)) := mul_nonneg (cv θ) (by positivity)
  have hi : Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ) *
      (q θ θ ^ 2 / (k * rad θ ^ 2))) (stdG (k + 1)) := by
    refine (M.int.const_mul (4 * c ^ 4 * hazard k h)).mono' ?_ (.of_forall fun θ => by
      rw [Real.norm_of_nonneg (nn θ)]; exact up θ)
    have c1 := rad_continuous (k := k)
    have c2 := ph_contDiff.continuous.comp (arg_continuous (k := k) (l := hazard k h)
      (r₀ := shellRadius k h) (σ := σ))
    have c4 : Continuous fun θ : Vec (k + 1) => q θ θ := q_contDiff.continuous
    simp only [shellCurv_eq]
    exact (((continuous_const.mul c2).div_const _).mul ((c4.pow 2).div (continuous_const.mul
      (c1.pow 2)) fun θ => mul_ne_zero hk0.ne'
        (pow_ne_zero 2 (rad_pos θ).ne'))).aestronglyMeasurable
  have h1 := M.le (by positivity) nn up
  have h2 := M.ge (a := hazard k h / 18) (by positivity) hi nn fun θ hθ => by
    have h11 := (D.rad_good hσ hωσ hθ).1
    have hr := rad_pos θ
    have h12 : 1 / 3 ≤ gg k (rad θ) := by
      rw [gg, div_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hx.le (sub_nonneg.2 h11), sq_nonneg (rad θ - 6 / 5 * √(k : ℝ))]
    have h13 : hazard k h / 2 ≤ shellCurv (hazard k h) (shellCoord h σ θ) := by
      rw [shellCurv_eq, show hazard k h * shellCoord h σ θ =
        arg (hazard k h) (shellRadius k h) σ θ from rfl, ph_one hθ.1, mul_one]
      exact div_le_div_of_nonneg_left hω.le hZ Zb_le
    rw [eg]
    have h14 : 1 / 9 ≤ gg k (rad θ) ^ 2 := by nlinarith
    calc _ = hazard k h / 2 * (1 / 9) := by ring
      _ ≤ _ := mul_le_mul h13 h14 (by norm_num) (cv θ)
  obtain ⟨A1, A2⟩ := HA
  rw [div_le_iff₀ (by positivity)] at A1
  constructor
  · refine le_trans ?_ h2
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * K * (hazard k h * tailProb k h) := A2
      _ = hazard k h / 18 * (tailProb k h / K) * (36 * 1 * K ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr <;> nlinarith
  · calc _ ≤ 4 * c ^ 4 * K * (hazard k h * tailProb k h) := h1.trans_eq (by ring)
      _ ≤ 4 * c ^ 4 * K * (shellA k h σ * (2 * K)) := by gcongr
      _ = 8 * c ^ 4 * K ^ 2 * shellA k h σ := by ring
      _ ≤ _ := by gcongr; norm_num

/-- The rank-one term of `Q_⋆(u, X_k)` is at most a constant times
`A_σ / (k B_σ) (ω⁻² + σ²) ≲ h⁻¹ + k⁻¹`, and `Q_⋆(u, X_k) ≲ 1`. -/
theorem shell_quadratic_le {c : ℝ} (hc : 1 ≤ c) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ (k : ℕ) (l h : ℝ), RadialBounds c k l h → C ≤ k → 1 ≤ l → l ≤ ε * k →
      ∀ σ, ShellTuned k h σ →
        1 / (8 * shellB k h σ) * ∫ θ : Vec (k + 1), shellCurv (hazard k h) (shellCoord h σ θ) *
            ((rad θ ^ 2 - k) / (√k * rad θ) -
              (shellRadius k h ^ 2 - k) / (√k * shellRadius k h)) ^ 2 ∂stdG (k + 1) ≤
          C * (shellA k h σ / (k * shellB k h σ) * ((hazard k h)⁻¹ ^ 2 + σ ^ 2)) ∧
        shellA k h σ / (k * shellB k h σ) * ((hazard k h)⁻¹ ^ 2 + σ ^ 2) ≤ C * (h⁻¹ + (k : ℝ)⁻¹) ∧
        inner ℝ (Lstar (shellV k h σ) (Tan.mk (shellDir k h σ) (shellX k)))
          (Tan.mk (shellDir k h σ) (shellX k)) ≤ C := by
  obtain ⟨ε, E, hε, hE, H⟩ := exists_nums hc
  obtain ⟨ε₁, C₁, hε₁, hC₁, H₁⟩ := shell_moments hc
  have hE0 : 0 < E := by linarith
  have hE3 : 0 < E ^ 3 := by positivity
  have hc4 : 0 < 100 * c ^ 4 := by
    have : 0 < c := by linarith
    positivity
  refine ⟨min ε ε₁, 4 * E ^ 3 + E ^ 2 + C₁ + 100 * c ^ 4, lt_min hε hε₁,
    by linarith [sq_nonneg E], fun k l h R hk hl hlk σ T => ?_⟩
  have hE2 := sq_nonneg E
  have hk0 : (0 : ℝ) < k := by linarith
  have : NeZero k := ⟨fun h => by simp [h] at hk0⟩
  have N := ((H k l h R (by linarith) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le))).2 σ T).2
  have M1 := (H₁ k l h R (by linarith) hl
    (hlk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hk0.le)) σ T.pos.le T.small).2.2.2.1
  have Q := conclusions N T
  have hh := R.h_pos
  have hω := N.ω0
  have hB := shellB_pos (k := k) hh.le σ
  have hZ := Zb_pos
  have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hxx : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hAB : 0 < shellA k h σ / shellB k h σ := comp_pos hE0 hh N.ratio
  have hA : 0 < shellA k h σ := by
    have := mul_pos hAB hB
    rwa [div_mul_cancel₀ _ hB.ne'] at this
  have cv (θ : Vec (k + 1)) : 0 ≤ shellCurv (hazard k h) (shellCoord h σ θ) :=
    shellCurv_nonneg hω.le _
  refine ⟨?_, ?_, Q.quad_up.trans (by linarith)⟩
  · have hi : Integrable (fun θ : Vec (k + 1) => shellCurv (hazard k h) (shellCoord h σ θ) *
        (rad θ - shellRadius k h) ^ 2) (stdG (k + 1)) := by
      refine (N.mass.int.const_mul (hazard k h)⁻¹).mono' ?_ (.of_forall fun θ => ?_)
      · have c1 := rad_continuous (k := k)
        have c2 := ph_contDiff.continuous.comp (arg_continuous (k := k) (l := hazard k h)
          (r₀ := shellRadius k h) (σ := σ))
        simp only [shellCurv_eq]
        exact (((continuous_const.mul c2).div_const _).mul
          ((c1.sub continuous_const).pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (cv θ) (sq_nonneg _)), shellCurv_eq, dom]
        have e1 : hazard k h * ph (hazard k h * shellCoord h σ θ) / Zb ≤
            hazard k h * ind (arg (hazard k h) (shellRadius k h) σ θ) :=
          (div_le_self (mul_nonneg hω.le (ph_nonneg _)) one_le_Zb).trans
            (mul_le_mul_of_nonneg_left (ph_le_ind _) hω.le)
        have e3 : (hazard k h * (rad θ - shellRadius k h)) ^ 2 ≤ (1 + θ 0 ^ 2) *
            (1 + (hazard k h * (rad θ - shellRadius k h)) ^ 2) := by
          nlinarith [sq_nonneg (θ 0), sq_nonneg (hazard k h * (rad θ - shellRadius k h)),
            mul_nonneg (sq_nonneg (θ 0)) (sq_nonneg (hazard k h * (rad θ - shellRadius k h)))]
        have e4 := mul_le_mul e1 e3 (sq_nonneg _) (mul_nonneg hω.le (ind_nonneg _))
        have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ (hazard k h)⁻¹ ^ 2)
        refine le_trans (le_of_eq ?_) (e5.trans (le_of_eq ?_)) <;> field_simp
    have h1 := integral_mono_of_nonneg (μ := stdG (k + 1))
      (f := fun θ => shellCurv (hazard k h) (shellCoord h σ θ) * ((rad θ ^ 2 - k) / (√k * rad θ) -
        (shellRadius k h ^ 2 - k) / (√k * shellRadius k h)) ^ 2)
      (.of_forall fun θ => mul_nonneg (cv θ) (sq_nonneg _)) (hi.const_mul (4 / k))
      (.of_forall fun θ => by
        have := gg_lip (k := k) (rad_ge θ) (radius_gt (k := k) hh.le).le
        simp only [gg, div_div] at this
        refine (mul_le_mul_of_nonneg_left this (cv θ)).trans_eq ?_
        ring)
    rw [integral_const_mul] at h1
    calc _ ≤ 1 / (8 * shellB k h σ) * (4 / k * (C₁ * (shellA k h σ *
          ((hazard k h)⁻¹ ^ 2 + σ ^ 2)))) := by gcongr; exact h1.trans (by gcongr)
      _ = C₁ / 2 * (shellA k h σ / (k * shellB k h σ) * ((hazard k h)⁻¹ ^ 2 + σ ^ 2)) := by
          field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have e1 : h * (hazard k h)⁻¹ ^ 2 ≤ E ^ 2 * (k * h⁻¹) := by
      have := pow_le_pow_left₀ hh.le N.ω_lo' 2
      calc _ = h ^ 2 * (h⁻¹ * (hazard k h)⁻¹ ^ 2) := by field_simp
        _ ≤ (E * (hazard k h * √k)) ^ 2 * (h⁻¹ * (hazard k h)⁻¹ ^ 2) := by gcongr
        _ = E ^ 2 * (√k ^ 2 * h⁻¹) := by field_simp
        _ = _ := by rw [hxx]
    have e2 := N.σ_up
    have hE1 : E ≤ E ^ 2 := by nlinarith
    calc _ = shellA k h σ / shellB k h σ * ((hazard k h)⁻¹ ^ 2 + σ ^ 2) / k := by field_simp
      _ ≤ E * h * ((hazard k h)⁻¹ ^ 2 + σ ^ 2) / k := by gcongr; exact N.ratio.2
      _ = E * (h * (hazard k h)⁻¹ ^ 2 + h * σ ^ 2) / k := by ring
      _ ≤ E * (E ^ 2 * (k * h⁻¹) + E ^ 2) / k := by gcongr; linarith
      _ = E ^ 3 * (h⁻¹ + (k : ℝ)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end FisherRaoGVI
