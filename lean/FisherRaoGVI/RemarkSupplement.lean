module

public import FisherRaoGVI.Remarks
public import FisherRaoGVI.BuresWasserstein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! # Remaining claims of Remarks 2.2, 3.2 and 6.2 -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

namespace RemarkSupplementAux

variable {d : ℕ}

theorem act_mul (A B : Mat d) (v : Vec d) : act (A * B) v = act A (act B v) := by simp [act]

theorem inv_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Mat d))⁻¹ = c⁻¹ • (1 : Mat d) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_mul, one_smul]

theorem sqrt_smul_one {c : ℝ} (hc : 0 < c) : CFC.sqrt (c • (1 : Mat d)) = √c • (1 : Mat d) := by
  refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg c) zero_le_one)
  rw [smul_mul_smul_comm, Real.mul_self_sqrt hc.le, one_mul]

theorem hasDerivAt_sinh (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  rw [show Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 from funext Real.sinh_eq,
    Real.cosh_eq]
  refine (((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_neg t).exp).div_const 2).congr_deriv ?_
  ring

theorem hasDerivAt_cosh (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  rw [show Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 from funext Real.cosh_eq,
    Real.sinh_eq]
  refine (((Real.hasDerivAt_exp t).fun_add (hasDerivAt_neg t).exp).div_const 2).congr_deriv ?_
  ring

/-- The first coordinate of the geodesic used in Remark 2.2. -/
theorem hasDerivAt_tanh' (t : ℝ) :
    HasDerivAt (fun t => 2 + Real.sinh t / Real.cosh t) (1 / Real.cosh t ^ 2) t := by
  have hc := Real.cosh_pos t
  have h := ((hasDerivAt_sinh t).fun_div (hasDerivAt_cosh t) hc.ne').const_add 2
  refine h.congr_deriv ?_
  have := Real.cosh_sq t
  congr 1
  linear_combination this

theorem hasDerivAt_sech_sq (t : ℝ) :
    HasDerivAt (fun t => 1 / Real.cosh t ^ 2) (-2 * Real.sinh t / Real.cosh t ^ 3) t := by
  have hc := Real.cosh_pos t
  have h := ((hasDerivAt_cosh t).fun_pow 2).fun_inv (by positivity)
  simp only [one_div]
  refine h.congr_deriv ?_
  field_simp
  norm_num
  ring

theorem hasDerivAt_sech_sinh (t : ℝ) :
    HasDerivAt (fun t => -Real.sinh t / Real.cosh t ^ 3)
      ((3 * Real.sinh t ^ 2 - Real.cosh t ^ 2) / Real.cosh t ^ 4) t := by
  have hc := Real.cosh_pos t
  have h := (hasDerivAt_sinh t).fun_neg.fun_div ((hasDerivAt_cosh t).fun_pow 3)
    (by positivity)
  refine h.congr_deriv ?_
  field_simp
  norm_num
  ring

/-- `Tan.mk` as a continuous linear map. -/
noncomputable def mkL (d : ℕ) : Vec d × Mat d →L[ℝ] Tan d :=
  LinearMap.toContinuousLinearMap
    { toFun p := Tan.mk p.1 p.2
      map_add' p q := Tan.ext rfl (by
        change (2⁻¹ : ℝ) • (p.2 + q.2 + (p.2 + q.2)ᵀ) =
          (2⁻¹ : ℝ) • (p.2 + p.2ᵀ) + (2⁻¹ : ℝ) • (q.2 + q.2ᵀ)
        rw [Matrix.transpose_add]; module)
      map_smul' c p := Tan.ext rfl (by
        change (2⁻¹ : ℝ) • (c • p.2 + (c • p.2)ᵀ) = c • (2⁻¹ : ℝ) • (p.2 + p.2ᵀ)
        rw [Matrix.transpose_smul]; module) }

section
open scoped Matrix.Norms.L2Operator

theorem hasDerivWithinAt_ofParam {a : ℝ → Param d} {u : Vec d} {U : Mat d} {s : Set ℝ} {t : ℝ}
    (h1 : HasDerivWithinAt (fun s => (a s).1) u s t)
    (h2 : HasDerivWithinAt (fun s => (a s).2) U s t) :
    HasDerivWithinAt (fun s => Tan.ofParam (a s)) (Tan.mk u U) s t :=
  (mkL d).hasFDerivAt.comp_hasDerivWithinAt t (h1.prodMk (h2.sub_const 1))

theorem hasDerivWithinAt_conj (A B : Mat d) {C : ℝ → Mat d} {U : Mat d} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt C U s t) :
    HasDerivWithinAt (fun s => A * C s * B) (A * U * B) s t :=
  (h.const_mul A).mul_const B

end

end RemarkSupplementAux

open RemarkSupplementAux

/-! ## Remark 2.2 -/

namespace GeodesicConvexity

/-- `metric` is the Fisher–Rao metric (2.4) in dimension one. -/
theorem metric_eq_metricSq (m c u v : ℝ) (hc : 0 < c) :
    metricSq (WithLp.toLp 2 fun _ => m, c • (1 : Mat 1)) (WithLp.toLp 2 fun _ => u) (v • (1 : Mat 1)) =
      ![u, v] ⬝ᵥ metric ![m, c] *ᵥ ![u, v] := by
  have h := Real.sq_sqrt hc.le
  have h' := Real.sqrt_pos.2 hc
  rw [metricSq, sqrt_smul_one hc, inv_smul_one hc, inv_smul_one h']
  simp [act, frobSq, metric, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    PiLp.inner_apply, mul_pow, h]
  field_simp

/-- `x` is a geodesic of `metric` on `(-r, r)`, staying in the half plane `c > 0`, with velocity
`y`: `x' = y` and `y'ₖ = -∑ Γᵏᵢⱼ(x) yᵢ yⱼ`. -/
structure IsGeodesic (r : ℝ) (x y : ℝ → Fin 2 → ℝ) : Prop where
  pos : ∀ t ∈ Set.Ioo (-r) r, 0 < x t 1
  vel : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt x (y t) t
  acc : ∀ t ∈ Set.Ioo (-r) r,
    HasDerivAt y (fun k => -∑ i, ∑ j, christoffel k i j (x t) * y t i * y t j) t

/-- Remark 2.2: the objective is not geodesically convex. -/
theorem not_geodesically_convex :
    ∃ r : ℝ, 0 < r ∧ ∃ x y : ℝ → Fin 2 → ℝ, IsGeodesic r x y ∧
      ¬ ConvexOn ℝ (Set.Ioo (-r) r) (fun t => obj (x t)) := by
  have hlog (x : ℝ) (h1 : 1 < x) (h2 : x < 5) : Real.log x ∈ Set.Ioo (-Real.log 5) (Real.log 5) :=
    ⟨by linarith [Real.log_pos h1, Real.log_pos (by norm_num : (1 : ℝ) < 5)],
      Real.log_lt_log (by linarith) h2⟩
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨Real.log 5, h5,
    fun t => ![2 + Real.sinh t / Real.cosh t, 1 / 2 * (1 / Real.cosh t ^ 2)],
    fun t => ![1 / Real.cosh t ^ 2, -Real.sinh t / Real.cosh t ^ 3], ⟨fun t _ => ?_, fun t _ => ?_,
      fun t _ => ?_⟩, fun hconv => ?_⟩
  · have := Real.cosh_pos t
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  · refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact hasDerivAt_tanh' t
    · refine ((hasDerivAt_sech_sq t).const_mul (1 / 2)).congr_deriv ?_
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · have hc := Real.cosh_pos t
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := christoffel_eq (2 + Real.sinh t / Real.cosh t)
      (1 / 2 * (1 / Real.cosh t ^ 2)) (by positivity)
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · refine (hasDerivAt_sech_sq t).congr_deriv ?_
      simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, g1, g2, g5, g6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · refine (hasDerivAt_sech_sinh t).congr_deriv ?_
      simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two, g3, g4, g7, g8,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      linear_combination -Real.cosh t * Real.cosh_sq t
  · have h := hconv.2 (⟨by linarith, h5⟩ : (0 : ℝ) ∈ Set.Ioo (-Real.log 5) (Real.log 5))
      (hlog 4 (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h4 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.log 4 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      simp
    rw [h4] at h
    simp only [obj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.sinh_log two_pos, Real.cosh_log two_pos, Real.sinh_log four_pos, Real.cosh_log four_pos,
      Real.sinh_zero, Real.cosh_zero, smul_eq_mul] at h
    norm_num at h
    have e : 2 * Real.log (8 / 25) = Real.log (1 / 2) + Real.log (32 / 289)
        + Real.log (1156 / 625) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1156 / 625)
    norm_num at e this
    linarith

end GeodesicConvexity

/-! ## Remark 3.2 -/

/-- If the smallest eigenvalue of `C₀` is `l < 1/2`, the smallest eigenvalue of `C_t` reaches `1/2`
exactly at time `log ((1 - l) / l)`. -/
theorem gaussian_recovery_covariance {d : ℕ} {a : ℝ → Param d} (hf : IsFlow (stdV d) a) {l : ℝ}
    (hl : 0 < l) (hl' : l < 1 / 2) (h0 : l • (1 : Mat d) ≤ (a 0).2) {v : Vec d} (hv : v ≠ 0)
    (hv' : act (a 0).2 v = l • v) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) • (1 : Mat d) ≤ (a t).2 ↔ Real.log ((1 - l) / l) ≤ t := by
  rw [← not_lt, ← gaussian_recovery_time hl hl' ht, not_lt]
  constructor
  · intro h
    have h1 := (smul_one_le_iff (posDef_isSymm (hf.posDef t ht))).1 h v
    rw [gaussian_flow_eigenvalue hf hl hv' ht, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  · intro h
    have h1 := flow_cov_lower stdV_normalized hf hl h0 ht
    rw [one_mul] at h1
    exact (smul_le_smul_of_nonneg_right h zero_le_one).trans h1

/-! ## Remark 6.2 -/

/-- The Bures–Wasserstein flow with fixed preconditioner `Q`, in the original coordinates. -/
structure IsBWFlow {d : ℕ} (V : Vec d → ℝ) (Q : Mat d) (a : ℝ → Param d) : Prop where
  posDef : ∀ t, 0 ≤ t → (a t).2.PosDef
  mean : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (a s).1) (act Q (score V (a t))) (Set.Ici 0) t
  cov : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (a s).2)
    ((2 : ℝ) • Q - Q * meanHess V (a t) * (a t).2 - (a t).2 * meanHess V (a t) * Q) (Set.Ici 0) t

/-- `a` is a flow preconditioned by `C⋆` exactly when it is a standard flow in `C⋆`-normalized
coordinates. -/
theorem isBWFlow_pull {d : ℕ} {V : Vec d → ℝ} (hV : UniformCurvature V) {opt : Param d}
    (ho : IsOptimal V opt) {a : ℝ → Param d} :
    IsBWFlow V opt.2 a ↔ IsBWFlow (pullV V (CFC.sqrt opt.2) opt.1) 1
      (fun t => pullA (CFC.sqrt opt.2) opt.1 (a t)) := by
  have hs := posDef_isSymm (sqrt_posDef ho.posDef)
  have hq := sqrt_mul_sqrt ho.posDef
  have hS : IsUnit (CFC.sqrt opt.2).det := (sqrt_posDef ho.posDef).det_pos.ne'.isUnit
  set S := CFC.sqrt opt.2
  refine ⟨fun hf => ⟨fun t ht => (pullA_posDef hS).2 (hf.posDef t ht), fun t ht => ?_,
    fun t ht => ?_⟩, fun hf => ?_⟩
  · have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ : Vec d →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivWithinAt
      t ((hf.mean t ht).sub_const opt.1)
    refine h1.congr_deriv ?_
    rw [score_pull hS hV (hf.posDef t ht), hs.eq]
    change act S⁻¹ (act _ _) = _
    rw [← act_mul, ← act_mul, ← hq, one_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hS]
  · have h1 := hasDerivWithinAt_conj S⁻¹ S⁻¹ᵀ (hf.cov t ht)
    convert h1 using 1
    · rfl
    rw [meanHess_pull hS hV (hf.posDef t ht), Matrix.transpose_nonsing_inv, hs.eq, ← hq]
    simp only [pullA, Matrix.transpose_nonsing_inv, hs.eq, mul_sub, sub_mul, mul_assoc, one_mul,
      mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hS,
      Matrix.mul_nonsing_inv_cancel_left _ _ hS, Matrix.mul_nonsing_inv _ hS]
  · have hp t (ht : 0 ≤ t) : (a t).2.PosDef := (pullA_posDef hS).1 (hf.posDef t ht)
    refine ⟨hp, fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) S : Vec d →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivWithinAt
        t (hf.mean t ht)).add_const opt.1
      have e : (fun s => (a s).1) = fun s => act S (pullA S opt.1 (a s)).1 + opt.1 := by
        funext s
        rw [pullA, ← act_mul, Matrix.mul_nonsing_inv _ hS]
        simp [act]
      rw [e]
      refine h1.congr_deriv ?_
      rw [score_pull hS hV (hp t ht), hs.eq]
      change act S (act _ _) = _
      rw [← act_mul, ← act_mul, mul_one, hq]
    · have h1 := hasDerivWithinAt_conj S S (hf.cov t ht)
      have e : (fun s => (a s).2) = fun s => S * (pullA S opt.1 (a s)).2 * S := by
        funext s
        simp only [pullA, Matrix.transpose_nonsing_inv, hs.eq, mul_assoc,
          Matrix.mul_nonsing_inv_cancel_left _ _ hS, Matrix.nonsing_inv_mul _ hS, mul_one]
      rw [e]
      convert h1 using 1
      rw [meanHess_pull hS hV (hp t ht), hs.eq, ← hq]
      simp only [pullA, Matrix.transpose_nonsing_inv, hs.eq, mul_sub, sub_mul, mul_assoc, one_mul,
        mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hS,
        Matrix.nonsing_inv_mul_cancel_left _ _ hS, Matrix.mul_nonsing_inv_cancel_left _ _ hS]

/-- The standard flow in displacement coordinates is the flow of `fieldBW`. -/
theorem isBWFlow_field {d : ℕ} {V : Vec d → ℝ} (hV : UniformCurvature V) {a : ℝ → Param d}
    (hf : IsBWFlow V 1 a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Tan.ofParam (a s)) (fieldBW V (Tan.ofParam (a t))) (Set.Ici 0) t := by
  have hp : (Tan.ofParam (a t)).param = a t := by
    have h : ((a t).2 - 1)ᵀ = (a t).2 - 1 := by
      rw [Matrix.transpose_sub, (posDef_isSymm (hf.posDef t ht)).eq, Matrix.transpose_one]
    refine Prod.ext rfl ?_
    change 1 + (Tan.mk (a t).1 ((a t).2 - 1)).mat = _
    rw [Tan.mat_mk h, add_sub_cancel]
  have h1 := hf.mean t ht
  have h2 := hf.cov t ht
  rw [show act (1 : Mat d) (score V (a t)) = score V (a t) by simp [act]] at h1
  rw [one_mul, mul_one] at h2
  rw [fieldBW, hp]
  exact hasDerivWithinAt_ofParam h1 h2

end FisherRaoGVI
