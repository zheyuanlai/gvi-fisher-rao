module

public import FisherRaoGVI.Objective
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Section 2.3: the retraction

It fixes the base point, has identity derivative at zero, its covariance part is the Riemannian
exponential map of the covariance part of (2.4), and the Riemannian update (2.9) is the retraction
of `-Δt grad ℰ`. -/

@[expose] public section

open Filter Topology
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

/-- `Retr_{(m, C)}(u, U) = (m + u, C^{1/2} exp(C^{-1/2} U C^{-1/2}) C^{1/2})`. -/
noncomputable def Retr (a : Param d) (ξ : Param d) : Param d :=
  retr a ξ.1 ((CFC.sqrt a.2)⁻¹ * ξ.2 * (CFC.sqrt a.2)⁻¹)

/-- The covariance part `½ tr(C⁻¹ U C⁻¹ W)` of the metric (2.4). -/
noncomputable def covInner (C U W : Mat d) : ℝ := (C⁻¹ * U * (C⁻¹ * W)).trace / 2

theorem metricInner_cov (a : Param d) (U W : Mat d) :
    metricInner a (0, U) (0, W) = covInner a.2 U W := by simp [metricInner, covInner]

/-- `C`, with velocity `C'`, is a geodesic of the covariance metric on the positive definite cone:
the Euler–Lagrange equation `d/dt ⟨C', Z⟩_C = ½ ∂_C ⟨C', C'⟩_C [Z]` holds for every symmetric `Z`. -/
structure IsCovGeodesic (C C' : ℝ → Mat d) : Prop where
  posDef : ∀ t, (C t).PosDef
  vel : ∀ t, HasDerivAt C (C' t) t
  eq : ∀ t, ∀ Z : Mat d, Zᵀ = Z → HasDerivAt (fun s => covInner (C s) (C' s) Z)
    (deriv (fun r : ℝ => covInner (C t + r • Z) (C' t) (C' t)) 0 / 2) t

namespace RetractionGeometryAux

open FlowAux

theorem mat_univ {C : ℝ → Mat d} {C' : Mat d} {t : ℝ} :
    HasDerivWithinAt C C' Set.univ t ↔ HasDerivAt C C' t := by
  open scoped Matrix.Norms.L2Operator in
  exact hasDerivWithinAt_univ

theorem sqrt_cancel {C : Mat d} (hC : C.PosDef) (U : Mat d) :
    CFC.sqrt C * ((CFC.sqrt C)⁻¹ * U * (CFC.sqrt C)⁻¹) * CFC.sqrt C = U := by
  have hd := (sqrt_posDef hC).det_pos.ne'.isUnit
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- The derivative of the metric in the base point. -/
theorem covInner_deriv {C : Mat d} (hC : C.PosDef) (U Z : Mat d) :
    deriv (fun r : ℝ => covInner (C + r • Z) U U) 0 = -(C⁻¹ * Z * C⁻¹ * U * (C⁻¹ * U)).trace := by
  have h0 : C + (0 : ℝ) • Z = C := by simp
  have h1 : HasDerivWithinAt (fun r : ℝ => C + r • Z) Z Set.univ 0 :=
    mat_iff.2 fun i j => by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (Z i j)).const_add (C i j)
      rw [one_mul] at this
      exact this.hasDerivWithinAt
  have h2 := mat_inv h1 (by rw [h0]; exact hC.isUnit)
  have h3 := (mat_trace (mat_mul (mat_mul_const U h2) (mat_mul_const U h2))).div_const 2
  rw [hasDerivWithinAt_univ] at h3
  refine (h3.congr_deriv ?_).deriv
  simp only [h0, Matrix.trace_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  rw [Matrix.trace_mul_comm (C⁻¹ * U) (C⁻¹ * Z * C⁻¹ * U)]
  ring

theorem mat_exp (W : Mat d) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => NormedSpace.exp (s • W)) (NormedSpace.exp (t • W) * W)
      Set.univ t := by
  open scoped Matrix.Norms.L2Operator in
  exact (hasDerivAt_exp_smul_const W t).hasDerivWithinAt

theorem exp_mul_neg (W : Mat d) : NormedSpace.exp W * NormedSpace.exp (-W) = 1 := by
  rw [Matrix.exp_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.isUnit_exp W))]

/-- The weak geodesic equation in terms of `A = C⁻¹ C'` and the precision. -/
theorem geodesic_rhs {C : Mat d} (hC : C.PosDef) (U Z : Mat d) :
    deriv (fun r : ℝ => covInner (C + r • Z) U U) 0 / 2 =
      -((C⁻¹ * U) * (C⁻¹ * U) * C⁻¹ * Z).trace / 2 := by
  rw [covInner_deriv hC]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Along a geodesic `A = C⁻¹ C'` is constant. -/
theorem geodesic_const {C C' : ℝ → Mat d} (hC : IsCovGeodesic C C') (t : ℝ) :
    (C t)⁻¹ * C' t = (C 0)⁻¹ * C' 0 := by
  have hs (t : ℝ) : (C' t)ᵀ = C' t := by
    ext i j
    have h1 := mat_iff.1 (mat_univ.2 (hC.vel t)) j i
    have h2 := mat_iff.1 (mat_univ.2 (hC.vel t)) i j
    have h3 : (fun s => C s j i) = fun s => C s i j := by
      funext s; exact congrFun (congrFun (SpectralAux.transpose_eq (hC.posDef s).posSemidef) i) j
    rw [h3] at h1
    exact (hasDerivWithinAt_univ.1 h1).unique (hasDerivWithinAt_univ.1 h2)
  have hi (t : ℝ) : ((C t)⁻¹)ᵀ = (C t)⁻¹ := SpectralAux.transpose_eq (hC.posDef t).inv.posSemidef
  have hP (t : ℝ) : HasDerivWithinAt (fun s => (C s)⁻¹ * C' s * (C s)⁻¹)
      (-((C t)⁻¹ * C' t * ((C t)⁻¹ * C' t) * (C t)⁻¹)) Set.univ t := by
    refine mat_iff.2 fun i j => ?_
    have h1 := (hC.eq t (Matrix.single i j 1 + Matrix.single j i 1) (by
      rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]))
    rw [geodesic_rhs (hC.posDef t)] at h1
    have e (M : Mat d) (hM : Mᵀ = M) :
        (M * (Matrix.single i j 1 + Matrix.single j i 1)).trace / 2 = M i j := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single, Matrix.trace_mul_single]
      have : M j i = M i j := congrFun (congrFun hM i) j
      simp [this]
    have e1 (s : ℝ) : covInner (C s) (C' s) (Matrix.single i j 1 + Matrix.single j i 1) =
        ((C s)⁻¹ * C' s * (C s)⁻¹) i j := by
      rw [covInner, ← Matrix.mul_assoc, e]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hi, hs, Matrix.mul_assoc]
    rw [neg_div, e _ (by simp only [Matrix.transpose_mul, hi, hs, Matrix.mul_assoc])] at h1
    simp only [e1] at h1
    exact h1.hasDerivWithinAt
  have hA (t : ℝ) (i j : Fin d) : HasDerivAt (fun s => ((C s)⁻¹ * C' s) i j) 0 t := by
    have h1 := mat_mul (hP t) (mat_univ.2 (hC.vel t))
    have h2 (s : ℝ) : (C s)⁻¹ * C' s * (C s)⁻¹ * C s = (C s)⁻¹ * C' s := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hC.posDef s).det_pos.ne'.isUnit,
        Matrix.mul_one]
    simp only [h2] at h1
    have h3 := hasDerivWithinAt_univ.1 (mat_iff.1 h1 i j)
    refine h3.congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc _ _ (C t),
      Matrix.nonsing_inv_mul _ (hC.posDef t).det_pos.ne'.isUnit, Matrix.mul_one,
      Matrix.mul_assoc ((C t)⁻¹ * C' t)]
    simp
  ext i j
  exact is_const_of_deriv_eq_zero (fun s => (hA s i j).differentiableAt) (fun s => (hA s i j).deriv)
    t 0

/-- A geodesic is `C₀ exp(t C₀⁻¹ C'₀)`. -/
theorem geodesic_eq {C C' : ℝ → Mat d} (hC : IsCovGeodesic C C') (t : ℝ) :
    C t = C 0 * NormedSpace.exp (t • ((C 0)⁻¹ * C' 0)) := by
  set A := (C 0)⁻¹ * C' 0 with hA
  have h1 (s : ℝ) : C' s = C s * A := by
    rw [hA, ← geodesic_const hC s, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hC.posDef s).det_pos.ne'.isUnit, Matrix.one_mul]
  have h2 (s : ℝ) (i j : Fin d) :
      HasDerivAt (fun s : ℝ => (C s * NormedSpace.exp (s • -A)) i j) 0 s := by
    have := mat_mul (mat_univ.2 (hC.vel s)) (mat_exp (-A) s)
    refine (hasDerivWithinAt_univ.1 (mat_iff.1 this i j)).congr_deriv ?_
    have hcomm : A * NormedSpace.exp (s • -A) = NormedSpace.exp (s • -A) * A := by
      open scoped Matrix.Norms.L2Operator in
      exact ((((Commute.refl A).neg_right).smul_right s).exp_right).eq
    rw [h1, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_assoc, hcomm]
    simp
  have h3 : C t * NormedSpace.exp (t • -A) = C 0 := by
    ext i j
    have := is_const_of_deriv_eq_zero (fun s => (h2 s i j).differentiableAt)
      (fun s => (h2 s i j).deriv) t 0
    simpa using this
  rw [← h3, Matrix.mul_assoc, smul_neg]
  have := exp_mul_neg (-(t • A))
  rw [neg_neg] at this
  rw [this, Matrix.mul_one]

end RetractionGeometryAux

open RetractionGeometryAux FlowAux

theorem Retr_zero {a : Param d} (ha : a.2.PosDef) : Retr a 0 = a := by
  simp [Retr, retr, sqrt_mul_sqrt ha]

/-- The retraction has identity derivative at zero. -/
theorem Retr_hasFDerivAt {a : Param d} (ha : a.2.PosDef) :
    HasFDerivAt (Retr a) (ContinuousLinearMap.id ℝ (Param d)) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let R := CFC.sqrt a.2
  let conj (A : Mat d) : Mat d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
    { toFun := fun M => A * M * A
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp }
  let T : Param d →L[ℝ] Mat d := (conj R⁻¹).comp (ContinuousLinearMap.snd ℝ (Vec d) (Mat d))
  have h1 : HasFDerivAt (NormedSpace.exp : Mat d → Mat d) (1 : Mat d →L[ℝ] Mat d) (T 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  have h3 := (conj R).hasFDerivAt.comp (0 : Param d) (h1.comp (0 : Param d) T.hasFDerivAt)
  have h4 := ((ContinuousLinearMap.fst ℝ (Vec d) (Mat d)).hasFDerivAt (x := (0 : Param d))).const_add
    a.1
  refine (h4.prodMk h3).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun ξ => Prod.ext rfl (sqrt_cancel ha ξ.2)

/-- The Riemannian update (2.9) is `Retr_a(-Δt grad ℰ(a))`. -/
theorem riemUpdate_eq_Retr {a : Param d} (ha : a.2.PosDef) (τ : ℝ) :
    riemUpdate V τ a = Retr a (-(τ • gradOf a (score V a) (meanHess V a))) := by
  have hd := (sqrt_posDef ha).det_pos.ne'.isUnit
  have h1 : (CFC.sqrt a.2)⁻¹ * (a.2 * meanHess V a * a.2 - a.2) * (CFC.sqrt a.2)⁻¹ =
      CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1 := by
    have h2 : (CFC.sqrt a.2)⁻¹ * a.2 = CFC.sqrt a.2 := by
      conv_lhs => rw [← sqrt_mul_sqrt ha]
      rw [sqrt_mul_sqrt ha]
      nth_rw 2 [← sqrt_mul_sqrt ha]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    have h3 : a.2 * (CFC.sqrt a.2)⁻¹ = CFC.sqrt a.2 := by
      nth_rw 1 [← sqrt_mul_sqrt ha]
      rw [Matrix.mul_nonsing_inv_cancel_right _ _ hd]
    rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.mul_nonsing_inv _ hd, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h2, Matrix.mul_assoc _ a.2, h3]
  refine Prod.ext ?_ ?_
  · simp [riemUpdate, riemStep, Retr, retr, gradOf]
  · simp only [riemUpdate, riemStep, Retr, retr, gradOf, Prod.snd_neg, Prod.smul_snd]
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, h1, ← smul_neg, neg_sub]

/-- The curve `t ↦ Retr_a(0, t U)` has constant mean, and its covariance is a geodesic with initial
position `C` and initial velocity `U`. -/
theorem Retr_geodesic {a : Param d} (ha : a.2.PosDef) {U : Mat d} (hU : Uᵀ = U) :
    ∃ C' : ℝ → Mat d, IsCovGeodesic (fun t : ℝ => (Retr a (0, t • U)).2) C' ∧
      (Retr a (0, (0 : ℝ) • U)).2 = a.2 ∧ C' 0 = U := by
  set R := CFC.sqrt a.2 with hR
  set W := R⁻¹ * U * R⁻¹ with hW
  have hd := (sqrt_posDef ha).det_pos.ne'.isUnit
  have hs := OptimumAux.sqrt_transpose ha
  have hWs : Wᵀ = W := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hs, hU,
      Matrix.mul_assoc]
  have e0 (t : ℝ) : (Retr a (0, t • U)).2 = R * NormedSpace.exp (t • W) * R := by
    simp only [Retr, retr, Matrix.mul_smul, Matrix.smul_mul, ← hR, ← hW]
  have hpos (t : ℝ) : (R * NormedSpace.exp (t • W) * R).PosDef :=
    retr_posDef ha 0 (W := t • W) (by rw [Matrix.IsSymm, Matrix.transpose_smul, hWs])
  have hinv (t : ℝ) : (R * NormedSpace.exp (t • W) * R)⁻¹ * (R * (NormedSpace.exp (t • W) * W) * R) =
      R⁻¹ * W * R := by
    have he := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp (t • W))
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.nonsing_inv_mul_cancel_left _ _ he]
  have hvel (t : ℝ) : HasDerivWithinAt (fun s : ℝ => R * NormedSpace.exp (s • W) * R)
      (R * (NormedSpace.exp (t • W) * W) * R) Set.univ t :=
    mat_mul_const R (mat_const_mul R (mat_exp W t))
  refine ⟨fun t => R * (NormedSpace.exp (t • W) * W) * R, ?_, by rw [e0]; simp [sqrt_mul_sqrt ha, hR],
    by simpa using sqrt_cancel ha U⟩
  simp only [e0]
  refine ⟨hpos, fun t => mat_univ.1 (hvel t), fun t Z _ => ?_⟩
  rw [geodesic_rhs (hpos t), hinv]
  simp only [covInner, hinv]
  have h1 := (mat_trace (mat_const_mul (R⁻¹ * W * R)
    (mat_mul_const Z (mat_inv (hvel t) (hpos t).isUnit)))).div_const 2
  refine (hasDerivWithinAt_univ.1 h1).congr_deriv ?_
  rw [hinv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]

/-- Geodesics are determined by their initial position and velocity. -/
theorem IsCovGeodesic.unique {C C' D D' : ℝ → Mat d} (hC : IsCovGeodesic C C')
    (hD : IsCovGeodesic D D') (h0 : C 0 = D 0) (h1 : C' 0 = D' 0) (t : ℝ) : C t = D t := by
  rw [geodesic_eq hC, geodesic_eq hD, h0, h1]

/-- With the mean held fixed, the covariance part of the retraction is the Riemannian exponential
map: the value at time one of the geodesic starting at `C` with velocity `U`. -/
theorem Retr_eq_exp {a : Param d} (ha : a.2.PosDef) {U : Mat d} (hU : Uᵀ = U) {C C' : ℝ → Mat d}
    (hC : IsCovGeodesic C C') (h0 : C 0 = a.2) (h1 : C' 0 = U) : (Retr a (0, U)).2 = C 1 := by
  obtain ⟨D', hD, h2, h3⟩ := Retr_geodesic ha hU
  have := hC.unique hD (h0.trans h2.symm) (h1.trans h3.symm) 1
  rw [this, one_smul]

end FisherRaoGVI
