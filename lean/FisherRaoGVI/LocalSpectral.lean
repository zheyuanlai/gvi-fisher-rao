module

public import FisherRaoGVI.LocalDefs
public import FisherRaoGVI.WeightedHessian
public import FisherRaoGVI.Expansion
public import FisherRaoGVI.KL
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Tactic

/-! # Theorem 6.1: spectral bounds for the linearized flow -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} {V : Vec d → ℝ}

namespace LocalSpectralAux

theorem act_apply (M : Mat d) (v : Vec d) (i : Fin d) : act M v i = ∑ j, M i j * v j := by
  simp [act, Matrix.mulVec, dotProduct]

theorem act_one (v : Vec d) : act 1 v = v := by simp [act]

theorem act_mul (A B : Mat d) (v : Vec d) : act A (act B v) = act (A * B) v := by
  simp [act]

theorem act_symm {M : Mat d} (h : M.IsSymm) (v w : Vec d) :
    inner ℝ v (act M w) = inner ℝ (act M v) w := by
  simp only [PiLp.inner_apply, act_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.apply i j]; ring

theorem normalized (hV : UniformCurvature V) : ∃ α β : ℝ, Normalized V α β := by
  obtain ⟨α, β, h0, h1, h2⟩ := hV.bounds
  exact ⟨α, β, hV.contDiff, h0, h1, fun θ => by simpa using h2 θ⟩

section Deriv

open scoped Matrix.Norms.L2Operator

/-- `M ↦ act M` as a continuous linear map. -/
noncomputable def actL (d : ℕ) : Mat d →L[ℝ] Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }

theorem actL_apply (M : Mat d) (v : Vec d) : actL d M v = act M v := rfl

/-- `(m, S) ↦ m + S z`. -/
noncomputable def ev (z : Vec d) : Vec d × Mat d →L[ℝ] Vec d :=
  ContinuousLinearMap.fst ℝ _ _ + ((actL d).flip z).comp (ContinuousLinearMap.snd ℝ _ _)

theorem ev_apply (z : Vec d) (p : Vec d × Mat d) : ev z p = p.1 + act p.2 z := rfl

theorem ev_continuous : Continuous (ev : Vec d → _) := by
  unfold ev; fun_prop

theorem ev_norm (z : Vec d) (p : Vec d × Mat d) : ‖ev z p‖ ≤ (1 + ‖z‖) * ‖p‖ := by
  rw [ev_apply]
  have h1 : ‖act p.2 z‖ ≤ ‖p.2‖ * ‖z‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) p.2).le_opNorm z
  have h2 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h3 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  calc _ ≤ ‖p.1‖ + ‖act p.2 z‖ := norm_add_le _ _
    _ ≤ ‖p‖ + ‖p‖ * ‖z‖ := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

theorem phi_deriv {α β : ℝ} (h : Normalized V α β) (i : Fin d) {w : Vec d → ℝ} (hw : Continuous w)
    (hw' : ∀ z, |w z| ≤ 1 + ‖z‖) :
    ∃ L : Vec d × Mat d →L[ℝ] ℝ,
      HasFDerivAt (fun p : Vec d × Mat d => ∫ z, gradient V (p.1 + act p.2 z) i * w z ∂stdG d) L
        (0, 1) ∧
      ∀ p, L p = ∫ z, act (hess V z) (p.1 + act p.2 z) i * w z ∂stdG d := by
  have hβ : 0 ≤ β := h.pos.le.trans h.le
  have hc := h.gradient_entry_contDiff i
  have hd := hc.differentiable one_ne_zero
  have hLip (x y : Vec d) : |gradient V x i - gradient V y i| ≤ β * ‖x - y‖ := by
    have h1 := h.gradient_lipschitz.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hβ] at h1
    refine le_trans ?_ h1
    simpa using PiLp.norm_apply_le (gradient V x - gradient V y) i
  have h01 (z : Vec d) : ev z (0, 1) = z := by simp [ev_apply, act_one]
  have hsq : Integrable (fun z : Vec d => β * (1 + ‖z‖) ^ 2) (stdG d) := by
    refine Integrable.const_mul ?_ _
    refine (((integrable_const (2 : ℝ)).add ((integrable_norm_sq (d := d)).const_mul 2))).mono'
      (by fun_prop) (.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (1 - ‖z‖)]
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ) (μ := stdG d) (s := Set.univ)
    (x₀ := ((0, 1) : Vec d × Mat d))
    (F := fun p z => gradient V (ev z p) i * w z)
    (F' := fun z => w z • (fderiv ℝ (fun x => gradient V x i) z).comp (ev z))
    (bound := fun z => β * (1 + ‖z‖) ^ 2) Filter.univ_mem ?_ ?_ ?_ ?_ hsq ?_
  · refine ⟨_, key.2, fun p => ?_⟩
    rw [ContinuousLinearMap.integral_apply key.1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    obtain ⟨L, hL, hL'⟩ := h.gradient_entry_hasFDerivAt z (ev z p) i
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hL.fderiv, hL',
      smul_eq_mul, act_apply, ← ev_apply]
    ring
  · intro p _
    refine Continuous.aestronglyMeasurable ?_
    exact (hc.continuous.comp (ev_continuous.clm_apply continuous_const)).mul hw
  · have h1 : Integrable (fun z : Vec d => |gradient V 0 i| * (1 + ‖z‖) ^ 2) (stdG d) := by
      by_cases hb : β = 0
      · exact absurd hb (h.pos.trans_le h.le).ne'
      · refine (hsq.const_mul (|gradient V 0 i| / β)).congr (.of_forall fun z => ?_)
        simp only
        field_simp
    refine (h1.add hsq).mono' ?_ (.of_forall fun z => ?_)
    · exact ((hc.continuous.comp (ev_continuous.clm_apply continuous_const)).mul
        hw).aestronglyMeasurable
    · simp only [h01, Pi.add_apply, norm_mul, Real.norm_eq_abs]
      have h2 := hLip z 0
      rw [sub_zero] at h2
      have h3 : |gradient V z i| ≤ |gradient V 0 i| + β * ‖z‖ := by
        linarith [abs_sub_abs_le_abs_sub (gradient V z i) (gradient V 0 i)]
      have hz := norm_nonneg z
      calc _ ≤ (|gradient V 0 i| + β * ‖z‖) * (1 + ‖z‖) := by
            gcongr; exact hw' z
        _ ≤ _ := by
            have := abs_nonneg (gradient V 0 i)
            nlinarith [mul_nonneg this hz, mul_nonneg this (sq_nonneg ‖z‖), mul_nonneg hβ hz,
              mul_nonneg hβ (sq_nonneg ‖z‖)]
  · refine Continuous.aestronglyMeasurable ?_
    exact hw.smul ((hc.continuous_fderiv one_ne_zero).clm_comp ev_continuous)
  · refine .of_forall fun z p _ => ?_
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ (β * ‖ev z p - ev z (0, 1)‖) * (1 + ‖z‖) := by
          gcongr
          · exact hLip _ _
          · exact hw' z
      _ ≤ (β * ((1 + ‖z‖) * ‖p - (0, 1)‖)) * (1 + ‖z‖) := by
          rw [← map_sub]; gcongr; exact ev_norm z _
      _ = _ := by ring
  · refine .of_forall fun z => ?_
    have h1 : HasFDerivAt (fun x => gradient V x i) (fderiv ℝ (fun x => gradient V x i) z)
        (ev z (0, 1)) := by rw [h01]; exact (hd z).hasFDerivAt
    have h2 := (h1.comp ((0, 1) : Vec d × Mat d) (ev z).hasFDerivAt).mul_const (w z)
    exact h2


/-- `ξ ↦ ξ.vec`. -/
noncomputable def vecL (d : ℕ) : Tan d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := Tan.vec, map_add' := Tan.vec_add, map_smul' := Tan.vec_smul }

/-- `ξ ↦ ξ.mat`. -/
noncomputable def matL (d : ℕ) : Tan d →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap
    { toFun := Tan.mat, map_add' := Tan.mat_add, map_smul' := Tan.mat_smul }

/-- `(u, M) ↦ Tan.mk u M`. -/
noncomputable def mkL (d : ℕ) : Vec d × Mat d →L[ℝ] Tan d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Tan.mk p.1 p.2
      map_add' := fun p q => Tan.ext rfl (by
        change (2⁻¹ : ℝ) • ((p.2 + q.2) + (p.2 + q.2)ᵀ) =
          (2⁻¹ : ℝ) • (p.2 + p.2ᵀ) + (2⁻¹ : ℝ) • (q.2 + q.2ᵀ)
        rw [Matrix.transpose_add, ← smul_add]; congr 1; abel)
      map_smul' := fun c p => Tan.ext rfl (by
        change (2⁻¹ : ℝ) • ((c • p.2) + (c • p.2)ᵀ) = c • (2⁻¹ : ℝ) • (p.2 + p.2ᵀ)
        rw [Matrix.transpose_smul, ← smul_add, smul_comm]) }

theorem vecL_apply (ξ : Tan d) : vecL d ξ = ξ.vec := rfl
theorem matL_apply (ξ : Tan d) : matL d ξ = ξ.mat := rfl
theorem mkL_apply (p : Vec d × Mat d) : mkL d p = Tan.mk p.1 p.2 := rfl

theorem frobSq_le (ξ : Tan d) : frobSq ξ.mat ≤ 2 * ‖ξ‖ ^ 2 := by
  rw [Tan.norm_sq]; nlinarith [sq_nonneg ‖ξ.vec‖]

theorem affine_diag {X U : Mat d} {w : Fin d → ℝ} (h1 : U * Uᵀ = 1)
    (h3 : X = U * Matrix.diagonal w * Uᵀ) (b : ℝ) :
    1 + b • X = U * Matrix.diagonal (fun i => 1 + b * w i) * Uᵀ := by
  have : Matrix.diagonal (fun i => 1 + b * w i) = (1 : Mat d) + b • Matrix.diagonal w := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1,
    ← h3]

/-- For small `X`, `1 + X` is positive definite. -/
theorem posDef_of_small {ξ : Tan d} (h : ‖ξ‖ < 1 / 2) : (1 + ξ.mat).PosDef := by
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag (M := ξ.mat) ξ.mat_transpose
  have hf := frobSq_le ξ
  rw [h3, frobSq_diag h2] at hf
  have hw : ∀ i, 0 < 1 + w i := fun i => by
    have h4 : w i ^ 2 ≤ ∑ j, w j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    nlinarith [norm_nonneg ξ]
  have h5 := affine_diag h1 h3 1
  simp only [one_smul, one_mul] at h5
  rw [h5, ← Matrix.conjTranspose_eq_transpose_of_trivial U]
  exact (Matrix.PosDef.diagonal hw).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit (Units.mk U Uᵀ h1 h2).isUnit)

/-- `‖√(1 + X) - 1 - X / 2‖_F ≤ ‖X‖_F²`. -/
theorem sqrt_remainder {X : Mat d} (hX : X.IsSymm) (hp : (1 + X).PosDef) :
    frobSq (CFC.sqrt (1 + X) - 1 - (2⁻¹ : ℝ) • X) ≤ frobSq X ^ 2 := by
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag hX
  have h6 := affine_diag h1 h3 1
  simp only [one_smul, one_mul] at h6
  have hw : ∀ i, 0 ≤ 1 + w i := by
    have := hp.posSemidef.nonneg
    rw [h6] at this
    refine (smul_one_le_diag_iff (c := 0) h1 h2).1 (by simpa using this)
  rw [sub_sub, affine_diag h1 h3 2⁻¹, h6, sqrt_diag h2 hw, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub, frobSq_diag h2]
  conv_rhs => rw [h3, frobSq_diag h2]
  have h8 : ∀ i, (√(1 + w i) - (1 + 2⁻¹ * w i)) ^ 2 ≤ (w i ^ 2) ^ 2 := fun i => by
    set s := √(1 + w i) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs1 : w i = s ^ 2 - 1 := by rw [hs, Real.sq_sqrt (hw i)]; ring
    have h9 : s - (1 + 2⁻¹ * w i) = -((s - 1) ^ 2 / 2) := by rw [hs1]; ring
    have h10 : (s - 1) ^ 2 / 2 ≤ w i ^ 2 := by
      rw [hs1]; nlinarith [mul_nonneg (sq_nonneg (s - 1)) hs0, mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg s)]
    rw [h9, neg_sq]
    exact pow_le_pow_left₀ (by positivity) h10 2
  refine (Finset.sum_le_sum fun i _ => h8 i).trans ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg _

/-- `ξ ↦ (u, √(1 + X))` has derivative `(u, X / 2)` at the origin. -/
theorem root_deriv : HasFDerivAt (fun ξ : Tan d => (ξ.vec, CFC.sqrt (1 + ξ.mat)))
    ((vecL d).prod ((2⁻¹ : ℝ) • matL d)) 0 := by
  refine (vecL d).hasFDerivAt.prodMk ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun ξ : Tan d => ‖ξ‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (‖matL d‖ * √2) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Tan d) (by norm_num : (0 : ℝ) < 1 / 2)] with ξ hξ
    rw [mem_ball_zero_iff] at hξ
    have hp := posDef_of_small hξ
    set D : Mat d := CFC.sqrt (1 + ξ.mat) - 1 - (2⁻¹ : ℝ) • ξ.mat with hD
    have hDs : Dᵀ = D := by
      rw [hD]
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        ξ.mat_transpose, (posDef_isSymm (sqrt_posDef hp)).eq]
    have h1 : CFC.sqrt (1 + (0 + ξ).mat) - CFC.sqrt (1 + (0 : Tan d).mat) -
        ((2⁻¹ : ℝ) • matL d) ξ = matL d (Tan.mk 0 D) := by
      rw [matL_apply, Tan.mat_mk hDs, zero_add, Tan.mat_zero, add_zero, CFC.sqrt_one]
      rfl
    have h2 : ‖Tan.mk 0 D‖ ^ 2 ≤ (√2 * ‖ξ‖ ^ 2) ^ 2 := by
      rw [Tan.norm_sq, Tan.mat_mk hDs, Tan.vec_mk, norm_zero]
      have h3 := sqrt_remainder ξ.mat_transpose hp
      rw [← hD] at h3
      have h4 := frobSq_le ξ
      have h5 := frobSq_nonneg ξ.mat
      have h6 : frobSq ξ.mat ^ 2 ≤ (2 * ‖ξ‖ ^ 2) ^ 2 := pow_le_pow_left₀ h5 h4 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    rw [h1, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ 2), mul_assoc]
    refine ((matL d).le_opNorm _).trans ?_
    gcongr
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · simpa using (Asymptotics.isLittleO_norm_pow_id (E' := Tan d) one_lt_two)


/-- `E ∇V(m + S Z)`. -/
noncomputable def GG (V : Vec d → ℝ) (p : Vec d × Mat d) : Vec d :=
  WithLp.toLp 2 fun i => ∫ z, gradient V (p.1 + act p.2 z) i * 1 ∂stdG d

/-- `E ∇V(m + S Z) Zᵀ`. -/
noncomputable def KK (V : Vec d → ℝ) (p : Vec d × Mat d) : Mat d :=
  Matrix.of fun i j => ∫ z, gradient V (p.1 + act p.2 z) i * z j ∂stdG d

theorem GG_deriv {α β : ℝ} (h : Normalized V α β) :
    ∃ L : Vec d × Mat d →L[ℝ] Vec d, HasFDerivAt (GG V) L (0, 1) ∧
      ∀ p i, L p i = ∫ z, act (hess V z) (p.1 + act p.2 z) i ∂stdG d := by
  have h1 := fun i => phi_deriv h i (w := fun _ => 1) continuous_const
    (fun z => by rw [abs_one]; linarith [norm_nonneg z])
  choose L hL hL' using h1
  refine ⟨((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] Vec d).comp
    (ContinuousLinearMap.pi L), ?_, fun p i => ?_⟩
  · exact ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] Vec d).hasFDerivAt.comp
      ((0, 1) : Vec d × Mat d) (hasFDerivAt_pi.2 hL)
  · simpa using hL' i p

theorem KK_deriv {α β : ℝ} (h : Normalized V α β) :
    ∃ L : Vec d × Mat d →L[ℝ] Mat d, HasFDerivAt (KK V) L (0, 1) ∧
      ∀ p i j, L p i j = ∫ z, act (hess V z) (p.1 + act p.2 z) i * z j ∂stdG d := by
  have h1 := fun i j => phi_deriv h i (w := fun z => z j) (by fun_prop)
    (fun z => by
      have := PiLp.norm_apply_le z j
      rw [Real.norm_eq_abs] at this; linarith)
  choose L hL hL' using h1
  let e : (Fin d → Fin d → ℝ) →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
    { toFun := fun f => Matrix.of f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨e.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (L i)), ?_,
    fun p i j => hL' i j p⟩
  exact e.hasFDerivAt.comp ((0, 1) : Vec d × Mat d)
    (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 (hL i))

theorem GG_eq {α β : ℝ} (h : Normalized V α β) (m : Vec d) (S : Mat d) :
    GG V (m, S) = -score V (m, S * Sᵀ) := by
  ext i
  have h1 := integral_gradient_pairing h m (EuclideanSpace.single i 1) S 0
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero] at h1
  have h2 : ∀ z : Vec d, act 0 z = 0 := fun z => by simp [act]
  simp only [h2, add_zero, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
  simp only [GG, mul_one, PiLp.neg_apply]
  exact h1

theorem KK_eq {α β : ℝ} (h : Normalized V α β) (m : Vec d) (S : Mat d) :
    KK V (m, S) = meanHess V (m, S * Sᵀ) * S := by
  ext i j
  have h1 := integral_gradient_pairing h m 0 S (Matrix.single i j 1)
  rw [inner_zero_right, neg_zero, zero_add, Matrix.mul_assoc, Matrix.transpose_single,
    Matrix.trace_single_mul, one_smul] at h1
  rw [← h1]
  simp only [KK, Matrix.of_apply]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h2 : (0 : Vec d) + act (Matrix.single i j 1) z = EuclideanSpace.single i (z j) := by
    ext k
    rw [zero_add, act_apply]
    by_cases hk : i = k
    · subst hk; simp [Matrix.single_apply]
    · simp [hk, Ne.symm hk]
  simp only [h2, EuclideanSpace.inner_single_right, conj_trivial]
  ring

/-- Near the optimizer, the field is an algebraic expression in `C`, `√C`, `GG` and `KK`. -/
theorem field_eq {α β : ℝ} (h : Normalized V α β) {ξ : Tan d} (hp : (1 + ξ.mat).PosDef) :
    field V ξ = mkL d (-(actL d (1 + matL d ξ) (GG V (ξ.vec, CFC.sqrt (1 + ξ.mat)))),
      (1 + matL d ξ) - (1 + matL d ξ) * (KK V (ξ.vec, CFC.sqrt (1 + ξ.mat)) *
        CFC.sqrt (1 + ξ.mat))) := by
  have h1 : CFC.sqrt (1 + ξ.mat) * (CFC.sqrt (1 + ξ.mat))ᵀ = 1 + ξ.mat := by
    rw [(posDef_isSymm (sqrt_posDef hp)).eq, sqrt_mul_sqrt hp]
  rw [GG_eq h, KK_eq h, h1, Matrix.mul_assoc (meanHess V _), sqrt_mul_sqrt hp, map_neg, neg_neg,
    mkL_apply, ← Matrix.mul_assoc]
  rfl

theorem field_deriv {α β : ℝ} (h : Normalized V α β) :
    ∃ L : Tan d →L[ℝ] Tan d, HasFDerivAt (field V) L 0 ∧
      (GG V (0, 1) = 0 → KK V (0, 1) = 1 → ∀ ξ, ∃ (g : Vec d) (K : Mat d),
        L ξ = Tan.mk (-g) (-(K + (2⁻¹ : ℝ) • ξ.mat)) ∧
        (∀ i, g i = ∫ z, act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z) i ∂stdG d) ∧
        ∀ i j, K i j = ∫ z, act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z) i * z j ∂stdG d) := by
  obtain ⟨LG, hG, hG'⟩ := GG_deriv h
  obtain ⟨LK, hK, hK'⟩ := KK_deriv h
  have hr := root_deriv (d := d)
  have hr0 : ((0 : Tan d).vec, CFC.sqrt (1 + (0 : Tan d).mat)) = (0, 1) := by
    rw [Tan.vec_zero, Tan.mat_zero, add_zero, CFC.sqrt_one]
  have hC : HasFDerivAt (fun ξ : Tan d => 1 + matL d ξ) (matL d) 0 :=
    (matL d).hasFDerivAt.const_add 1
  have hG1 := HasFDerivAt.comp (0 : Tan d) (g := GG V) (g' := LG) (by rw [hr0]; exact hG) hr
  have hK1 := HasFDerivAt.comp (0 : Tan d) (g := KK V) (g' := LK) (by rw [hr0]; exact hK) hr
  have hR : HasFDerivAt (fun ξ : Tan d => CFC.sqrt (1 + ξ.mat)) ((2⁻¹ : ℝ) • matL d) 0 := hr.snd
  have h1 := (((actL d).hasFDerivAt.comp (0 : Tan d) hC).clm_apply hG1).neg
  have h2 := hC.sub (hC.mul' (hK1.mul' hR))
  have h3 := (mkL d).hasFDerivAt.comp (0 : Tan d) (h1.prodMk h2)
  refine ⟨_, h3.congr_of_eventuallyEq ?_, fun e1 e2 ξ => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Tan d) (by norm_num : (0 : ℝ) < 1 / 2)] with ξ hξ
    rw [mem_ball_zero_iff] at hξ
    exact field_eq h (posDef_of_small hξ)
  · refine ⟨LG (ξ.vec, (2⁻¹ : ℝ) • ξ.mat), LK (ξ.vec, (2⁻¹ : ℝ) • ξ.mat), ?_, hG' _, hK' _⟩
    have hm0 : matL d (0 : Tan d) = 0 := map_zero _
    have hq : ((vecL d).prod ((2⁻¹ : ℝ) • matL d)) ξ = (ξ.vec, (2⁻¹ : ℝ) • ξ.mat) := rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, mkL_apply]
    have hz : (0 : Tan d).vec = 0 := rfl
    have hz' : (0 : Tan d).mat = 0 := rfl
    congr 1
    · simp only [neg_apply, ContinuousLinearMap.comp_apply, hq, hm0, Function.comp_apply, hz, hz',
        add_zero, CFC.sqrt_one, e1, map_zero, actL_apply, act_one]
    · simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hq, hm0, hz, hz',
        Function.comp_apply, Pi.mul_apply, add_zero, CFC.sqrt_one, e2, one_smul,
        MulOpposite.op_one, mul_one, matL_apply]
      abel

end Deriv

/-! ### The quadratic form -/

theorem law_std : law ((0, 1) : Param d) = stdG d := by
  have := law_factor (0 : Vec d) (1 : Mat d)
  rw [Matrix.transpose_one, Matrix.mul_one] at this
  rw [this]
  simp only [act_one, zero_add]
  exact Measure.map_id

theorem stationary {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) :
    GG V (0, 1) = 0 ∧ KK V (0, 1) = 1 ∧ meanHess V (0, 1) = 1 := by
  have h1 := optimal_stationary h ho
  simp only [inv_one] at h1
  refine ⟨?_, ?_, h1.2.symm⟩
  · rw [GG_eq h, Matrix.transpose_one, Matrix.mul_one, h1.1, neg_zero]
  · rw [KK_eq h, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, ← h1.2]

theorem memLp_affine (u : Vec d) (X : Mat d) (i : Fin d) :
    MemLp (fun z : Vec d => (u + act X z) i) 2 (stdG d) := by
  have h1 : ∀ j, MemLp (fun z : Vec d => z j) 2 (stdG d) := fun j => by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa [sq] using integrable_entry_mul (d := d) j j
  have h2 : MemLp (fun z : Vec d => ∑ j, X i j * z j) 2 (stdG d) :=
    memLp_finsetSum _ fun j _ => (h1 j).const_mul (X i j)
  have h3 : MemLp (fun _ : Vec d => u i) 2 (stdG d) := memLp_const _
  refine (h3.add h2).congr_norm (by unfold act; fun_prop) (.of_forall fun z => ?_)
  rw [PiLp.add_apply, act_apply]; rfl

theorem memLp_hess {α β : ℝ} (h : Normalized V α β) (u : Vec d) (X : Mat d) (i : Fin d) :
    MemLp (fun z : Vec d => act (hess V z) (u + act X z) i) 2 (stdG d) := by
  simp only [act_apply (hess V _)]
  refine memLp_finsetSum _ fun j _ => (memLp_affine u X j).of_le_mul (c := β) ?_ ?_
  · exact ((h.hess_entry_continuous i j).aestronglyMeasurable).mul (memLp_affine u X j).1
  · refine .of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.hess_entry_bound z i j) (norm_nonneg _)

theorem integrable_form {α β : ℝ} (h : Normalized V α β) (u v : Vec d) (X Y : Mat d) :
    Integrable (fun z => inner ℝ (v + act Y z) (act (hess V z) (u + act X z))) (stdG d) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact integrable_finsetSum _ fun i _ => (memLp_hess h u X i).integrable_mul (memLp_affine v Y i)

theorem mk_inner (u : Vec d) (M : Mat d) (η : Tan d) :
    inner ℝ (Tan.mk u M) η = inner ℝ u η.vec + (M * η.mat).trace / 2 := by
  rw [Tan.inner_def, Tan.vec_mk]
  change _ + (((2⁻¹ : ℝ) • (M + Mᵀ)) * η.mat).trace / 2 = _
  have h1 : (Mᵀ * η.mat).trace = (M * η.mat).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      η.mat_transpose, Matrix.trace_mul_comm]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, h1, smul_eq_mul]
  ring

theorem Lstar_inner {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) (ξ η : Tan d) :
    inner ℝ (Lstar V ξ) η =
      (∫ z, inner ℝ (η.vec + act ((2⁻¹ : ℝ) • η.mat) z)
        (act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)) ∂stdG d) +
        (ξ.mat * η.mat).trace / 4 := by
  obtain ⟨L, hL, hL'⟩ := field_deriv h
  obtain ⟨e1, e2, -⟩ := stationary h ho
  obtain ⟨g, K, h1, h2, h3⟩ := hL' e1 e2 ξ
  rw [Lstar, hL.fderiv, neg_apply, h1, inner_neg_left, mk_inner, inner_neg_left, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul]
  set a : Vec d → Vec d := fun z => act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z) with ha
  have m1 : ∀ i, MemLp (fun z => a z i) 2 (stdG d) := memLp_hess h _ _
  have m2 : ∀ j, MemLp (fun z : Vec d => z j) 2 (stdG d) := fun j => by
    simpa [act_one] using memLp_affine (0 : Vec d) (1 : Mat d) j
  have i1 : ∀ i, Integrable (fun z => a z i * η.vec i) (stdG d) := fun i =>
    ((m1 i).integrable one_le_two).mul_const _
  have i2 : ∀ i j, Integrable (fun z => a z i * z j * (2⁻¹ * η.mat i j)) (stdG d) := fun i j =>
    ((m1 i).integrable_mul (m2 j)).mul_const _
  have h4 : ∀ z, inner ℝ (η.vec + act ((2⁻¹ : ℝ) • η.mat) z) (a z) =
      ∑ i, (a z i * η.vec i + ∑ j, a z i * z j * (2⁻¹ * η.mat i j)) := fun z => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply, act_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  have h5 : (K * η.mat).trace = ∑ i, ∑ j, K i j * η.mat i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← congrFun (congrFun η.mat_transpose i) j]; rfl
  rw [show (∫ z, inner ℝ (η.vec + act ((2⁻¹ : ℝ) • η.mat) z)
      (act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)) ∂stdG d) = _ from
    integral_congr_ae (.of_forall h4)]
  have i3 : ∀ i, Integrable (fun z => a z i * η.vec i + ∑ j, a z i * z j * (2⁻¹ * η.mat i j))
      (stdG d) := fun i => (i1 i).add (integrable_finsetSum _ fun j _ => i2 i j)
  rw [integral_finsetSum _ fun i _ => i3 i]
  have h6 : ∀ i, ∫ z, (a z i * η.vec i + ∑ j, a z i * z j * (2⁻¹ * η.mat i j)) ∂stdG d =
      g i * η.vec i + ∑ j, K i j * (2⁻¹ * η.mat i j) := fun i => by
    rw [integral_add (i1 i) (integrable_finsetSum _ fun j _ => i2 i j),
      integral_finsetSum _ fun j _ => i2 i j, integral_mul_const, h2]
    simp_rw [integral_mul_const, h3]
    rfl
  simp_rw [h6]
  rw [h5, Finset.sum_add_distrib, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have h7 : ∑ i, ∑ j, K i j * (2⁻¹ * η.mat i j) = (∑ i, ∑ j, K i j * η.mat i j) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h8 : ∑ i, η.vec i * g i = ∑ i, g i * η.vec i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h7]
  rw [h8]
  ring

/-- `E⟨X Z, ∇²V(Z) X Z⟩`. -/
noncomputable def WW (V : Vec d → ℝ) (X : Mat d) : ℝ :=
  ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d

theorem form_bounds {α β : ℝ} (h : Normalized V α β) (z v : Vec d) :
    α * ‖v‖ ^ 2 ≤ inner ℝ v (act (hess V z) v) ∧ inner ℝ v (act (hess V z) v) ≤ β * ‖v‖ ^ 2 :=
  ⟨(smul_one_le_iff (h.hess_isSymm z)).1 (h.bounds z).1 v,
    (le_smul_one_iff (h.hess_isSymm z)).1 (h.bounds z).2 v⟩

theorem form_nonneg {α β : ℝ} (h : Normalized V α β) (z v : Vec d) :
    0 ≤ inner ℝ v (act (hess V z) v) :=
  (mul_nonneg h.pos.le (sq_nonneg _)).trans (form_bounds h z v).1

theorem integral_hess_entry {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1))
    (i j : Fin d) : ∫ z, hess V z i j ∂stdG d = (1 : Mat d) i j := by
  rw [← (stationary h ho).2.2, meanHess, Matrix.of_apply, law_std]

theorem integral_form_const {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1))
    (u : Vec d) : ∫ z, inner ℝ u (act (hess V z) u) ∂stdG d = ‖u‖ ^ 2 := by
  have hi : ∀ i j, Integrable (fun z => hess V z i j) (stdG d) := fun i j =>
    (integrable_const β).mono' (h.hess_entry_continuous i j).aestronglyMeasurable
      (.of_forall fun z => h.hess_entry_bound z i j)
  have h1 : ∀ z, inner ℝ u (act (hess V z) u) = ∑ i, ∑ j, hess V z i j * (u j * u i) := fun z => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, act_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).mul_const _]
  simp_rw [integral_finsetSum _ fun j _ => (hi _ j).mul_const _, integral_mul_const,
    integral_hess_entry h ho, Matrix.one_apply]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

theorem parallelogram_le {α β : ℝ} (h : Normalized V α β) (z a b : Vec d) :
    inner ℝ (a + b) (act (hess V z) (a + b)) ≤
      2 * inner ℝ a (act (hess V z) a) + 2 * inner ℝ b (act (hess V z) b) := by
  have h1 := form_nonneg h z (a - b)
  have hadd : ∀ x y : Vec d, act (hess V z) (x + y) = act (hess V z) x + act (hess V z) y :=
    fun x y => map_add (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess V z)) x y
  have hsub : ∀ x y : Vec d, act (hess V z) (x - y) = act (hess V z) x - act (hess V z) y :=
    fun x y => map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess V z)) x y
  rw [hsub, inner_sub_left, inner_sub_right, inner_sub_right] at h1
  rw [hadd, inner_add_left, inner_add_right, inner_add_right]
  linarith

theorem act_smul_mat (c : ℝ) (X : Mat d) (z : Vec d) : act (c • X) z = c • act X z := by
  ext i; simp only [act_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

theorem act_smul_vec (c : ℝ) (X : Mat d) (z : Vec d) : act X (c • z) = c • act X z :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ) X) c z

theorem half_form (z : Vec d) (X : Mat d) :
    inner ℝ (act ((2⁻¹ : ℝ) • X) z) (act (hess V z) (act ((2⁻¹ : ℝ) • X) z)) =
      inner ℝ (act X z) (act (hess V z) (act X z)) / 4 := by
  rw [act_smul_mat, act_smul_vec, inner_smul_left, inner_smul_right, conj_trivial]; ring

theorem integrable_const_form {α β : ℝ} (h : Normalized V α β) (u : Vec d) :
    Integrable (fun z => inner ℝ u (act (hess V z) u)) (stdG d) := by
  have h0 : ∀ z : Vec d, act 0 z = 0 := fun z => by simp [act]
  simpa [h0] using integrable_form h u u 0 0

theorem integrable_WW {α β : ℝ} (h : Normalized V α β) (X : Mat d) :
    Integrable (fun z => inner ℝ (act X z) (act (hess V z) (act X z))) (stdG d) := by
  simpa using integrable_form h 0 0 X X

/-- `‖ξ‖² ≤ 2 Q(ξ) + W(X) / 2`. -/
theorem norm_sq_le {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    ‖ξ‖ ^ 2 ≤ 2 * inner ℝ (Lstar V ξ) ξ + WW V ξ.mat / 2 := by
  have h1 : ∫ z, inner ℝ ξ.vec (act (hess V z) ξ.vec) ∂stdG d ≤
      ∫ z, (2 * inner ℝ (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)
        (act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)) +
        inner ℝ (act ξ.mat z) (act (hess V z) (act ξ.mat z)) / 2) ∂stdG d := by
    refine integral_mono (integrable_const_form h _)
      (((integrable_form h _ _ _ _).const_mul 2).add ((integrable_WW h _).div_const 2)) fun z => ?_
    have h2 := parallelogram_le h z (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)
      (act ((2⁻¹ : ℝ) • (-ξ.mat)) z)
    have h3 : ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z + act ((2⁻¹ : ℝ) • (-ξ.mat)) z = ξ.vec := by
      rw [smul_neg, ← neg_smul, act_smul_mat, act_smul_mat, neg_smul, add_neg_cancel_right]
    have h4 : inner ℝ (act (-ξ.mat) z) (act (hess V z) (act (-ξ.mat) z)) =
        inner ℝ (act ξ.mat z) (act (hess V z) (act ξ.mat z)) := by
      rw [← neg_one_smul ℝ ξ.mat, act_smul_mat, act_smul_vec, inner_smul_left, inner_smul_right,
        conj_trivial]; ring
    rw [h3, half_form, h4] at h2
    simp only
    linarith
  rw [integral_form_const h ho, integral_add ((integrable_form h _ _ _ _).const_mul 2)
    ((integrable_WW h _).div_const 2), integral_const_mul, integral_div] at h1
  rw [Lstar_inner h ho, Tan.trace_mul_self, Tan.norm_sq, WW]
  linarith

/-- `Q(ξ) ≤ 2 ‖u‖² + W(X) / 2 + ‖X‖_F² / 4`. -/
theorem form_le {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    inner ℝ (Lstar V ξ) ξ ≤ 2 * ‖ξ.vec‖ ^ 2 + WW V ξ.mat / 2 + frobSq ξ.mat / 4 := by
  have h1 : ∫ z, inner ℝ (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)
        (act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)) ∂stdG d ≤
      ∫ z, (2 * inner ℝ ξ.vec (act (hess V z) ξ.vec) +
        inner ℝ (act ξ.mat z) (act (hess V z) (act ξ.mat z)) / 2) ∂stdG d := by
    refine integral_mono (integrable_form h _ _ _ _)
      (((integrable_const_form h _).const_mul 2).add ((integrable_WW h _).div_const 2)) fun z => ?_
    have h2 := parallelogram_le h z ξ.vec (act ((2⁻¹ : ℝ) • ξ.mat) z)
    rw [half_form] at h2
    simp only
    linarith
  rw [integral_add ((integrable_const_form h _).const_mul 2) ((integrable_WW h _).div_const 2),
    integral_const_mul, integral_div, integral_form_const h ho] at h1
  rw [Lstar_inner h ho, Tan.trace_mul_self, WW]
  linarith

/-- `α (‖u‖² + ‖X‖_F² / 4) + ‖X‖_F² / 4 ≤ Q(ξ) ≤ β (‖u‖² + ‖X‖_F² / 4) + ‖X‖_F² / 4`. -/
theorem form_curv {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    α * (‖ξ.vec‖ ^ 2 + frobSq ξ.mat / 4) + frobSq ξ.mat / 4 ≤ inner ℝ (Lstar V ξ) ξ ∧
      inner ℝ (Lstar V ξ) ξ ≤ β * (‖ξ.vec‖ ^ 2 + frobSq ξ.mat / 4) + frobSq ξ.mat / 4 := by
  have h1 := integral_norm_sq_affine ξ.vec ((2⁻¹ : ℝ) • ξ.mat)
  have h2 : frobSq ((2⁻¹ : ℝ) • ξ.mat) = frobSq ξ.mat / 4 := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2] at h1
  have hi : Integrable (fun z => ‖ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z‖ ^ 2) (stdG d) := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ => (memLp_affine _ _ i).integrable_sq
  rw [Lstar_inner h ho, Tan.trace_mul_self, ← h1]
  constructor
  · rw [← integral_const_mul]
    refine add_le_add ?_ le_rfl
    exact integral_mono (hi.const_mul _) (integrable_form h _ _ _ _) fun z =>
      (form_bounds h z _).1
  · rw [← integral_const_mul]
    refine add_le_add ?_ le_rfl
    exact integral_mono (integrable_form h _ _ _ _) (hi.const_mul _) fun z =>
      (form_bounds h z _).2

/-! ### Extreme eigenvalues of a symmetric operator -/

section Extreme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

theorem extreme_eigenvalues {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    IsLeast {c | Module.End.HasEigenvalue T c} (sInf {c | Module.End.HasEigenvalue T c}) ∧
      IsGreatest {c | Module.End.HasEigenvalue T c} (sSup {c | Module.End.HasEigenvalue T c}) := by
  have hfin : {c | Module.End.HasEigenvalue T c}.Finite := Module.End.finite_hasEigenvalue T
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hne : {c | Module.End.HasEigenvalue T c}.Nonempty :=
    ⟨_, hT.hasEigenvalue_eigenvalues rfl ⟨0, hn⟩⟩
  exact ⟨⟨hne.csInf_mem hfin, fun c hc => csInf_le hfin.bddBelow hc⟩,
    ⟨hne.csSup_mem hfin, fun c hc => le_csSup hfin.bddAbove hc⟩⟩

theorem rayleigh {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (v : E) :
    sInf {c | Module.End.HasEigenvalue T c} * ‖v‖ ^ 2 ≤ inner ℝ (T v) v ∧
      inner ℝ (T v) v ≤ sSup {c | Module.End.HasEigenvalue T c} * ‖v‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := extreme_eigenvalues hT
  set b := hT.eigenvectorBasis rfl with hb
  have h3 : inner ℝ (T v) v = ∑ i, hT.eigenvalues rfl i * inner ℝ (b i) v ^ 2 := by
    rw [← b.sum_inner_mul_inner (T v) v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT v (b i), hb, hT.apply_eigenvectorBasis rfl i, inner_smul_right, ← hb,
      real_inner_comm]
    simp only [RCLike.ofReal_real_eq_id, id]
    ring
  have h4 : ‖v‖ ^ 2 = ∑ i, inner ℝ (b i) v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm v]; ring
  rw [h3, h4, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (h1.2 (hT.hasEigenvalue_eigenvalues rfl i)) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (h2.2 (hT.hasEigenvalue_eigenvalues rfl i)) (sq_nonneg _)⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Linear decay along `v' = -T v`, for the norm and for the quadratic form. -/
theorem decay {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ v, γ * ‖v‖ ^ 2 ≤ inner ℝ (T v) v) {x : ℝ → E}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (-T (x t)) (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ Real.exp (-γ * t) * ‖x 0‖ ∧
      inner ℝ (T (x t)) (x t) ≤ Real.exp (-2 * γ * t) * inner ℝ (T (x 0)) (x 0) := by
  have key : ∀ (f f' : ℝ → ℝ), (∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Set.Ici 0) s) →
      (∀ s, 0 ≤ s → f' s ≤ -(2 * γ) * f s) → f t ≤ Real.exp (-2 * γ * t) * f 0 := by
    intro f f' hf hf'
    have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp (2 * γ * s) * f s)
        (Real.exp (2 * γ * s) * (2 * γ) * f s + Real.exp (2 * γ * s) * f' s) (Set.Ici 0) s :=
      fun s hs => by
        have h1 : HasDerivAt (fun s => Real.exp (2 * γ * s)) (Real.exp (2 * γ * s) * (2 * γ)) s := by
          simpa using ((hasDerivAt_id s).const_mul (2 * γ)).exp
        exact h1.hasDerivWithinAt.mul (hf s hs)
    have hanti : AntitoneOn (fun s => Real.exp (2 * γ * s) * f s) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s hs => (hd s hs).continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s hs => ?_
      have h1 := hf' s (interior_subset hs)
      have h2 := Real.exp_pos (2 * γ * s)
      nlinarith
    have h1 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h1
    calc f t = Real.exp (-2 * γ * t) * (Real.exp (2 * γ * t) * f t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ _ := by gcongr
  have hTx : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => T (x s)) (T (-T (x s))) (Set.Ici 0) s :=
    fun s hs => T.hasFDerivAt.comp_hasDerivWithinAt s (hx s hs)
  constructor
  · have h1 := key (fun s => inner ℝ (x s) (x s)) _ (fun s hs => (hx s hs).inner ℝ (hx s hs))
      fun s _ => by
        have h2 := h (x s)
        rw [inner_neg_left, inner_neg_right, real_inner_comm (T (x s)) (x s),
          real_inner_self_eq_norm_sq]
        linarith
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show -2 * γ * t = -γ * t + -γ * t by ring, Real.exp_add] at h1
    refine abs_le_of_sq_le_sq' (b := Real.exp (-γ * t) * ‖x 0‖) ?_ (by positivity) |>.2
    calc _ ≤ _ := h1
      _ = _ := by ring
  · refine key (fun s => inner ℝ (T (x s)) (x s)) _ (fun s hs => (hTx s hs).inner ℝ (hx s hs))
      fun s _ => ?_
    set v := x s
    have h2 := h v
    have h3 : inner ℝ (T (-T v)) v = -‖T v‖ ^ 2 := by
      have := hT (T v) v
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [map_neg, inner_neg_left, this, real_inner_self_eq_norm_sq]
    have h4 : γ * inner ℝ (T v) v ≤ ‖T v‖ ^ 2 := by
      have h5 : inner ℝ (T v) v ≤ ‖T v‖ * ‖v‖ := real_inner_le_norm _ _
      have h6 : γ * ‖v‖ ≤ ‖T v‖ := by
        rcases (norm_nonneg v).eq_or_lt with h7 | h7
        · rw [← h7, mul_zero]; exact norm_nonneg _
        · exact le_of_mul_le_mul_right (by nlinarith) h7
      calc _ ≤ γ * (‖T v‖ * ‖v‖) := by gcongr
        _ = ‖T v‖ * (γ * ‖v‖) := by ring
        _ ≤ ‖T v‖ * ‖T v‖ := by gcongr
        _ = _ := by ring
    rw [h3, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith

end Extreme

/-! ### Gaussian targets -/

theorem integrable_exp_quad {b : ℝ} (hb : 0 < b) (w : Vec d) :
    Integrable (fun v : Vec d => Real.exp (-b * ‖v‖ ^ 2 + inner ℝ w v)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    1 w).re
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [one_mul]
  rw [show (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + ((inner ℝ w v : ℝ) : ℂ)) =
    ((-b * ‖v‖ ^ 2 + inner ℝ w v : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- The standard Gaussian has a Lebesgue density proportional to `exp (-‖z‖² / 2)`. -/
theorem stdG_density (d : ℕ) : ∃ c : ℝ, stdG d =
    volume.withDensity fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2 - c)) := by
  have hi : Integrable (fun v : Vec d => Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
    simpa using integrable_exp_quad (d := d) (b := 1 / 2) (by norm_num) 0
  set Z : ℝ := ∫ v : Vec d, Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) with hZ
  have hZpos : 0 < Z := integral_exp_pos hi
  have hexp : ∀ z : Vec d, Real.exp (-‖z‖ ^ 2 / 2 - Real.log Z) =
      Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := fun z => by
    rw [Real.exp_sub, Real.exp_log hZpos, div_eq_inv_mul]; congr 2; ring
  refine ⟨Real.log Z, ?_⟩
  simp_rw [hexp]
  have : IsFiniteMeasure (volume.withDensity fun z : Vec d =>
      ENNReal.ofReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) :=
    isFiniteMeasure_withDensity_ofReal (hi.const_mul _).2
  apply Measure.ext_of_charFun
  ext t
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Vec d) (b := (1 / 2 : ℂ))
    (by norm_num)
  have hZ' : (Z : ℂ) = ∫ v : Vec d, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := by
    rw [hZ, ← integral_complex_ofReal]; congr 1; ext v; push_cast; rfl
  rw [← h0, ← hZ'] at h1
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h2 : ∀ x : Vec d, (ENNReal.ofReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))).toReal •
      Complex.exp (inner ℝ x t * Complex.I) =
      (Z : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * inner ℝ t x) := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), Complex.exp_add, real_inner_comm, Complex.real_smul,
      mul_comm Complex.I]
    push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hZpos.ne'), one_mul]
  congr 1
  rw [Complex.I_sq]; ring

theorem volume_ac : (volume : Measure (Vec d)) ≪ stdG d := by
  obtain ⟨c, hc⟩ := stdG_density d
  rw [hc]
  exact withDensity_absolutelyContinuous' (by fun_prop)
    (.of_forall fun z => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

theorem gradient_quad {c : ℝ} {g : Vec d} (hV : ∀ z, V z = c + inner ℝ g z + ‖z‖ ^ 2 / 2)
    (z : Vec d) : gradient V z = g + z := by
  have h1 : HasFDerivAt V (InnerProductSpace.toDual ℝ (Vec d) (g + z)) z := by
    rw [show V = fun z => c + inner ℝ g z + 2⁻¹ * ‖z‖ ^ 2 from
      funext fun z => (hV z).trans (by ring)]
    have h2 : HasFDerivAt (fun z : Vec d => c + inner ℝ g z) (innerSL ℝ g) z :=
      (innerSL ℝ g).hasFDerivAt.const_add c
    have h3 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (2⁻¹ : ℝ)
    refine (h2.add h3).congr_fderiv ?_
    ext v
    simp
  exact HasGradientAt.gradient h1

theorem hess_quad {α β : ℝ} (h : Normalized V α β) {c : ℝ} {g : Vec d}
    (hV : ∀ z, V z = c + inner ℝ g z + ‖z‖ ^ 2 / 2) (z : Vec d) : hess V z = 1 := by
  ext i j
  obtain ⟨L, hL, hL'⟩ := h.gradient_entry_hasFDerivAt z (EuclideanSpace.single j 1) i
  simp only [gradient_quad hV] at hL
  have h1 : HasFDerivAt (fun x : Vec d => (g + x) i) (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.const_add (g i)
  rw [hL.unique h1] at hL'
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hL'.symm

theorem hess_eq_one {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1))
    (hG : IsGaussianTarget V) (z : Vec d) : hess V z = 1 := by
  obtain ⟨a, ha, e⟩ := hG
  have hprob : IsProbabilityMeasure (law a) := by unfold law; infer_instance
  have hopt : IsOptimal V a := ⟨ha, fun b _ => by
    have : objective V a = 0 := by
      rw [objective, e, InformationTheory.klDiv_self, ENNReal.toReal_zero]
    rw [this]; exact ENNReal.toReal_nonneg⟩
  rw [optimal_unique h hopt ho, law_std] at e
  obtain ⟨c, hc⟩ := stdG_density d
  have hVc : Continuous V := h.contDiff.continuous
  set Z := ∫ x, Real.exp (-V x) with hZ
  rw [target, ← hZ, hc, withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at e
  replace e := (Continuous.ae_eq_iff_eq volume
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x => Real.exp (-V x) / Z))
    (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun x : Vec d => Real.exp (-‖x‖ ^ 2 / 2 - c)))).1 e
  have hZ0 : 0 ≤ Z := integral_nonneg fun x => (Real.exp_pos _).le
  have h1 : ∀ x, Real.exp (-V x) / Z = Real.exp (-‖x‖ ^ 2 / 2 - c) := fun x =>
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (Real.exp_pos _).le).1 (congrFun e x)
  have hZ1 : 0 < Z := hZ0.lt_of_ne fun h0 => by
    have := h1 0
    rw [← h0, div_zero] at this
    exact (Real.exp_pos _).ne this
  refine hess_quad h (c := c - Real.log Z) (g := 0) (fun x => ?_) z
  have h2 := h1 x
  rw [← Real.exp_log hZ1, ← Real.exp_sub] at h2
  have h3 := Real.exp_injective h2
  rw [inner_zero_left]; linarith

theorem gaussian_of_hess {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1))
    (H : ∀ z, hess V z = 1) : IsGaussianTarget V := by
  have h' : Normalized V 1 1 := ⟨h.contDiff, one_pos, le_rfl, fun θ => by simp [H θ]⟩
  have h1 : ∀ z, V z = V 0 + inner ℝ (gradient V 0) z + ‖z‖ ^ 2 / 2 := fun z => by
    have h2 := h'.taylor_lower 0 z
    have h3 := h'.taylor_upper 0 z
    rw [sub_zero] at h2 h3
    linarith
  obtain ⟨g, hg'⟩ : ∃ g, gradient V 0 = g := ⟨_, rfl⟩
  rw [hg'] at h1
  have hg : g = 0 := by
    ext i
    have h2 := congrArg (fun v : Vec d => v i) (stationary h ho).1
    simp only [GG, act_one, zero_add, mul_one, gradient_quad h1, PiLp.add_apply,
      PiLp.zero_apply] at h2
    rw [integral_add (integrable_const _) (integrable_entry i), integral_entry, add_zero,
      integral_const] at h2
    simpa using h2
  refine ⟨(0, 1), Matrix.PosDef.one, ?_⟩
  obtain ⟨c, hc⟩ := stdG_density d
  have h4 : ∀ x, Real.exp (-V x) = Real.exp (c - V 0) * Real.exp (-‖x‖ ^ 2 / 2 - c) := fun x => by
    rw [← Real.exp_add, h1 x, hg, inner_zero_left]; ring_nf
  have h5 : ∫ x : Vec d, Real.exp (-‖x‖ ^ 2 / 2 - c) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (Real.exp_pos _).le)
      (by fun_prop), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hc,
      measure_univ, ENNReal.toReal_one]
  rw [law_std, hc, target]
  simp_rw [h4]
  rw [integral_const_mul, h5, mul_one]
  congr 1
  ext x
  rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

theorem hess_eq_one_of_le {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1))
    (H : ∀ z, 1 ≤ hess V z) (z : Vec d) : hess V z = 1 := by
  have hc : Continuous fun z => (hess V z - 1).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply]
    exact continuous_finsetSum _ fun i _ => (h.hess_entry_continuous i i).sub continuous_const
  have hi : ∀ i j, Integrable (fun z => hess V z i j) (stdG d) := fun i j =>
    (integrable_const β).mono' (h.hess_entry_continuous i j).aestronglyMeasurable
      (.of_forall fun z => h.hess_entry_bound z i j)
  have hi' : ∀ i, Integrable (fun z => hess V z i i - (1 : Mat d) i i) (stdG d) := fun i =>
    (hi i i).sub (integrable_const _)
  have h0 : ∀ z, 0 ≤ (hess V z - 1).trace := fun z => (Matrix.le_iff.1 (H z)).trace_nonneg
  have h1 : ∫ z, (hess V z - 1).trace ∂stdG d = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply]
    rw [integral_finsetSum _ fun i _ => hi' i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_sub (hi i i) (integrable_const _), integral_hess_entry h ho, integral_const]
    simp
  have hint : Integrable (fun z => (hess V z - 1).trace) (stdG d) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply]
    exact integrable_finsetSum _ fun i _ => hi' i
  rw [integral_eq_zero_iff_of_nonneg h0 hint] at h1
  have h2 := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 (volume_ac.ae_eq h1)
  have h3 := ((Matrix.le_iff.1 (H z)).trace_eq_zero_iff).1 (congrFun h2 z)
  exact sub_eq_zero.1 h3

/-! ### Consequences for `ℒ_⋆` -/

theorem form_mono {M N : Mat d} (h : M ≤ N) (v : Vec d) :
    inner ℝ v (act M v) ≤ inner ℝ v (act N v) := by
  have h1 : (0 : ℝ) • (1 : Mat d) ≤ N - M := by rw [zero_smul]; exact sub_nonneg.2 h
  have hs : (N - M).IsSymm := by
    have := (Matrix.le_iff.1 h).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 := (smul_one_le_iff hs).1 h1 v
  have h3 : act (N - M) v = act N v - act M v := by
    simp [act]
  rw [h3, inner_sub_right] at h2
  linarith

theorem act_smul_one (c : ℝ) (v : Vec d) : act (c • (1 : Mat d)) v = c • v := by
  rw [act_smul_mat, act_one]

theorem eig_form {c : ℝ} (hc : Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c) :
    ∃ ξ : Tan d, 0 < ‖ξ‖ ^ 2 ∧ inner ℝ (Lstar V ξ) ξ = c * ‖ξ‖ ^ 2 := by
  obtain ⟨ξ, hξ⟩ := hc.exists_hasEigenvector
  refine ⟨ξ, by have := norm_pos_iff.2 hξ.2; positivity, ?_⟩
  have h1 : Lstar V ξ = c • ξ := hξ.apply_eq_smul
  rw [h1, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]

theorem mat_eq_zero {M : Mat d} (h : frobSq M = 0) : M = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 j (Finset.mem_univ j))

theorem form_of_mat_zero {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) {ξ : Tan d}
    (h0 : ξ.mat = 0) : inner ℝ (Lstar V ξ) ξ = ‖ξ‖ ^ 2 := by
  have h1 : ∀ z : Vec d, act 0 z = 0 := fun z => by simp [act]
  rw [Lstar_inner h ho, Tan.norm_sq, h0]
  simp only [smul_zero, h1, add_zero, Matrix.mul_zero, Matrix.trace_zero, zero_div]
  rw [integral_form_const h ho]
  simp [frobSq]

section NeZero

variable [NeZero d]

instance : Nontrivial (Tan d) := ⟨Tan.mk (EuclideanSpace.single 0 1) 0, 0, fun h => by
  have := congrArg (fun ξ : Tan d => ξ.vec 0) h
  simp at this⟩

theorem normalized_rel (hV : UniformCurvature V) :
    Normalized V (alphaRel V 1) (betaRel V 1) := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hV (P := 1) Matrix.PosDef.one
  exact ⟨hV.contDiff, h2, h3, fun θ => by simpa using h1 θ⟩

theorem rel_one (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    alphaRel V 1 ≤ 1 ∧ 1 ≤ betaRel V 1 := by
  have h := normalized_rel hV
  obtain ⟨h1, h2⟩ := meanHess_bounds h (0, 1)
  rw [(stationary h ho).2.2] at h1 h2
  have h3 := form_mono h1 (EuclideanSpace.single 0 1)
  have h4 := form_mono h2 (EuclideanSpace.single 0 1)
  rw [act_smul_one, act_one, inner_smul_right, real_inner_self_eq_norm_sq] at h3 h4
  simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at h3 h4
  exact ⟨h3, h4⟩

theorem exists_form_eq {α β : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1)) :
    ∃ ξ : Tan d, 0 < ‖ξ‖ ^ 2 ∧ inner ℝ (Lstar V ξ) ξ = ‖ξ‖ ^ 2 := by
  have h0 : (Tan.mk (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) (0 : Mat d)).mat = 0 :=
    Tan.mat_mk Matrix.transpose_zero
  refine ⟨_, ?_, form_of_mat_zero h ho h0⟩
  rw [Tan.norm_sq, h0, Tan.vec_mk]; simp [frobSq]

omit [NeZero d] in
/-- Upper and lower bounds in terms of a bound on the weighted-Hessian moment. -/
theorem moment_bounds {α β m : ℝ} (h : Normalized V α β) (ho : IsOptimal V (0, 1))
    (hm : ∀ X : Mat d, X.IsSymm → WW V X ≤ m * frobSq X) (hm0 : 0 ≤ m) {c : ℝ}
    (hc : Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c) :
    1 ≤ (2 + 2 * m) * c ∧ c ≤ 2 + m := by
  obtain ⟨ξ, h1, h2⟩ := eig_form hc
  have h3 := norm_sq_le h ho ξ
  have h4 := form_le h ho ξ
  have h5 := hm ξ.mat ξ.mat_transpose
  have h6 := (form_curv h ho ξ).1
  have h7 : 0 ≤ ‖ξ.vec‖ ^ 2 := sq_nonneg _
  have h8 := frobSq_nonneg ξ.mat
  have h9 := Tan.norm_sq ξ
  rw [h2] at h3 h4 h6
  constructor
  · refine le_of_mul_le_mul_right ?_ h1
    have h10 : frobSq ξ.mat / 4 ≤ c * ‖ξ‖ ^ 2 := by
      have := mul_nonneg h.pos.le (by positivity : 0 ≤ ‖ξ.vec‖ ^ 2 + frobSq ξ.mat / 4)
      linarith
    have h11 := mul_le_mul_of_nonneg_left h10 hm0
    nlinarith
  · refine le_of_mul_le_mul_right ?_ h1
    have h12 := mul_nonneg hm0 h7
    rw [h9] at h4 ⊢
    nlinarith

theorem gamma_mem (hT : (Lstar V : Tan d →ₗ[ℝ] Tan d).IsSymmetric) :
    Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) (gammaStar V) ∧
      Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) (lambdaStar V) :=
  ⟨(extreme_eigenvalues hT).1.1, (extreme_eigenvalues hT).2.1⟩

end NeZero

end LocalSpectralAux

open LocalSpectralAux

/-- `field` is the flow field of (2.6): no symmetrization takes place. -/
theorem field_apply (hV : UniformCurvature V) (ξ : Tan d) :
    (field V ξ).vec = act ξ.param.2 (score V ξ.param) ∧
      (field V ξ).mat = ξ.param.2 - ξ.param.2 * meanHess V ξ.param * ξ.param.2 := by
  obtain ⟨α, β, h⟩ := normalized hV
  have h1 : ξ.param.2ᵀ = ξ.param.2 := by
    rw [Tan.param, Matrix.transpose_add, Matrix.transpose_one, ξ.mat_transpose]
  refine ⟨rfl, Tan.mat_mk ?_⟩
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h1,
    (meanHess_isSymm h _).eq, Matrix.mul_assoc]

/-- The flow field is differentiable at the optimizer, so `ℒ_⋆` is a genuine derivative. -/
theorem field_hasFDerivAt (hV : UniformCurvature V) : HasFDerivAt (field V) (-Lstar V) 0 := by
  obtain ⟨α, β, h⟩ := normalized hV
  obtain ⟨L, hL, -⟩ := field_deriv h
  rw [Lstar, neg_neg, hL.fderiv]
  exact hL

/-- (6.2). -/
theorem Lstar_quadratic (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    inner ℝ (Lstar V ξ) ξ =
      (∫ z, inner ℝ ((2 : ℝ) • ξ.vec + act ξ.mat z)
        (act (hess V z) ((2 : ℝ) • ξ.vec + act ξ.mat z)) ∂stdG d) / 4 + frobSq ξ.mat / 4 := by
  obtain ⟨α, β, h⟩ := normalized hV
  rw [Lstar_inner h ho, Tan.trace_mul_self, ← integral_div]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h1 : (2 : ℝ) • ξ.vec + act ξ.mat z =
      (2 : ℝ) • (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z) := by
    rw [act_smul_mat, smul_add, smul_smul]; norm_num
  simp only
  rw [h1, act_smul_vec, inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Theorem 6.1: `ℒ_⋆` is self-adjoint. -/
theorem Lstar_symmetric (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (Lstar V : Tan d →ₗ[ℝ] Tan d).IsSymmetric := by
  obtain ⟨α, β, h⟩ := normalized hV
  intro ξ η
  change inner ℝ (Lstar V ξ) η = inner ℝ ξ (Lstar V η)
  rw [real_inner_comm (Lstar V η) ξ, Lstar_inner h ho, Lstar_inner h ho, Matrix.trace_mul_comm]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [act_symm (h.hess_isSymm z), real_inner_comm]

/-- Theorem 6.1: `ℒ_⋆` is positive definite. -/
theorem Lstar_pos (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : Tan d} (hξ : ξ ≠ 0) :
    0 < inner ℝ (Lstar V ξ) ξ := by
  obtain ⟨α, β, h⟩ := normalized hV
  have h1 := (form_curv h ho ξ).1
  have h2 : 0 < ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
  rw [Tan.norm_sq] at h2
  have h3 : 0 ≤ ‖ξ.vec‖ ^ 2 := sq_nonneg _
  have h4 := frobSq_nonneg ξ.mat
  refine lt_of_lt_of_le ?_ h1
  have := mul_pos h.pos (by linarith : 0 < ‖ξ.vec‖ ^ 2 + frobSq ξ.mat / 4)
  linarith

/-- For a Gaussian target, `ℒ_⋆ = I`. -/
theorem Lstar_gaussian (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (hG : IsGaussianTarget V) : Lstar V = ContinuousLinearMap.id ℝ (Tan d) := by
  obtain ⟨α, β, h⟩ := normalized hV
  have h' : Normalized V 1 1 :=
    ⟨h.contDiff, one_pos, le_rfl, fun θ => by simp [hess_eq_one h ho hG θ]⟩
  have hs : ((Lstar V : Tan d →ₗ[ℝ] Tan d) - LinearMap.id).IsSymmetric :=
    (Lstar_symmetric hV ho).sub LinearMap.IsSymmetric.id
  have h0 : (Lstar V : Tan d →ₗ[ℝ] Tan d) - LinearMap.id = 0 := by
    refine hs.inner_map_self_eq_zero.1 fun ξ => ?_
    have h1 := form_curv h' ho ξ
    have h2 := Tan.norm_sq ξ
    change inner ℝ (Lstar V ξ - ξ) ξ = 0
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  ext1 ξ
  exact sub_eq_zero.1 (LinearMap.congr_fun h0 ξ)

variable [NeZero d]

/-- `γ_⋆` is an eigenvalue and the smallest one. -/
theorem gammaStar_isLeast (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    IsLeast {c | Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c} (gammaStar V) := by
  exact (extreme_eigenvalues (Lstar_symmetric hV ho)).1

/-- `Λ_⋆` is an eigenvalue and the largest one. -/
theorem lambdaStar_isGreatest (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    IsGreatest {c | Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c} (lambdaStar V) := by
  exact (extreme_eigenvalues (Lstar_symmetric hV ho)).2

theorem Lstar_rayleigh (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    gammaStar V * ‖ξ‖ ^ 2 ≤ inner ℝ (Lstar V ξ) ξ ∧
      inner ℝ (Lstar V ξ) ξ ≤ lambdaStar V * ‖ξ‖ ^ 2 := by
  exact rayleigh (Lstar_symmetric hV ho) ξ

theorem gammaStar_le_one (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    0 < gammaStar V ∧ gammaStar V ≤ 1 ∧ 1 ≤ lambdaStar V := by
  have h := normalized_rel hV
  obtain ⟨ξ, h1, h2⟩ := exists_form_eq h ho
  obtain ⟨h3, h4⟩ := Lstar_rayleigh hV ho ξ
  rw [h2] at h3 h4
  refine ⟨?_, le_of_mul_le_mul_right (by linarith) h1, le_of_mul_le_mul_right (by linarith) h1⟩
  obtain ⟨η, h5, h6⟩ := eig_form (gamma_mem (Lstar_symmetric hV ho)).1
  have h7 := Lstar_pos hV ho (ξ := η) (fun h0 => by simp [h0] at h5)
  rw [h6] at h7
  exact pos_of_mul_pos_left h7 h5.le

/-- (6.4). -/
theorem spectral_comparison (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    alphaRel V 1 ≤ gammaStar V ∧ (kappaAff V)⁻¹ ≤ alphaRel V 1 ∧
      lambdaStar V ≤ betaRel V 1 ∧ betaRel V 1 ≤ kappaAff V := by
  have h := normalized_rel hV
  obtain ⟨ha, hb⟩ := rel_one hV ho
  have hT := gamma_mem (Lstar_symmetric hV ho)
  obtain ⟨P, hP, hPk⟩ := exists_kappaAff hV
  obtain ⟨hc, ha0, hab⟩ := curvature_rel hV hP
  set a := alphaRel V P
  set b := betaRel V P
  have hb0 : 0 < b := ha0.trans_le hab
  have hk : kappaAff V = b / a := hPk.symm
  have hp1 : ∀ v : Vec d, a * inner ℝ v (act P⁻¹ v) ≤ ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ b * inner ℝ v (act P⁻¹ v) := fun v => by
    have e : ∀ c : ℝ, inner ℝ v (act (c • P⁻¹) v) = c * inner ℝ v (act P⁻¹ v) := fun c => by
      rw [act_smul_mat, inner_smul_right]
    rw [← integral_form_const h ho v, ← e, ← e]
    constructor
    · refine le_trans (by simp) (integral_mono (integrable_const _) (integrable_const_form h v)
        fun z => form_mono (hc z).1 v)
    · exact (integral_mono (integrable_const_form h v) (integrable_const _)
        fun z => form_mono (hc z).2 v).trans (by simp)
  have hsm : ∀ θ, (kappaAff V)⁻¹ • (1 : Mat d) ≤ hess V θ ∧
      hess V θ ≤ kappaAff V • (1 : Mat d) := fun θ => by
    rw [smul_one_le_iff (h.hess_isSymm θ), le_smul_one_iff (h.hess_isSymm θ), hk, inv_div]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have h1 := form_mono (hc θ).1 v
      rw [act_smul_mat, inner_smul_right] at h1
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
      nlinarith [(hp1 v).2]
    · have h1 := form_mono (hc θ).2 v
      rw [act_smul_mat, inner_smul_right] at h1
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
      nlinarith [(hp1 v).1]
  have he : ∀ c c' : ℝ, ∀ M : Mat d, c • (1 : Mat d) ≤ M → M ≤ c' • (1 : Mat d) → c ≤ c' :=
    fun c c' M h1 h2 => by
      have h3 := form_mono (h1.trans h2) (EuclideanSpace.single 0 1)
      rw [act_smul_one, act_smul_one, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq] at h3
      simpa using h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨ξ, h1, h2⟩ := eig_form hT.1
    have h3 := (form_curv h ho ξ).1
    refine le_of_mul_le_mul_right ?_ h1
    rw [← h2]
    refine le_trans ?_ h3
    rw [Tan.norm_sq]
    nlinarith [frobSq_nonneg ξ.mat]
  · refine le_csSup ⟨betaRel V 1, fun c hc' => ?_⟩ fun θ => by simpa using (hsm θ).1
    exact he _ _ _ (by simpa using hc' 0) (h.bounds 0).2
  · obtain ⟨ξ, h1, h2⟩ := eig_form hT.2
    have h3 := (form_curv h ho ξ).2
    refine le_of_mul_le_mul_right ?_ h1
    rw [← h2]
    refine h3.trans ?_
    rw [Tan.norm_sq]
    nlinarith [frobSq_nonneg ξ.mat]
  · refine csInf_le ⟨alphaRel V 1, fun c hc' => ?_⟩ fun θ => by simpa using (hsm θ).2
    exact he _ _ _ (h.bounds 0).1 (by simpa using hc' 0)

/-- The bound `γ_⋆ ≥ max (β_⋆ / κ_⋆) (1 / (6 β_⋆))` from the proof of Theorem 6.1. -/
theorem gammaStar_lower (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    max (betaRel V 1 / kappaRel V 1) (1 / (6 * betaRel V 1)) ≤ gammaStar V := by
  have h := normalized_rel hV
  have hb := (rel_one hV ho).2
  have hb0 : 0 < betaRel V 1 := by linarith
  have hg := (gammaStar_le_one hV ho).1
  refine max_le ?_ ?_
  · rw [kappaRel, div_div_cancel₀ hb0.ne']
    exact (spectral_comparison hV ho).1
  · have h1 := (moment_bounds h ho (fun X hX => (weighted_hessian_moment hV ho hX).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (frobSq_nonneg X))) hb0.le
      (gamma_mem (Lstar_symmetric hV ho)).1).1
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- For every non-Gaussian target, `γ_⋆ > α_⋆`. -/
theorem gammaStar_gt (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (hG : ¬ IsGaussianTarget V) : alphaRel V 1 < gammaStar V := by
  have h := normalized_rel hV
  have ha : alphaRel V 1 < 1 := by
    refine (rel_one hV ho).1.lt_of_ne fun h1 => hG (gaussian_of_hess h ho ?_)
    refine hess_eq_one_of_le h ho fun z => ?_
    have := (h.bounds z).1
    rwa [h1, one_smul] at this
  refine (spectral_comparison hV ho).1.lt_of_ne fun he => ?_
  obtain ⟨ξ, h1, h2⟩ := eig_form (gamma_mem (Lstar_symmetric hV ho)).1
  have h3 := (form_curv h ho ξ).1
  rw [h2, ← he, Tan.norm_sq] at h3
  have h4 := frobSq_nonneg ξ.mat
  have h5 : frobSq ξ.mat = 0 := by nlinarith
  rw [form_of_mat_zero h ho (mat_eq_zero h5), ← he] at h2
  nlinarith

namespace LocalSpectralAux

/-- The numerical estimates behind (6.3) and (6.5). -/
theorem core_bounds (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (gammaStar V)⁻¹ ≤ 130 * (logKappa V + √(d * logKappa V)) ∧
      lambdaStar V ≤ 66 * (logKappa V + √(d * logKappa V)) ∧
      (gammaStar V)⁻¹ ≤ 2 * √(kappaRel V 1) ∧ 0 ≤ logKappa V := by
  have h := normalized_rel hV
  obtain ⟨ha1, hb1⟩ := rel_one hV ho
  have hg := (gammaStar_le_one hV ho).1
  have hT := gamma_mem (Lstar_symmetric hV ho)
  have hcomp := spectral_comparison hV ho
  set β := betaRel V 1
  set α := alphaRel V 1
  have ha0 : 0 < α := h.pos
  have hb0 : 0 < β := by linarith
  have hk : kappaRel V 1 = β / α := rfl
  have hbk : β ≤ β / α := by rw [le_div_iff₀ ha0]; nlinarith
  have hL : logKappa V = 1 + Real.log (β / α) := by
    rw [logKappa, hk, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hl0 : 0 ≤ Real.log (β / α) := Real.log_nonneg (by linarith)
  set L := logKappa V
  set t := Real.log (4 * β) with ht
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have htL : t ≤ 2 * L := by
    have h1 : t = 2 * Real.log 2 + Real.log β := by
      rw [ht, Real.log_mul (by norm_num) hb0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have h2 : Real.log β ≤ Real.log (β / α) := Real.log_le_log hb0 hbk
    have h3 := Real.log_two_lt_d9
    linarith
  have hsq : √(d * t) ≤ 2 * √(d * L) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd0 (by linarith : 0 ≤ L), mul_le_mul_of_nonneg_left htL hd0]
  have hB := Real.sqrt_nonneg (d * L)
  have hB' := Real.sqrt_nonneg (d * t)
  have hm : ∀ X : Mat d, X.IsSymm → WW V X ≤ (32 * (t + √(d * t))) * frobSq X := fun X hX =>
    (weighted_hessian_moment hV ho hX).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (frobSq_nonneg X))
  have hm' : ∀ X : Mat d, X.IsSymm → WW V X ≤ β * frobSq X := fun X hX =>
    (weighted_hessian_moment hV ho hX).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (frobSq_nonneg X))
  have e1 := (moment_bounds h ho hm (by positivity) hT.1).1
  have e2 := (moment_bounds h ho hm (by positivity) hT.2).2
  have e3 := (moment_bounds h ho hm' hb0.le hT.1).1
  refine ⟨?_, by linarith, ?_, by linarith⟩
  · rw [inv_le_iff_one_le_mul₀ hg]
    refine e1.trans (mul_le_mul_of_nonneg_right ?_ hg.le)
    linarith
  · have h1 : (gammaStar V)⁻¹ ≤ 4 * β := by
      rw [inv_le_iff_one_le_mul₀ hg]; nlinarith
    have h2 : (gammaStar V)⁻¹ ≤ α⁻¹ := inv_anti₀ ha0 hcomp.1
    have h3 : 0 < (gammaStar V)⁻¹ := inv_pos.2 hg
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by rw [hk]; positivity), hk, sq, div_eq_mul_inv]
    calc _ ≤ (4 * β) * α⁻¹ := mul_le_mul h1 h2 h3.le (by positivity)
      _ = _ := by ring

end LocalSpectralAux

omit [NeZero d] in
/-- (6.3), with a numerical constant that depends on neither the dimension nor the target. -/
theorem local_spectral_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V → IsOptimal V (0, 1) →
      (gammaStar V)⁻¹ ≤ c * min √(kappaRel V 1) (logKappa V + √(d * logKappa V)) ∧
      lambdaStar V ≤ c * min (betaRel V 1) (logKappa V + √(d * logKappa V)) := by
  refine ⟨130, by norm_num, fun d _ V hV ho => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := core_bounds hV ho
  have h4 := (spectral_comparison hV ho).2.2.1
  have hb := (rel_one hV ho).2
  have hB : 0 ≤ logKappa V + √(d * logKappa V) := by linarith [(gammaStar_le_one hV ho).2.2]
  have hs := Real.sqrt_nonneg (kappaRel V 1)
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  exact ⟨le_min (by linarith) h1, le_min (by linarith) (by linarith)⟩

omit [NeZero d] in
/-- (6.5), the local spectral condition number `χ_⋆ = Λ_⋆ / γ_⋆`. -/
theorem local_spectral_condition :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V → IsOptimal V (0, 1) →
      lambdaStar V / gammaStar V ≤
        c * min (kappaRel V 1) (logKappa V ^ 2 + d * logKappa V) := by
  refine ⟨17160, by norm_num, fun d _ V hV ho => ?_⟩
  obtain ⟨h1, h2, h3, hL⟩ := core_bounds hV ho
  obtain ⟨hg, -, hl⟩ := gammaStar_le_one hV ho
  obtain ⟨h4, -, h5, -⟩ := spectral_comparison hV ho
  have h := normalized_rel hV
  have hb := (rel_one hV ho).2
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ?_ ?_
  · have h6 : lambdaStar V / gammaStar V ≤ kappaRel V 1 :=
      div_le_div₀ (by linarith) h5 h.pos h4
    have h7 : 0 ≤ lambdaStar V / gammaStar V := by positivity
    linarith
  · have h8 : √(d * logKappa V) ^ 2 = d * logKappa V := Real.sq_sqrt (by positivity)
    have h9 := Real.sqrt_nonneg (d * logKappa V)
    rw [← h8, div_eq_mul_inv]
    refine (mul_le_mul h2 h1 (by positivity) (by positivity)).trans ?_
    nlinarith [sq_nonneg (logKappa V - √(d * logKappa V))]

/-- Decay of the linearized flow `ξ' = -ℒ_⋆ ξ`. -/
theorem linear_flow_decay (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : ℝ → Tan d}
    (hξ : ∀ t, 0 ≤ t → HasDerivWithinAt ξ (-Lstar V (ξ t)) (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖ξ t‖ ≤ Real.exp (-gammaStar V * t) * ‖ξ 0‖ ∧
      inner ℝ (Lstar V (ξ t)) (ξ t) / 2 ≤
        Real.exp (-2 * gammaStar V * t) * (inner ℝ (Lstar V (ξ 0)) (ξ 0) / 2) := by
  have h := decay (T := Lstar V) (Lstar_symmetric hV ho) (gammaStar_le_one hV ho).1
    (fun v => (Lstar_rayleigh hV ho v).1) hξ ht
  exact ⟨h.1, by linarith [h.2]⟩

end FisherRaoGVI
