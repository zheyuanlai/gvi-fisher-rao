module

public import FisherRaoGVI.HessianVariation
public import FisherRaoGVI.LocalGap
public import FisherRaoGVI.LinearizedUpdates
public import FisherRaoGVI.Flow
public import FisherRaoGVI.Existence

/-! # Proposition D.5 and Corollaries 6.3 and 6.4: local convergence -/

@[expose] public section

open scoped Matrix MatrixOrder

namespace FisherRaoGVI

/-- The threshold (6.6) without its numerical constant. -/
noncomputable def localThreshold {d : ℕ} (V : Vec d → ℝ) : ℝ :=
  alphaRel V 1 * gammaStar V ^ 2 / betaRel V 1 ^ 2

namespace LocalConvergenceAux

variable {d : ℕ} {V : Vec d → ℝ}

theorem normalized [NeZero d] (hV : UniformCurvature V) : Normalized V (alphaRel V 1) (betaRel V 1) := by
  obtain ⟨h1, h2, h3⟩ := curvature_rel hV Matrix.PosDef.one
  exact ⟨hV.contDiff, h2, h3, by simpa [CurvatureBounds] using h1⟩

theorem frobSq_le (ξ : Tan d) : frobSq ξ.mat ≤ 2 * ‖ξ‖ ^ 2 := by
  rw [Tan.norm_sq]; nlinarith [sq_nonneg ‖ξ.vec‖]

theorem act_norm_sq_le (X : Mat d) (v : Vec d) : ‖act X v‖ ^ 2 ≤ frobSq X * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have : act X v i = ∑ j, X i j * v j := rfl
  rw [this]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem quad_abs_le {X : Mat d} (v : Vec d) {c : ℝ} (hc : 0 ≤ c) (h : frobSq X ≤ c ^ 2) :
    |inner ℝ v (act X v)| ≤ c * ‖v‖ ^ 2 := by
  have h1 : ‖act X v‖ ≤ c * ‖v‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    exact (act_norm_sq_le X v).trans (by gcongr)
  calc _ ≤ ‖v‖ * ‖act X v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (c * ‖v‖) := by gcongr
    _ = _ := by ring

theorem param_symm (ξ : Tan d) : ξ.param.2.IsSymm := by
  simp [Tan.param, Matrix.IsSymm, ξ.mat_transpose]

theorem band {ξ : Tan d} {r : ℝ} (h : ‖ξ‖ ≤ r) :
    (1 - 2 * r) • (1 : Mat d) ≤ ξ.param.2 ∧ ξ.param.2 ≤ (1 + 2 * r) • (1 : Mat d) := by
  have hr := (norm_nonneg ξ).trans h
  rw [smul_one_le_iff (param_symm ξ), le_smul_one_iff (param_symm ξ)]
  have e : ∀ v : Vec d, inner ℝ v (act ξ.param.2 v) = ‖v‖ ^ 2 + inner ℝ v (act ξ.mat v) :=
    fun v => by simp [act, Tan.param, inner_add_right]
  have h2 : ∀ v : Vec d, |inner ℝ v (act ξ.mat v)| ≤ 2 * r * ‖v‖ ^ 2 := fun v =>
    quad_abs_le v (by positivity) ((frobSq_le ξ).trans (by nlinarith [norm_nonneg ξ]))
  constructor <;> intro v <;> rw [e] <;> have := abs_le.1 (h2 v) <;> linarith

theorem posDef {ξ : Tan d} {r : ℝ} (h : ‖ξ‖ ≤ r) (hr : r < 1 / 2) : ξ.param.2.PosDef := by
  have h1 : ((1 - 2 * r) • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul (by linarith)
  simpa using h1.add_posSemidef (Matrix.le_iff.1 (band h).1)

theorem param_ofParam {a : Param d} (ha : a.2.PosDef) : (Tan.ofParam a).param = a := by
  refine Prod.ext rfl ?_
  change 1 + (Tan.ofParam a).mat = a.2
  rw [Tan.ofParam, Tan.mat_mk, add_sub_cancel]
  rw [Matrix.transpose_sub, Matrix.transpose_one, show a.2ᵀ = a.2 from posDef_isSymm ha]

theorem param_zero : (0 : Tan d).param = (0, 1) := by simp [Tan.param]

theorem gap_eq (a : Param d) (ha : a.2.PosDef) :
    gap V (0, 1) a = objT V (Tan.ofParam a) - objT V 0 := by
  rw [objT, objT, param_ofParam ha, param_zero, gap]

theorem gap_param (ξ : Tan d) : gap V (0, 1) ξ.param = objT V ξ - objT V 0 := by
  rw [objT, objT, param_zero, gap]

/-- Second-order Taylor bound from a bound on the variation of the gradient. -/
theorem taylor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {G : E → E} {L : E →L[ℝ] E} {s : Set E} (hs : Convex ℝ s) {ε : ℝ}
    (hf : ∀ x ∈ s, HasGradientAt f (G x) x)
    (hG : ∀ x ∈ s, ∀ y ∈ s, ‖G y - G x - L (y - x)‖ ≤ ε * ‖y - x‖) {x y : E} (hx : x ∈ s)
    (hy : y ∈ s) : |f y - f x - inner ℝ (G x) (y - x) - inner ℝ (L (y - x)) (y - x) / 2| ≤
      ε / 2 * ‖y - x‖ ^ 2 := by
  set h := y - x with hh
  have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ s := fun t ht => by
    have := hs.add_smul_sub_mem hx hy ht
    exact this
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => f (x + t • h) - f x - t * inner ℝ (G x) h - t ^ 2 * (inner ℝ (L h) h / 2))
      (inner ℝ (G (x + t • h) - G x - L (t • h)) h) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hf _ (hm t ht)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := ((h2.sub_const (f x)).sub ((hasDerivAt_id t).mul_const (inner ℝ (G x) h))).sub
      (((hasDerivAt_id t).pow 2).mul_const (inner ℝ (L h) h / 2))
    refine h3.congr_deriv ?_
    simp [inner_sub_left, inner_smul_left]
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => f (x + t • h) - f x - t * inner ℝ (G x) h - t ^ 2 * (inner ℝ (L h) h / 2))
    (f' := fun t => inner ℝ (G (x + t • h) - G x - L (t • h)) h)
    (B := fun t => ε / 2 * ‖h‖ ^ 2 * t ^ 2) (B' := fun t => ε * t * ‖h‖ ^ 2)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp)
    (fun t => (((hasDerivAt_id t).pow 2).const_mul (ε / 2 * ‖h‖ ^ 2)).congr_deriv (by simp; ring))
    (fun t ht => ?_) (Set.right_mem_Icc.2 zero_le_one)
  · simpa [hh, Real.norm_eq_abs] using key
  · have h1 := hG x hx _ (hm t ⟨ht.1, ht.2.le⟩)
    rw [add_sub_cancel_left] at h1
    calc _ ≤ ‖G (x + t • h) - G x - L (t • h)‖ * ‖h‖ := norm_inner_le_norm _ _
      _ ≤ ε * ‖t • h‖ * ‖h‖ := by gcongr
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg ht.1]; ring

/-- The gradient of `objT` in the fixed inner product. -/
noncomputable abbrev grad (V : Vec d → ℝ) (ξ : Tan d) : Tan d :=
  Tan.mk (-score V ξ.param) (meanHess V ξ.param - ξ.param.2⁻¹)

variable [NeZero d]

theorem grad_zero (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) : grad V 0 = 0 := by
  obtain ⟨h1, h2⟩ := optimal_stationary (normalized hV) ho
  have h : (0 : Tan d).param.2⁻¹ = meanHess V (0 : Tan d).param := by rw [param_zero]; exact h2
  refine Tan.ext ?_ ?_
  · rw [Tan.vec_mk, param_zero, h1, neg_zero]; rfl
  · rw [grad, ← h, sub_self, Tan.mat_mk Matrix.transpose_zero]; rfl

/-- On the ball of radius `r` the gradient is `ℒ_⋆` up to `64 β_⋆ r`. -/
theorem grad_near (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {r : ℝ} (hr : r ≤ 1 / 4)
    {x y : Tan d} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖grad V y - grad V x - Lstar V (y - x)‖ ≤ 64 * betaRel V 1 * r * ‖y - x‖ := by
  have hβ : 0 < betaRel V 1 := (normalized hV).pos.trans_le (normalized hV).le
  have hp : ∀ ξ ∈ Metric.closedBall (0 : Tan d) r, ξ.param.2.PosDef := fun ξ hξ =>
    posDef (mem_closedBall_zero_iff.1 hξ) (by linarith)
  have hg : ∀ ξ ∈ Metric.closedBall (0 : Tan d) r, gradient (objT V) ξ = grad V ξ := fun ξ hξ =>
    (objT_gradient hV (hp ξ hξ)).gradient
  have mx := mem_closedBall_zero_iff.2 hx
  have my := mem_closedBall_zero_iff.2 hy
  rw [← hg x mx, ← hg y my]
  refine (convex_closedBall (0 : Tan d) r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun ξ hξ => objT_gradient_differentiable hV (hp ξ hξ)) (fun ξ hξ => ?_) mx my
  have h1 := mem_closedBall_zero_iff.1 hξ
  have hr0 := (norm_nonneg ξ).trans h1
  obtain ⟨b1, b2⟩ := band h1
  have hone : (0 : Mat d) ≤ 1 := Matrix.PosSemidef.one.nonneg
  refine (hessian_variation hV ho (le_trans ?_ b1) (b2.trans ?_)).trans (by gcongr)
  · exact smul_le_smul_of_nonneg_right (by linarith) hone
  · exact smul_le_smul_of_nonneg_right (by linarith) hone

/-- Second-order expansion of the objective on the ball of radius `r`. -/
theorem objT_near (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {r : ℝ} (hr : r ≤ 1 / 4)
    {x y : Tan d} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |objT V y - objT V x - inner ℝ (grad V x) (y - x) - inner ℝ (Lstar V (y - x)) (y - x) / 2| ≤
      64 * betaRel V 1 * r / 2 * ‖y - x‖ ^ 2 :=
  taylor (convex_closedBall (0 : Tan d) r)
    (fun ξ hξ => objT_gradient hV (posDef (mem_closedBall_zero_iff.1 hξ) (by linarith)))
    (fun x hx y hy => grad_near hV ho hr (mem_closedBall_zero_iff.1 hx)
      (mem_closedBall_zero_iff.1 hy)) (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy)

omit [NeZero d] in
theorem sqrt_transpose (C : Mat d) : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian

omit [NeZero d] in
theorem frobSq_transpose (X : Mat d) : frobSq Xᵀ = frobSq X := Finset.sum_comm

omit [NeZero d] in
theorem le_frobSq_sqrt_mul {C : Mat d} (hC : C.PosDef) {l : ℝ} (h : l • (1 : Mat d) ≤ C)
    (X : Mat d) : l * frobSq X ≤ frobSq (CFC.sqrt C * X) := by
  have hX : 0 ≤ X * Xᵀ := by
    have := Matrix.posSemidef_self_mul_conjTranspose X
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this.nonneg
  have := trace_mul_mono h hX
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm X] at this
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul, sqrt_transpose]
  refine this.trans (le_of_eq ?_)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  congr 1
  conv_lhs => rw [← sqrt_mul_sqrt hC]
  simp only [Matrix.mul_assoc]

omit [NeZero d] in
/-- `c² ‖X‖_F² ≤ ‖C^{1/2} X C^{1/2}‖_F² ≤ c'² ‖X‖_F²` when `c I ≼ C ≼ c' I`. -/
theorem frobSq_conj {C : Mat d} (hC : C.PosDef) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h1 : l • (1 : Mat d) ≤ C) (h2 : C ≤ u • (1 : Mat d)) (X : Mat d) :
    l ^ 2 * frobSq X ≤ frobSq (CFC.sqrt C * X * CFC.sqrt C) ∧
      frobSq (CFC.sqrt C * X * CFC.sqrt C) ≤ u ^ 2 * frobSq X := by
  have e : frobSq (X * CFC.sqrt C) = frobSq (CFC.sqrt C * Xᵀ) := by
    rw [← frobSq_transpose, Matrix.transpose_mul, sqrt_transpose]
  rw [mul_assoc]
  constructor
  · refine le_trans ?_ (le_frobSq_sqrt_mul hC h1 _)
    rw [e, sq, mul_assoc, ← frobSq_transpose X]
    exact mul_le_mul_of_nonneg_left (le_frobSq_sqrt_mul hC h1 _) hl
  · refine (frobSq_sqrt_mul_le hC h2 _).trans ?_
    rw [e, sq, mul_assoc, ← frobSq_transpose X]
    exact mul_le_mul_of_nonneg_left (frobSq_sqrt_mul_le hC h2 _) hu

omit [NeZero d] in
theorem conj_sub {C : Mat d} (hC : C.PosDef) (H : Mat d) :
    CFC.sqrt C * (H - C⁻¹) * CFC.sqrt C = CFC.sqrt C * H * CFC.sqrt C - 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef hC).isUnit
  have h : CFC.sqrt C * C⁻¹ * CFC.sqrt C = 1 := by
    have : C⁻¹ = (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ := by rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hC]
    rw [this, ← mul_assoc, Matrix.mul_nonsing_inv _ hd, one_mul, Matrix.nonsing_inv_mul _ hd]
  rw [mul_sub, sub_mul, h]

omit [NeZero d] in
theorem frobSq_neg (X : Mat d) : frobSq (-X) = frobSq X := by simp [frobSq]

theorem grad_mat (hV : UniformCurvature V) {ξ : Tan d} (hξ : ξ.param.2.PosDef) :
    (grad V ξ).mat = meanHess V ξ.param - ξ.param.2⁻¹ :=
  Tan.mat_mk <| by
    rw [Matrix.transpose_sub, (meanHess_isSymm (normalized hV) _).eq, (posDef_isSymm hξ.inv).eq]

/-- The Fisher–Rao gradient norm against the fixed-metric gradient norm. -/
theorem gradNormSq_near (hV : UniformCurvature V) {ξ : Tan d} {r : ℝ} (h : ‖ξ‖ ≤ r)
    (hr : r ≤ 1 / 4) :
    (1 - 2 * r) ^ 2 * ‖grad V ξ‖ ^ 2 ≤ gradNormSq V ξ.param ∧
      gradNormSq V ξ.param ≤ (1 + 2 * r) ^ 2 * ‖grad V ξ‖ ^ 2 := by
  have hr0 := (norm_nonneg ξ).trans h
  have hp := posDef h (by linarith)
  obtain ⟨b1, b2⟩ := band h
  obtain ⟨f1, f2⟩ := frobSq_conj hp (by linarith) (by linarith) b1 b2 (grad V ξ).mat
  rw [grad_mat hV hp, conj_sub hp, ← frobSq_neg (_ - 1), neg_sub] at f1 f2
  have g1 := (smul_one_le_iff (param_symm ξ)).1 b1 (score V ξ.param)
  have g2 := (le_smul_one_iff (param_symm ξ)).1 b2 (score V ξ.param)
  have hn : ‖(grad V ξ).vec‖ ^ 2 = ‖score V ξ.param‖ ^ 2 := by rw [Tan.vec_mk, norm_neg]
  rw [Tan.norm_sq, hn, grad_mat hV hp, gradNormSq]
  have := sq_nonneg ‖score V ξ.param‖
  constructor <;> nlinarith [mul_nonneg hr0 this, mul_nonneg (mul_nonneg hr0 hr0) this,
    mul_nonneg (mul_nonneg hr0 (by linarith : 0 ≤ 1 - 2 * r)) this]

omit [NeZero d] in
theorem gradNormSq_nonneg {a : Param d} (ha : a.2.PosDef) : 0 ≤ gradNormSq V a := by
  have := (smul_one_le_iff (posDef_isSymm ha) (c := 0)).1
    (by rw [zero_smul]; exact ha.posSemidef.nonneg) (score V a)
  rw [zero_mul] at this
  exact add_nonneg this (div_nonneg (frobSq_nonneg _) zero_le_two)

/-- Local gradient domination with a constant tending to `2 γ_⋆` as `r → 0`. -/
theorem local_domination (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : Tan d} {r : ℝ}
    (h : ‖ξ‖ ≤ r) (hr : r ≤ 1 / 4) (hg : 64 * betaRel V 1 * r < gammaStar V) :
    2 * (gammaStar V - 64 * betaRel V 1 * r) * (1 - 2 * r) ^ 2 * gap V (0, 1) ξ.param ≤
      gradNormSq V ξ.param := by
  have h0 : ‖(0 : Tan d)‖ ≤ r := by simpa using (norm_nonneg ξ).trans h
  have h1 := (abs_le.1 (objT_near hV ho hr h h0)).1
  have h2 := (Lstar_rayleigh hV ho (0 - ξ)).1
  rw [zero_sub, inner_neg_right, norm_neg] at h1
  rw [zero_sub, norm_neg] at h2
  set g := gammaStar V - 64 * betaRel V 1 * r with hgdef
  have hg' : 0 < g := by linarith
  have h3 : inner ℝ (grad V ξ) ξ ≤ ‖grad V ξ‖ * ‖ξ‖ := real_inner_le_norm _ _
  have h4 : 2 * g * gap V (0, 1) ξ.param ≤ ‖grad V ξ‖ ^ 2 := by
    rw [gap_param]
    have : objT V ξ - objT V 0 ≤ ‖grad V ξ‖ * ‖ξ‖ - g / 2 * ‖ξ‖ ^ 2 := by
      rw [hgdef]; linarith
    nlinarith [sq_nonneg (‖grad V ξ‖ - g * ‖ξ‖)]
  calc _ = (1 - 2 * r) ^ 2 * (2 * g * gap V (0, 1) ξ.param) := by ring
    _ ≤ (1 - 2 * r) ^ 2 * ‖grad V ξ‖ ^ 2 := by gcongr
    _ ≤ _ := (gradNormSq_near hV h hr).1

/-- Decay of the gap along the flow from gradient domination on a sublevel set. -/
theorem flow_decay (hV : UniformCurvature V) {ρ δ : ℝ}
    (hd : ∀ a : Param d, a.2.PosDef → gap V (0, 1) a ≤ δ →
      ρ * gap V (0, 1) a ≤ gradNormSq V a) {a : ℝ → Param d} (ha : IsFlow V a)
    (h0 : gap V (0, 1) (a 0) ≤ δ) {t : ℝ} (ht : 0 ≤ t) :
    gap V (0, 1) (a t) ≤ Real.exp (-ρ * t) * gap V (0, 1) (a 0) := by
  have hD : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => gap V (0, 1) (a s)) (-gradNormSq V (a t))
      (Set.Ici 0) t := fun t ht => (flow_dissipation (normalized hV) ha ht).sub_const _
  have m1 : AntitoneOn (fun s => gap V (0, 1) (a s)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hD t ht).continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    exact neg_nonpos.2 (gradNormSq_nonneg (ha.posDef t (interior_subset ht)))
  have hE : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Real.exp (ρ * s) * gap V (0, 1) (a s))
      (Real.exp (ρ * t) * (ρ * gap V (0, 1) (a t) - gradNormSq V (a t))) (Set.Ici 0) t :=
    fun t ht => by
      have := (((hasDerivAt_id t).const_mul ρ).exp.hasDerivWithinAt (s := Set.Ici 0)).mul (hD t ht)
      refine this.congr_deriv ?_
      simp only [id]; ring
  have m2 : AntitoneOn (fun s => Real.exp (ρ * s) * gap V (0, 1) (a s)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hE t ht).continuousWithinAt)
      (fun t ht => (hE t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht' : 0 ≤ t := interior_subset ht
    have := hd _ (ha.posDef t ht') ((m1 Set.self_mem_Ici ht' ht').trans h0)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have := m2 Set.self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at this
  rwa [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]

omit [NeZero d] in
theorem gap_nonneg (ho : IsOptimal V (0, 1)) {a : Param d} (ha : a.2.PosDef) :
    0 ≤ gap V (0, 1) a := sub_nonneg.2 (ho.le a ha)

theorem constants (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    0 < alphaRel V 1 ∧ alphaRel V 1 ≤ gammaStar V ∧ gammaStar V ≤ 1 ∧ 1 ≤ lambdaStar V ∧
      lambdaStar V ≤ betaRel V 1 := by
  obtain ⟨-, h1, h2⟩ := gammaStar_le_one hV ho
  obtain ⟨h3, -, h4, -⟩ := spectral_comparison hV ho
  exact ⟨(normalized hV).pos, h3, h1, h2, h4⟩

/-- Small sublevel sets lie in small balls. -/
theorem norm_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {a : Param d}
    (ha : a.2.PosDef) {δ r : ℝ} (hr : 0 ≤ r) (h1 : δ ≤ 1 / 32) (h2 : 8 * δ ≤ alphaRel V 1 * r ^ 2)
    (h : gap V (0, 1) a ≤ δ) : ‖Tan.ofParam a‖ ≤ r := by
  have hα := (constants hV ho).1
  refine abs_le_of_sq_le_sq' ((norm_le_of_gap hV ho ha (h.trans h1)).trans ?_) hr |>.2
  rw [div_mul_eq_mul_div, div_le_iff₀ hα]
  linarith

/-- The decay rate that holds on the sublevel set of height `δ`. -/
theorem flow_rate (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {δ r ρ : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hg : 64 * betaRel V 1 * r < gammaStar V) (h1 : δ ≤ 1 / 32)
    (h2 : 8 * δ ≤ alphaRel V 1 * r ^ 2)
    (hρ : ρ ≤ 2 * (gammaStar V - 64 * betaRel V 1 * r) * (1 - 2 * r) ^ 2) {a : Param d}
    (ha : a.2.PosDef) (h : gap V (0, 1) a ≤ δ) : ρ * gap V (0, 1) a ≤ gradNormSq V a := by
  have := local_domination hV ho (norm_le hV ho ha hr0 h1 h2 h) hr hg
  rw [param_ofParam ha] at this
  exact (mul_le_mul_of_nonneg_right hρ (gap_nonneg ho ha)).trans this

/-- `U diag(w) Uᵀ`. -/
abbrev dg (U : Mat d) (w : Fin d → ℝ) : Mat d := U * Matrix.diagonal w * Uᵀ

omit [NeZero d] in
theorem dg_isSymm (U : Mat d) (w : Fin d → ℝ) : (dg U w).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]

omit [NeZero d] in
theorem one_sub_dg {U : Mat d} (h : U * Uᵀ = 1) (w : Fin d → ℝ) :
    1 - dg U w = dg U fun i => 1 - w i := by
  rw [dg, dg, ← Matrix.diagonal_sub (fun _ => 1) w, Matrix.diagonal_one, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, h]

omit [NeZero d] in
theorem one_add_dg {U : Mat d} (h : U * Uᵀ = 1) (w : Fin d → ℝ) :
    1 + dg U w = dg U fun i => 1 + w i := by
  rw [dg, dg, ← Matrix.diagonal_add (fun _ => 1) w, Matrix.diagonal_one, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, h]

omit [NeZero d] in
theorem dg_smul (U : Mat d) (c : ℝ) (w : Fin d → ℝ) : c • dg U w = dg U (fun i => c * w i) := by
  rw [dg, dg, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl

omit [NeZero d] in
theorem dg_mul {U : Mat d} (h : Uᵀ * U = 1) (w v : Fin d → ℝ) :
    dg U w * dg U v = dg U fun i => w i * v i := by
  rw [dg, dg, dg, ← Matrix.diagonal_mul_diagonal]
  calc _ = U * Matrix.diagonal w * (Uᵀ * U) * Matrix.diagonal v * Uᵀ := by noncomm_ring
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc U]

omit [NeZero d] in
theorem breg_cov {C H : Mat d} (hC : C.PosDef) {τ : ℝ} {U : Mat d} {μ : Fin d → ℝ}
    (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (hM : CFC.sqrt C * H * CFC.sqrt C = dg U μ)
    (hμ : ∀ i, 1 + τ * μ i ≠ 0) :
    (1 + τ) • (C⁻¹ + τ • H)⁻¹ =
      CFC.sqrt C * dg U (fun i => (1 + τ) / (1 + τ * μ i)) * CFC.sqrt C := by
  have hRR := sqrt_mul_sqrt hC
  have hRu := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_posDef hC).isUnit
  set R := CFC.sqrt C
  have r1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
  have r2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRu
  have hC : C⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hinv : (C⁻¹ + τ • H)⁻¹ = R * dg U (fun i => 1 / (1 + τ * μ i)) * R := by
    refine Matrix.inv_eq_left_inv ?_
    have e1 : R * (C⁻¹ + τ • H) * R = dg U fun i => 1 + τ * μ i := by
      rw [Matrix.mul_add, Matrix.add_mul, hC, Matrix.mul_smul, Matrix.smul_mul, hM, dg_smul,
        show R * (R⁻¹ * R⁻¹) * R = (R * R⁻¹) * (R⁻¹ * R) by simp only [Matrix.mul_assoc], r1, r2,
        Matrix.one_mul, one_add_dg h1]
    have e2 : dg U (fun i => 1 / (1 + τ * μ i)) * dg U (fun i => 1 + τ * μ i) = 1 := by
      rw [dg_mul h2]
      simp only [one_div, inv_mul_cancel₀ (hμ _), dg, Matrix.diagonal_one, Matrix.mul_one, h1]
    calc _ = R * (dg U (fun i => 1 / (1 + τ * μ i)) * (R * (C⁻¹ + τ • H) * R)) * R⁻¹ := by
          simp only [Matrix.mul_assoc, r1, Matrix.mul_one]
      _ = 1 := by rw [e1, e2, Matrix.mul_one, r1]
  rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, dg_smul]
  simp only [mul_one_div]

/-- `Δt z φ(z)` for the two updates, as a function of `x = Δt z`. -/
noncomputable def incr (u : Update) (τ x : ℝ) : ℝ :=
  match u with
  | .riemannian => 1 - Real.exp (-x)
  | .bregman => x / (1 + τ + x)

theorem incr_bounds (u : Update) {τ x : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hx : |x| ≤ 1 / 8) :
    x ^ 2 / 2 ≤ x * incr u τ x ∧ incr u τ x ^ 2 ≤ 8 / 7 * (x * incr u τ x) := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  cases u
  · have h := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg]; linarith)
    simp only [incr]
    set e := 1 - Real.exp (-x) with he
    have h2 : |e - x| ≤ |x| / 8 := by
      rw [abs_sub_comm, show x - e = Real.exp (-x) - 1 - -x by rw [he]; ring]
      refine h.trans ?_
      rw [neg_sq, ← sq_abs]
      nlinarith [abs_nonneg x]
    obtain ⟨t, ht⟩ : ∃ t, e = x + t := ⟨e - x, by ring⟩
    rw [ht, add_sub_cancel_left] at h2
    rw [ht]
    have h3 : t ^ 2 ≤ x ^ 2 / 64 := by
      rw [← sq_abs t, ← sq_abs x]; nlinarith [abs_nonneg x, abs_nonneg t]
    have h4 := abs_le.1 (show |x * t| ≤ x ^ 2 / 8 by
      rw [abs_mul, ← sq_abs x]; nlinarith [abs_nonneg x])
    constructor <;> nlinarith [h4.1, h4.2]
  · simp only [incr]
    have hD : 0 < 1 + τ + x := by linarith
    have e1 : x * (x / (1 + τ + x)) = x ^ 2 / (1 + τ + x) := by ring
    rw [e1, div_pow]
    constructor
    · exact div_le_div_of_nonneg_left (sq_nonneg x) hD (by linarith)
    · rw [div_le_iff₀ (by positivity)]
      have : 8 / 7 * (x ^ 2 / (1 + τ + x)) * (1 + τ + x) ^ 2 = 8 / 7 * x ^ 2 * (1 + τ + x) := by
        field_simp
      rw [this]
      nlinarith [sq_nonneg x]

omit [NeZero d] in
/-- The covariance step of either update in the eigenbasis of `S = C^{1/2}(H - C⁻¹)C^{1/2}`. -/
theorem update_eq (u : Update) {a : Param d} (ha : a.2.PosDef) {τ : ℝ} (h0 : 0 < τ)
    {U : Mat d} {z : Fin d → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hS : CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 - 1 = dg U z)
    (hz : ∀ i, |τ * z i| ≤ 1 / 8) :
    exactUpdate u V τ a = (a.1 + τ • act a.2 (score V a),
      CFC.sqrt a.2 * (1 - dg U fun i => incr u τ (τ * z i)) * CFC.sqrt a.2) := by
  rw [one_sub_dg h1]
  cases u
  · refine Prod.ext rfl ?_
    change CFC.sqrt a.2 * NormedSpace.exp (τ • (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)) *
      CFC.sqrt a.2 = _
    rw [← neg_sub, hS, smul_neg, ← neg_smul, dg_smul, exp_diag h1]
    simp only [incr, sub_sub_cancel, neg_mul]
  · refine Prod.ext rfl ?_
    change (1 + τ) • (a.2⁻¹ + τ • meanHess V a)⁻¹ = _
    have hz' : ∀ i, 1 + τ * (1 + z i) ≠ 0 := fun i => by
      have := (abs_le.1 (hz i)).1
      exact ne_of_gt (by linarith)
    rw [breg_cov ha h1 h2 (μ := fun i => 1 + z i) (by rw [← one_add_dg h1, ← hS]; abel) hz']
    congr 3
    ext i
    have := hz' i
    have h3 : 1 + τ + τ * z i ≠ 0 := by rwa [mul_add, mul_one, ← add_assoc] at this
    simp only [incr]
    rw [mul_add, mul_one, ← add_assoc]
    field_simp
    ring

omit [NeZero d] in
theorem norm_act_sq_le {C : Mat d} (hC : C.PosDef) {Λ : ℝ} (hΛ0 : 0 < Λ)
    (hΛ : C ≤ Λ • (1 : Mat d)) (g : Vec d) : ‖act C g‖ ^ 2 ≤ Λ * inner ℝ g (act C g) := by
  have h3 := inv_anti hC hΛ
  have h4 : (Λ • (1 : Mat d))⁻¹ = Λ⁻¹ • 1 := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hΛ0.ne', one_smul])
  rw [h4, smul_one_le_iff (posDef_isSymm hC.inv)] at h3
  have h5 := mul_le_mul_of_nonneg_left (h3 (act C g)) hΛ0.le
  have h6 : act C⁻¹ (act C g) = g := by
    have : act C⁻¹ (act C g) = act (C⁻¹ * C) g := by simp [act]
    rw [this, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit)]
    simp [act]
  rwa [mul_inv_cancel_left₀ hΛ0.ne', h6, real_inner_comm] at h5

/-- The displacement of either update against the fixed-metric gradient. -/
theorem update_step (hV : UniformCurvature V) (u : Update) {ξ : Tan d} (hξ : ‖ξ‖ ≤ 1 / 16) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hp : τ * ‖grad V ξ‖ ≤ 1 / 16) :
    ∃ η : Tan d, exactUpdate u V τ ξ.param = (ξ + η).param ∧
      τ / 2 * gradNormSq V ξ.param ≤ -inner ℝ (grad V ξ) η ∧
      ‖η‖ ^ 2 ≤ 3 / 2 * τ * -inner ℝ (grad V ξ) η := by
  have hC := posDef hξ (by norm_num)
  obtain ⟨b1, b2⟩ := band hξ
  have hRs := sqrt_transpose ξ.param.2
  have hRR := sqrt_mul_sqrt hC
  have hSs : (CFC.sqrt ξ.param.2 * meanHess V ξ.param * CFC.sqrt ξ.param.2 - 1).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hRs,
      (meanHess_isSymm (normalized hV) _).eq, Matrix.transpose_one, Matrix.mul_assoc]
  obtain ⟨U, z, u1, u2, hS⟩ := exists_diag hSs
  have hf := (frobSq_conj hC (by norm_num) (by norm_num) b1 b2 (grad V ξ).mat).2
  rw [grad_mat hV hC, conj_sub hC, hS, frobSq_diag u2, ← grad_mat hV hC] at hf
  have hz : ∀ i, |τ * z i| ≤ 1 / 8 := fun i => by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have e1 : z i ^ 2 ≤ ∑ i, z i ^ 2 :=
      Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have e2 := frobSq_le (grad V ξ)
    have e3 : (τ * ‖grad V ξ‖) ^ 2 ≤ (1 / 16) ^ 2 := by gcongr
    have e4 : z i ^ 2 ≤ 4 * ‖grad V ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖grad V ξ‖]
    calc (τ * z i) ^ 2 = τ ^ 2 * z i ^ 2 := by ring
      _ ≤ τ ^ 2 * (4 * ‖grad V ξ‖ ^ 2) := by gcongr
      _ = 4 * (τ * ‖grad V ξ‖) ^ 2 := by ring
      _ ≤ _ := by linarith
  set e : Fin d → ℝ := fun i => incr u τ (τ * z i) with he
  set g := score V ξ.param with hg
  set C := ξ.param.2 with hCdef
  set R := CFC.sqrt C with hR
  have hWs : (-(R * dg U e * R))ᵀ = -(R * dg U e * R) := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, hRs, (dg_isSymm U e).eq,
      ← Matrix.mul_assoc]
  set η : Tan d := Tan.mk (τ • act C g) (-(R * dg U e * R)) with hη
  have m1 : η.mat = -(R * dg U e * R) := Tan.mat_mk hWs
  -- scalar sums
  have s1 : τ * (∑ i, z i ^ 2) / 2 ≤ ∑ i, z i * e i := by
    rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_of_mul_le_mul_left ?_ h0
    have := (incr_bounds u h0 h1 (hz i)).1
    calc _ = (τ * z i) ^ 2 / 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have s2 : ∑ i, e i ^ 2 ≤ 8 / 7 * τ * ∑ i, z i * e i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ((incr_bounds u h0 h1 (hz i)).2).trans (le_of_eq ?_)
    ring
  have hA := norm_act_sq_le hC (by norm_num) b2 g
  have hA0 : 0 ≤ inner ℝ g (act C g) := by nlinarith [sq_nonneg ‖act C g‖]
  have hG : gradNormSq V ξ.param = inner ℝ g (act C g) + (∑ i, z i ^ 2) / 2 := by
    rw [gradNormSq, ← frobSq_neg (1 - _), neg_sub, hS, frobSq_diag u2]
  have hI : -inner ℝ (grad V ξ) η = τ * inner ℝ g (act C g) + (∑ i, z i * e i) / 2 := by
    have t : ((grad V ξ).mat * (R * dg U e * R)).trace = ∑ i, z i * e i := by
      have : ((grad V ξ).mat * (R * dg U e * R)).trace =
          ((R * (meanHess V ξ.param - C⁻¹) * R) * dg U e).trace := by
        rw [grad_mat hV hC, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
        rfl
      rw [this, conj_sub hC, hS]
      exact (congrArg Matrix.trace (dg_mul u2 z e)).trans (trace_diag u2)
    rw [Tan.inner_def, m1, Matrix.mul_neg, Matrix.trace_neg, t, hη, Tan.vec_mk, Tan.vec_mk,
      inner_neg_left, inner_smul_right]
    ring
  have hN : ‖η‖ ^ 2 ≤ 9 / 8 * τ ^ 2 * inner ℝ g (act C g) + 81 / 128 * ∑ i, e i ^ 2 := by
    have := (frobSq_conj hC (by norm_num) (by norm_num) b1 b2 (dg U e)).2
    rw [frobSq_diag u2] at this
    rw [Tan.norm_sq, m1, frobSq_neg, hη, Tan.vec_mk, norm_smul, mul_pow, Real.norm_of_nonneg h0.le]
    nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg τ)]
  refine ⟨η, ?_, ?_, ?_⟩
  · rw [update_eq u hC h0 u1 u2 hS hz]
    refine Prod.ext rfl ?_
    change R * (1 - dg U e) * R = 1 + (ξ + η).mat
    rw [Tan.mat_add, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRR, hCdef]
    simp only [Tan.param]; abel
  · rw [hG, hI]
    nlinarith [mul_nonneg h0.le hA0]
  · rw [hI]
    have hP : 0 ≤ ∑ i, z i * e i :=
      le_trans (by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (z i); positivity) s1
    nlinarith [mul_nonneg h0.le hP, mul_nonneg (sq_nonneg τ) hA0]

/-- The radius `R = γ_⋆ / (256 β_⋆)` and the threshold of Proposition D.5. -/
theorem radius (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 256 ∧ 64 * betaRel V 1 * R = gammaStar V / 4 ∧
      2⁻¹ ^ 24 * localThreshold V ≤ 1 / 32 ∧
      8 * (2⁻¹ ^ 24 * localThreshold V) ≤ alphaRel V 1 * (R / 3) ^ 2 := by
  obtain ⟨hα, hγ, hγ1, hΛ, hβ⟩ := constants hV ho
  have hγ0 := hα.trans_le hγ
  have hβ1 : 1 ≤ betaRel V 1 := hΛ.trans hβ
  have hβ0 : 0 < betaRel V 1 := by linarith
  have hT : localThreshold V ≤ 1 := by
    rw [localThreshold, div_le_one (by positivity)]
    calc _ ≤ (1 : ℝ) * 1 ^ 2 := by gcongr; linarith
      _ ≤ betaRel V 1 ^ 2 := by nlinarith
  refine ⟨gammaStar V / (256 * betaRel V 1), by positivity, ?_, by field_simp; norm_num, by linarith,
    ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have : alphaRel V 1 * (gammaStar V / (256 * betaRel V 1) / 3) ^ 2 =
        1 / 589824 * localThreshold V := by rw [localThreshold]; field_simp; norm_num
    rw [this, ← mul_assoc]
    have : 0 < localThreshold V := by rw [localThreshold]; positivity
    gcongr
    norm_num

/-- One step of either update contracts the gap on the sublevel set. -/
theorem update_contract (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update)
    {a : Param d} (ha : a.2.PosDef) (h : gap V (0, 1) a ≤ 2⁻¹ ^ 24 * localThreshold V) :
    (exactUpdate u V (2 * lambdaStar V)⁻¹ a).2.PosDef ∧
      gap V (0, 1) (exactUpdate u V (2 * lambdaStar V)⁻¹ a) ≤
        (1 - 1 / (8 * (lambdaStar V / gammaStar V))) * gap V (0, 1) a := by
  obtain ⟨hα, hγ, hγ1, hΛ, hβ⟩ := constants hV ho
  obtain ⟨R, hR0, hR, hRβ, hδ, hδ'⟩ := radius hV ho
  have hγ0 := hα.trans_le hγ
  set ξ := Tan.ofParam a with hξ
  have hn : ‖ξ‖ ≤ R / 3 := norm_le hV ho ha (by positivity) hδ hδ' h
  have hξR : ‖ξ‖ ≤ R := by linarith
  have h0R : ‖(0 : Tan d)‖ ≤ R := by simpa using hR0.le
  have hn0 := norm_nonneg ξ
  have ea : ξ.param = a := param_ofParam ha
  -- the gradient at `ξ`
  have hp : ‖grad V ξ‖ ≤ 9 / 4 * lambdaStar V * ‖ξ‖ := by
    have g1 := grad_near hV ho (by linarith) h0R hξR
    rw [grad_zero hV ho, sub_zero, sub_zero, hRβ] at g1
    have g2 := riem_linear_contraction hV ho (inv_pos.2 (by linarith)) le_rfl ξ
    have g3 : ‖Lstar V ξ‖ ≤ 2 * lambdaStar V * ‖ξ‖ := by
      have e1 : Lstar V ξ = lambdaStar V • (ξ - (ξ - (lambdaStar V)⁻¹ • Lstar V ξ)) := by
        rw [sub_sub_cancel, smul_inv_smul₀ (by linarith)]
      have e2 : (1 - (lambdaStar V)⁻¹ * gammaStar V) * ‖ξ‖ ≤ ‖ξ‖ := by
        have : 0 ≤ (lambdaStar V)⁻¹ * gammaStar V := by positivity
        nlinarith
      rw [e1, norm_smul, Real.norm_of_nonneg (by linarith)]
      have := norm_sub_le ξ (ξ - (lambdaStar V)⁻¹ • Lstar V ξ)
      calc _ ≤ lambdaStar V * (2 * ‖ξ‖) := by gcongr; linarith
        _ = _ := by ring
    have g4 := norm_le_norm_add_norm_sub' (grad V ξ) (Lstar V ξ)
    nlinarith
  set τ := (2 * lambdaStar V)⁻¹ with hτ
  have hτΛ : τ * lambdaStar V = 1 / 2 := by rw [hτ]; field_simp
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 2 := by nlinarith
  have hpτ : τ * ‖grad V ξ‖ ≤ 9 / 8 * ‖ξ‖ := by
    calc _ ≤ τ * (9 / 4 * lambdaStar V * ‖ξ‖) := by gcongr
      _ = 9 / 4 * (τ * lambdaStar V) * ‖ξ‖ := by ring
      _ = _ := by rw [hτΛ]; ring
  obtain ⟨η, e1, e2, e3⟩ := update_step hV u (hn.trans (by linarith)) hτ0 hτ1 (by linarith)
  set I := -inner ℝ (grad V ξ) η with hI
  -- the step stays in the ball of radius `R`
  have hη : ‖η‖ ≤ 27 / 16 * ‖ξ‖ := by
    have c1 : I ≤ ‖grad V ξ‖ * ‖η‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖η‖ := lt_of_le_of_lt (by positivity) hlt
    have : ‖η‖ * ‖η‖ ≤ (3 / 2 * (τ * ‖grad V ξ‖)) * ‖η‖ := by
      calc ‖η‖ * ‖η‖ = ‖η‖ ^ 2 := (sq _).symm
        _ ≤ 3 / 2 * τ * (‖grad V ξ‖ * ‖η‖) := e3.trans (by gcongr)
        _ = _ := by ring
    have := le_of_mul_le_mul_right this hpos
    linarith
  have hnew : ‖ξ + η‖ ≤ R := (norm_add_le _ _).trans (by linarith)
  -- second-order upper bound
  have t1 := (abs_le.1 (objT_near hV ho (by linarith) hξR hnew)).2
  have t2 := (Lstar_rayleigh hV ho η).2
  rw [add_sub_cancel_left, hRβ] at t1
  have hG := local_domination hV ho hξR (by linarith) (by linarith)
  rw [hRβ] at hG
  have hgap := gap_nonneg ho ha
  rw [ea] at e1 e2 hG
  have hG' : gammaStar V * gap V (0, 1) a ≤ gradNormSq V a := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hgap) hG
    nlinarith [mul_pos hγ0 hR0]
  rw [e1]
  refine ⟨posDef hnew (by linarith), ?_⟩
  have e4 : gap V (0, 1) (ξ + η).param = gap V (0, 1) a + (objT V (ξ + η) - objT V ξ) := by
    rw [gap_param, gap_eq a ha]; ring
  have e5 : 1 / (8 * (lambdaStar V / gammaStar V)) = τ / 4 * gammaStar V := by
    rw [hτ]; field_simp; norm_num
  rw [e4, e5]
  have e6 : lambdaStar V * ‖η‖ ^ 2 ≤ 3 / 4 * I := by
    calc _ ≤ lambdaStar V * (3 / 2 * τ * I) := by gcongr
      _ = 3 / 2 * (τ * lambdaStar V) * I := by ring
      _ = _ := by rw [hτΛ]; ring
  have e7 : gammaStar V * ‖η‖ ^ 2 ≤ lambdaStar V * ‖η‖ ^ 2 := by gcongr; linarith
  have e8 := mul_le_mul_of_nonneg_left hG' hτ0.le
  have e9 : 0 ≤ τ * gradNormSq V a := mul_nonneg hτ0.le (gradNormSq_nonneg ha)
  linarith

omit [NeZero d] in
theorem ofParam_mat {a : Param d} (ha : a.2.PosDef) : (Tan.ofParam a).mat = a.2 - 1 :=
  Tan.mat_mk <| by
    rw [Matrix.transpose_sub, Matrix.transpose_one, show a.2ᵀ = a.2 from posDef_isSymm ha]

theorem field_zero (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) : field V 0 = 0 := by
  obtain ⟨h1, h2⟩ := optimal_stationary (normalized hV) ho
  obtain ⟨h3, h4⟩ := field_apply hV 0
  rw [param_zero] at h3 h4
  refine Tan.ext ?_ ?_
  · rw [h3, h1]; simp [act]
  · rw [h4, ← h2]; simp

omit [NeZero d] in
/-- The flow in displacement coordinates, tested against a fixed tangent vector. -/
theorem inner_flow_deriv (hV : UniformCurvature V) {a : ℝ → Param d} (hf : IsFlow V a) (e : Tan d)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => inner ℝ e (Tan.ofParam (a s)))
      (inner ℝ e (field V (Tan.ofParam (a t)))) (Set.Ici 0) t := by
  obtain ⟨h1, h2⟩ := field_apply hV (Tan.ofParam (a t))
  rw [param_ofParam (hf.posDef t ht)] at h1 h2
  rw [Tan.inner_def, h1, h2]
  have hc : ∀ i j, HasDerivWithinAt (fun s => (a s).2 i j)
      (((a t).2 - (a t).2 * meanHess V (a t) * (a t).2) i j) (Set.Ici 0) t := fun i j =>
    hasDerivWithinAt_pi.1 ((hasDerivWithinAt_pi (φ := fun s => (a s).2)).1 (hf.cov t ht) i) j
  have hm := (hasDerivWithinAt_const t (Set.Ici 0) e.vec).inner ℝ (hf.mean t ht)
  have hq : HasDerivWithinAt (fun s => (e.mat * ((a s).2 - 1)).trace)
      (e.mat * ((a t).2 - (a t).2 * meanHess V (a t) * (a t).2)).trace (Set.Ici 0) t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := e.mat)]
    exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      ((hc j i).sub_const ((1 : Mat d) j i)).const_mul (e.mat i j)
  have hs : ∀ s ∈ Set.Ici (0 : ℝ), inner ℝ e (Tan.ofParam (a s)) =
      inner ℝ e.vec (a s).1 + (e.mat * ((a s).2 - 1)).trace / 2 := fun s hs => by
    rw [Tan.inner_def, ofParam_mat (hf.posDef s hs)]; rfl
  exact ((hm.fun_add (hq.div_const 2)).congr_deriv (by simp)).congr hs (hs t ht)

end LocalConvergenceAux

open LocalConvergenceAux

/-- Proposition D.5, with one numerical constant for all dimensions and targets. The two parts are
the first assertion of Corollary 6.3 and Corollary 6.4. -/
theorem local_convergence :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) →
      (∀ a : ℝ → Param d, IsFlow V a → gap V (0, 1) (a 0) ≤ c₀ * localThreshold V →
        ∀ t, 0 ≤ t → gap V (0, 1) (a t) ≤ Real.exp (-gammaStar V * t) * gap V (0, 1) (a 0)) ∧
      ∀ (u : Update) (a : Param d), a.2.PosDef → gap V (0, 1) a ≤ c₀ * localThreshold V →
        ∀ n : ℕ, gap V (0, 1) ((exactUpdate u V (2 * lambdaStar V)⁻¹)^[n] a) ≤
          (1 - 1 / (8 * (lambdaStar V / gammaStar V))) ^ n * gap V (0, 1) a := by
  refine ⟨2⁻¹ ^ 24, by norm_num, fun d _ V hV ho => ⟨fun a ha h0 t ht => ?_, fun u a ha h n => ?_⟩⟩
  · obtain ⟨hα, hγ, -, -, -⟩ := constants hV ho
    obtain ⟨R, hR0, hR, hRβ, hδ, hδ'⟩ := radius hV ho
    have hγ0 := hα.trans_le hγ
    refine flow_decay hV (fun b hb hg => flow_rate hV ho (r := R) hR0.le (by linarith)
      (by linarith) hδ (hδ'.trans (by gcongr; linarith)) ?_ hb hg) ha h0 ht
    rw [hRβ]
    nlinarith [mul_pos hγ0 hR0]
  · obtain ⟨hα, hγ, hγ1, hΛ, -⟩ := constants hV ho
    have hγ0 := hα.trans_le hγ
    have hq : 1 / (8 * (lambdaStar V / gammaStar V)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 1 ≤ lambdaStar V / gammaStar V := by rw [le_div_iff₀ hγ0]; linarith
      linarith
    have hq0 : 0 ≤ 1 / (8 * (lambdaStar V / gammaStar V)) := by positivity
    suffices H : ((exactUpdate u V (2 * lambdaStar V)⁻¹)^[n] a).2.PosDef ∧
        gap V (0, 1) ((exactUpdate u V (2 * lambdaStar V)⁻¹)^[n] a) ≤
          (1 - 1 / (8 * (lambdaStar V / gammaStar V))) ^ n * gap V (0, 1) a from H.2
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have h1 : gap V (0, 1) ((exactUpdate u V (2 * lambdaStar V)⁻¹)^[n] a) ≤
          2⁻¹ ^ 24 * localThreshold V := (ih.2.trans (mul_le_of_le_one_left (gap_nonneg ho ha)
            (pow_le_one₀ (by linarith) (by linarith)))).trans h
      have h2 := update_contract hV ho u ih.1 h1
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ⟨h2.1, h2.2.trans (mul_le_mul_of_nonneg_left ih.2 (by linarith))⟩

/-- Proposition D.5, the sufficient condition `Δ(a₀) ≤ c₁ κ_⋆^{-5/2}`, and hence
`Δ(a₀) ≤ c₁ κ_aff⁻⁵`. -/
theorem threshold_sufficient :
    ∀ c₀ : ℝ, 0 < c₀ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ),
      UniformCurvature V → IsOptimal V (0, 1) →
      c₁ * kappaRel V 1 ^ (-(5 / 2) : ℝ) ≤ c₀ * localThreshold V ∧
        c₁ * kappaAff V ^ (-5 : ℝ) ≤ c₁ * kappaRel V 1 ^ (-(5 / 2) : ℝ) := by
  intro c₀ hc
  refine ⟨c₀ / 3, by positivity, fun d _ V hV ho => ?_⟩
  obtain ⟨hα, hγ, hγ1, hΛ, hβ⟩ := constants hV ho
  obtain ⟨-, h1, -, h2⟩ := spectral_comparison hV ho
  have h3 := (le_max_right _ _).trans (gammaStar_lower hV ho)
  rw [localThreshold]
  have hκ : kappaRel V 1 = betaRel V 1 / alphaRel V 1 := rfl
  set α := alphaRel V 1
  set β := betaRel V 1
  set γ := gammaStar V
  set K := kappaAff V
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hK : 0 < K := by linarith
  have hκ0 : 0 < kappaRel V 1 := by rw [hκ]; positivity
  constructor
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e : (kappaRel V 1 ^ (-(5 / 2) : ℝ)) ^ 2 = α ^ 5 / β ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le,
        show (-(5 / 2) * ((2 : ℕ) : ℝ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hκ0.le,
        Real.rpow_natCast, hκ, div_pow, inv_div]
    rw [div_pow, e, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : α ^ 3 ≤ γ ^ 3 := by gcongr
    calc α ^ 5 * (β ^ 2) ^ 2 = (α ^ 2 * β ^ 4) * (α ^ 3 * 1) := by ring
      _ ≤ (α ^ 2 * β ^ 4) * (γ ^ 3 * (γ * (6 * β))) := by gcongr
      _ = 6 * (α ^ 2 * β ^ 5 * γ ^ 4) := by ring
      _ ≤ 9 * (α ^ 2 * β ^ 5 * γ ^ 4) := by gcongr; norm_num
      _ = _ := by ring
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : K ^ (-5 : ℝ) = (K ^ 2) ^ (-(5 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
    rw [e]
    refine Real.rpow_le_rpow_of_nonpos hκ0 ?_ (by norm_num)
    rw [hκ, div_le_iff₀ hα]
    rw [inv_le_iff_one_le_mul₀ hK] at h1
    nlinarith

/-- Corollary 6.3, second assertion: every exponent below `2 γ_⋆` on a smaller sublevel set. -/
theorem local_flow_rate {d : ℕ} [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 2 * gammaStar V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ → Param d, IsFlow V a → gap V (0, 1) (a 0) ≤ δ →
      ∀ t, 0 ≤ t → gap V (0, 1) (a t) ≤ Real.exp (-ρ * t) * gap V (0, 1) (a 0) := by
  obtain ⟨hα, hγ, -, -, -⟩ := constants hV ho
  have c1 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 64 * betaRel V 1 * r < gammaStar V :=
    ((by fun_prop : Continuous fun r : ℝ => 64 * betaRel V 1 * r).tendsto' 0 0 (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually_lt_const (hα.trans_le hγ)
  have c2 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ρ < 2 * (gammaStar V - 64 * betaRel V 1 * r) * (1 - 2 * r) ^ 2 :=
    ((by fun_prop : Continuous fun r : ℝ =>
      2 * (gammaStar V - 64 * betaRel V 1 * r) * (1 - 2 * r) ^ 2).tendsto' 0 (2 * gammaStar V)
      (by simp) |>.mono_left nhdsWithin_le_nhds).eventually_const_lt hρ'
  obtain ⟨r, h1, h2, h3, h4⟩ := (c1.and (c2.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and self_mem_nhdsWithin))).exists
  have h4 : 0 < r := h4
  refine ⟨min (1 / 32) (alphaRel V 1 * r ^ 2 / 8), by positivity, fun a ha h0 t ht =>
    flow_decay hV (fun b hb hg => flow_rate hV ho h4.le h3 h1 (min_le_left _ _) ?_ h2.le hb hg)
      ha h0 ht⟩
  linarith [min_le_right (1 / 32) (alphaRel V 1 * r ^ 2 / 8)]

/-- No exponent larger than `2 γ_⋆` is possible, on arbitrarily small sublevel sets and with any
prefactor `C`. -/
theorem local_flow_rate_optimal {d : ℕ} [NeZero d] {V : Vec d → ℝ} (hV : UniformCurvature V)
    (ho : IsOptimal V (0, 1)) {ρ δ : ℝ} (hρ : 2 * gammaStar V < ρ) (hδ : 0 < δ) (C : ℝ) :
    ∃ a : ℝ → Param d, IsFlow V a ∧ gap V (0, 1) (a 0) ≤ δ ∧
      ∃ t, 0 ≤ t ∧ C * Real.exp (-ρ * t) * gap V (0, 1) (a 0) < gap V (0, 1) (a t) := by
  obtain ⟨hα, hγ, hγ1, -, -⟩ := constants hV ho
  have hγ0 := hα.trans_le hγ
  -- a unit eigenvector
  obtain ⟨e, he, hL⟩ : ∃ e : Tan d, ‖e‖ = 1 ∧ Lstar V e = gammaStar V • e := by
    obtain ⟨e, he⟩ := (gammaStar_isLeast hV ho).1.exists_hasEigenvector
    have h1 : Lstar V e = gammaStar V • e := he.apply_eq_smul
    exact ⟨‖e‖⁻¹ • e, norm_smul_inv_norm he.2, by rw [map_smul, h1, smul_comm]⟩
  -- the time at which the claimed estimate fails
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ |C| * Real.exp (-ρ * T) <
      alphaRel V 1 / 32 * Real.exp (-(2 * gammaStar V * T)) := by
    have h1 : 0 < ρ - 2 * gammaStar V := by linarith
    refine ⟨32 * |C| / alphaRel V 1 / (ρ - 2 * gammaStar V), by positivity, ?_⟩
    set T := 32 * |C| / alphaRel V 1 / (ρ - 2 * gammaStar V) with hT
    have h2 : (ρ - 2 * gammaStar V) * T = 32 * |C| / alphaRel V 1 := by
      rw [hT]; field_simp
    have h3 := Real.add_one_le_exp ((ρ - 2 * gammaStar V) * T)
    have h4 : |C| < alphaRel V 1 / 32 * Real.exp ((ρ - 2 * gammaStar V) * T) := by
      calc |C| = alphaRel V 1 / 32 * (32 * |C| / alphaRel V 1) := by field_simp
        _ < _ := by gcongr; linarith
    calc _ < alphaRel V 1 / 32 * Real.exp ((ρ - 2 * gammaStar V) * T) * Real.exp (-ρ * T) := by
          gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- the linearization error of the flow field
  set K := √(8 / alphaRel V 1) with hK
  have hK0 : 0 < K := by positivity
  have hK2 : K ^ 2 = 8 / alphaRel V 1 := Real.sq_sqrt (by positivity)
  set E := Real.exp (gammaStar V * T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set η := (2 * K * (T + 1) * E)⁻¹ with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨s, hs, hrem⟩ : ∃ s > 0, ∀ w : Tan d, ‖w‖ < s → ‖field V w + Lstar V w‖ ≤ η * ‖w‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 (field_hasFDerivAt hV)).def hη0
    obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨s, hs, fun w hw => ?_⟩
    simpa [field_zero hV ho] using h2 (by simpa using hw)
  -- the initial size
  have ev : ∀ {f : ℝ → ℝ} {c : ℝ}, Continuous f → f 0 < c →
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), f r < c := fun hf hc =>
    (hf.continuousAt.eventually_lt_const hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨h1, h2, h3, h4, h5⟩, hr⟩ :=
    (((ev (f := fun r => 64 * betaRel V 1 * r) (by fun_prop) (by simpa using hγ0)).and
    ((ev (f := fun r => r) (c := 1 / 4) (by fun_prop) (by norm_num)).and
    ((ev (f := fun r => r ^ 2) (by fun_prop) (by simpa using hδ)).and
    ((ev (f := fun r => r ^ 2) (c := 1 / 32) (by fun_prop) (by norm_num)).and
    (ev (f := fun r => K * r) (by fun_prop) (by simpa using hs)))))).and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
  have hpd : (r • e).param.2.PosDef := posDef hn.le (by linarith)
  obtain ⟨a, ha, ha0⟩ := exists_flow hV hpd
  have hw0 : Tan.ofParam (a 0) = r • e := by
    rw [ha0]
    refine Tan.ext rfl ?_
    rw [ofParam_mat hpd]; simp [Tan.param]
  have hg0 : gap V (0, 1) (a 0) ≤ r ^ 2 := by
    have h0 : ‖(0 : Tan d)‖ ≤ r := by simpa using hr.le
    have g1 := (abs_le.1 (objT_near hV ho h2.le h0 hn.le)).2
    rw [grad_zero hV ho, sub_zero, inner_zero_left, map_smul, hL, smul_comm, inner_smul_left,
      real_inner_self_eq_norm_sq, hn, ← gap_param, conj_trivial, ← ha0] at g1
    nlinarith [sq_nonneg r]
  refine ⟨a, ha, hg0.trans h3.le, T, hT0, ?_⟩
  -- the flow stays in the ball of radius `K r`
  have hgt : ∀ t, 0 ≤ t → gap V (0, 1) (a t) ≤ r ^ 2 := fun t ht => by
    have := flow_decay hV (ρ := 0) (δ := gap V (0, 1) (a 0))
      (fun b hb _ => by rw [zero_mul]; exact gradNormSq_nonneg hb) ha le_rfl ht
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at this
    exact this.trans hg0
  have hsq : ∀ t, 0 ≤ t → ‖Tan.ofParam (a t)‖ ^ 2 ≤ 8 / alphaRel V 1 * gap V (0, 1) (a t) :=
    fun t ht => norm_le_of_gap hV ho (ha.posDef t ht) ((hgt t ht).trans h4.le)
  have hwt : ∀ t, 0 ≤ t → ‖Tan.ofParam (a t)‖ ≤ K * r := fun t ht => by
    refine abs_le_of_sq_le_sq' ((hsq t ht).trans ?_) (by positivity) |>.2
    rw [mul_pow, hK2]
    exact mul_le_mul_of_nonneg_left (hgt t ht) (by positivity)
  -- the component along `e`
  set p : ℝ → ℝ := fun t => inner ℝ e (Tan.ofParam (a t)) with hp
  have hp0 : p 0 = r := by
    simp only [hp, hw0, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have hD : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun t => Real.exp (gammaStar V * t) * p t + E * (η * (K * r)) * t)
      (Real.exp (gammaStar V * t) *
        inner ℝ e (field V (Tan.ofParam (a t)) + Lstar V (Tan.ofParam (a t))) +
        E * (η * (K * r))) (Set.Ici 0) t := fun t ht => by
    have d1 := ((((hasDerivAt_id t).const_mul (gammaStar V)).exp.hasDerivWithinAt
      (s := Set.Ici 0)).mul (inner_flow_deriv hV ha e ht)).add
      (((hasDerivAt_id t).const_mul (E * (η * (K * r)))).hasDerivWithinAt (s := Set.Ici 0))
    refine d1.congr_deriv ?_
    have d2 : inner ℝ e (Lstar V (Tan.ofParam (a t))) = gammaStar V * p t := by
      have := Lstar_symmetric hV ho e (Tan.ofParam (a t))
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hL, inner_smul_left, conj_trivial]
    rw [inner_add_right, d2]
    simp only [id, mul_one, hp]
    ring
  have hmono : MonotoneOn (fun t => Real.exp (gammaStar V * t) * p t + E * (η * (K * r)) * t)
      (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => ((hD t ht.1).mono Set.Icc_subset_Ici_self).continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht).1).mono
        (interior_subset.trans Set.Icc_subset_Ici_self)) fun t ht => ?_
    obtain ⟨t0, t1⟩ : t ∈ Set.Icc 0 T := interior_subset ht
    have b1 := hwt t t0
    have b2 := (abs_real_inner_le_norm e
      (field V (Tan.ofParam (a t)) + Lstar V (Tan.ofParam (a t)))).trans
      (by rw [he, one_mul]; exact (hrem _ (b1.trans_lt h5)).trans (by gcongr) :
        _ ≤ η * (K * r))
    have b3 : Real.exp (gammaStar V * t) ≤ E := Real.exp_le_exp.2 (by gcongr)
    have b4 := (abs_le.1 b2).1
    have b5 : 0 ≤ η * (K * r) := by positivity
    nlinarith [Real.exp_pos (gammaStar V * t), mul_le_mul_of_nonneg_left b4
      (Real.exp_pos (gammaStar V * t)).le, mul_le_mul_of_nonneg_right b3 b5]
  have hpT : r / 2 ≤ E * p T := by
    have m1 := hmono (Set.left_mem_Icc.2 hT0) (Set.right_mem_Icc.2 hT0) hT0
    simp only [mul_zero, Real.exp_zero, one_mul, add_zero, hp0] at m1
    have m2 : E * (η * (K * r)) * T = r / 2 * (T / (T + 1)) := by rw [hη]; field_simp
    have m3 : T / (T + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [m2] at m1
    nlinarith
  -- comparison of the gaps
  have hwT : p T ≤ ‖Tan.ofParam (a T)‖ := by
    have := real_inner_le_norm e (Tan.ofParam (a T))
    rwa [he, one_mul] at this
  have hE2 : Real.exp (-(2 * gammaStar V * T)) * E ^ 2 = 1 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 2
    push_cast; ring
  have hlow : alphaRel V 1 / 32 * Real.exp (-(2 * gammaStar V * T)) * r ^ 2 ≤
      gap V (0, 1) (a T) := by
    have l1 : (r / 2) ^ 2 ≤ E ^ 2 * ‖Tan.ofParam (a T)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hpT.trans (by gcongr)) 2
    have l2 : alphaRel V 1 / 8 * ‖Tan.ofParam (a T)‖ ^ 2 ≤ gap V (0, 1) (a T) := by
      calc _ ≤ alphaRel V 1 / 8 * (8 / alphaRel V 1 * gap V (0, 1) (a T)) := by
            gcongr; exact hsq T hT0
        _ = _ := by field_simp
    calc _ = alphaRel V 1 / 8 * (Real.exp (-(2 * gammaStar V * T)) * (r / 2) ^ 2) := by ring
      _ ≤ alphaRel V 1 / 8 * (Real.exp (-(2 * gammaStar V * T)) *
          (E ^ 2 * ‖Tan.ofParam (a T)‖ ^ 2)) := by gcongr
      _ = alphaRel V 1 / 8 * ‖Tan.ofParam (a T)‖ ^ 2 := by rw [← mul_assoc (Real.exp _), hE2, one_mul]
      _ ≤ _ := l2
  calc C * Real.exp (-ρ * T) * gap V (0, 1) (a 0)
      ≤ |C| * Real.exp (-ρ * T) * r ^ 2 := by
        have := gap_nonneg ho (ha.posDef 0 le_rfl)
        gcongr
        exact le_abs_self C
    _ < alphaRel V 1 / 32 * Real.exp (-(2 * gammaStar V * T)) * r ^ 2 := by gcongr
    _ ≤ _ := hlow

end FisherRaoGVI
