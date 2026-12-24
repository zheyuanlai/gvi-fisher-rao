module

public import FisherRaoGVI.Main
public import FisherRaoGVI.LocalConvergence
public import FisherRaoGVI.LocalDeficit
public import FisherRaoGVI.RemarkSupplement
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

/-! # Section 6 and Appendix D: local expansions, invariance of the sublevel set and optimality of the
local rates

As everywhere in Section 6, coordinates are `C⋆`-normalized, `a⋆ = (0, I)`, and `ξ.param = a⋆ + ξ`. -/

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ} [NeZero d] {V : Vec d → ℝ}

namespace LocalComplementsAux

open LocalConvergenceAux

omit [NeZero d] in
theorem ofParam_param {ξ : Tan d} (h : ξ.param.2.PosDef) : Tan.ofParam ξ.param = ξ :=
  Tan.ext rfl (by rw [ofParam_mat h]; simp [Tan.param])

omit [NeZero d] in
theorem norm_small {r : ℝ} (hr : 0 < r) : ∀ᶠ ξ : Tan d in 𝓝 0, ‖ξ‖ < r := by
  filter_upwards [Metric.ball_mem_nhds (0 : Tan d) hr] with ξ hξ using mem_ball_zero_iff.1 hξ

omit [NeZero d] in
/-- A cubic remainder is `o(‖ξ‖²)`. -/
theorem isLittleO_of_cubic {f : Tan d → ℝ} {K r : ℝ} (hr : 0 < r)
    (h : ∀ ξ : Tan d, ‖ξ‖ ≤ r → |f ξ| ≤ K * ‖ξ‖ * ‖ξ‖ ^ 2) :
    f =o[𝓝 0] fun ξ => ‖ξ‖ ^ 2 := by
  have h1 : f =O[𝓝 0] fun ξ : Tan d => ‖ξ‖ * ‖ξ‖ ^ 2 := by
    refine IsBigO.of_bound K ((norm_small hr).mono fun ξ hξ => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact h ξ hξ.le
  refine h1.trans_isLittleO ?_
  have h2 : (fun ξ : Tan d => ‖ξ‖) =o[𝓝 0] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (continuous_norm (E := Tan d)).tendsto 0)
  simpa using h2.mul_isBigO (isBigO_refl (fun ξ : Tan d => ‖ξ‖ ^ 2) (𝓝 0))

theorem betaRel_pos (hV : UniformCurvature V) : 0 < betaRel V 1 :=
  (LocalConvergenceAux.normalized hV).pos.trans_le (LocalConvergenceAux.normalized hV).le

omit [NeZero d] in
theorem iterate_posDef (hV : UniformCurvature V) (u : Update) {τ : ℝ} (hτ : 0 < τ) {a : Param d}
    (ha : a.2.PosDef) (n : ℕ) : ((exactUpdate u V τ)^[n] a).2.PosDef := by
  have h1 : IsUnit (1 : Mat d).det := by simp
  cases u
  · exact (riemUpdate_iterate_pull (b := 0) h1 hV ha τ n).1
  · exact (bregUpdate_iterate_pull (b := 0) h1 hV ha hτ n).1

omit [NeZero d] in
theorem updateMap_iterate (hV : UniformCurvature V) (u : Update) {τ : ℝ} (hτ : 0 < τ) {ξ : Tan d}
    (hξ : ξ.param.2.PosDef) (n : ℕ) :
    (updateMap u V τ)^[n] ξ = Tan.ofParam ((exactUpdate u V τ)^[n] ξ.param) := by
  induction n with
  | zero => exact (ofParam_param hξ).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, updateMap,
      param_ofParam (iterate_posDef hV u hτ hξ n)]

omit [NeZero d] in
theorem ray_tendsto (ξ : Tan d) : Tendsto (fun ε : ℝ => ε • ξ) (𝓝[>] 0) (𝓝 0) :=
  ((by fun_prop : Continuous fun ε : ℝ => ε • ξ).tendsto' 0 0 (zero_smul _ _)).mono_left
    nhdsWithin_le_nhds

omit [NeZero d] in
/-- First-order expansion along a ray. -/
theorem ray_expansion {f : Tan d → Tan d} {f' : Tan d →L[ℝ] Tan d} (h : HasFDerivAt f f' 0)
    (h0 : f 0 = 0) (ξ : Tan d) :
    (fun ε : ℝ => f (ε • ξ) - ε • f' ξ) =o[𝓝[>] 0] fun ε => ε := by
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h).comp_tendsto (ray_tendsto ξ)
  simp only [Function.comp_def, zero_add, h0, sub_zero, map_smul] at h1
  refine h1.trans_isBigO (IsBigO.of_bound ‖ξ‖ (Eventually.of_forall fun ε => ?_))
  rw [norm_smul, mul_comm]

omit [NeZero d] in
theorem ray_limit {w : ℝ → Tan d} {v : Tan d}
    (h : (fun ε : ℝ => w ε - ε • v) =o[𝓝[>] 0] fun ε => ε) :
    Tendsto (fun ε : ℝ => ε⁻¹ • w ε) (𝓝[>] 0) (𝓝 v) := by
  have h1 := h.tendsto_inv_smul_nhds_zero.add_const v
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [smul_sub, inv_smul_smul₀ (ne_of_gt hε), sub_add_cancel]

omit [NeZero d] in
theorem param_posDef_near (ξ : Tan d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε • ξ).param.2.PosDef :=
  (ray_tendsto ξ).eventually LinearizedUpdatesAux.posDef_near

omit [NeZero d] in
theorem linUpdate_pow (u : Update) (τ : ℝ) (n : ℕ) (ξ : Tan d) :
    ((LinearMap.toContinuousLinearMap (LinearMap.id - τ • updateGen u V τ)) ^ n) ξ =
      (linUpdate u V τ ^ n) ξ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]; rfl

omit [NeZero d] in
theorem eigen_pow {J : Tan d →ₗ[ℝ] Tan d} {c : ℝ} {v : Tan d} (h : J v = c • v) (n : ℕ) :
    (J ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

/-- The flow stays within a fixed multiple of its initial distance to `a⋆`. -/
theorem flow_bound (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ a : ℝ → Param d, IsFlow V a → ‖Tan.ofParam (a 0)‖ ≤ r →
      ∀ t, 0 ≤ t → ‖Tan.ofParam (a t)‖ ≤ K * ‖Tan.ofParam (a 0)‖ := by
  have hα := (constants hV ho).1
  have hβ := betaRel_pos hV
  set B := ‖Lstar V‖ / 2 + 8 * betaRel V 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨√(8 / alphaRel V 1 * B), min (1 / 4) √(1 / 32 / B), by positivity, by positivity,
    fun a ha h0 t ht => ?_⟩
  have hp := ha.posDef 0 le_rfl
  have g1 : gap V (0, 1) (a 0) ≤ B * ‖Tan.ofParam (a 0)‖ ^ 2 := by
    have h1 := (abs_le.1 (objT_near hV ho (h0.trans (min_le_left _ _)) (x := 0)
      (y := Tan.ofParam (a 0)) (by simp) le_rfl)).2
    rw [grad_zero hV ho, sub_zero, inner_zero_left, sub_zero, ← gap_eq _ hp] at h1
    have h2 := real_inner_le_norm (Lstar V (Tan.ofParam (a 0))) (Tan.ofParam (a 0))
    have h3 := mul_le_mul_of_nonneg_right ((Lstar V).le_opNorm (Tan.ofParam (a 0)))
      (norm_nonneg (Tan.ofParam (a 0)))
    have h4 := mul_le_mul_of_nonneg_left (h0.trans (min_le_left _ _))
      (mul_nonneg hβ.le (sq_nonneg ‖Tan.ofParam (a 0)‖))
    rw [hB]; nlinarith
  have g2 : gap V (0, 1) (a t) ≤ gap V (0, 1) (a 0) := by
    simpa using flow_decay hV (ρ := 0) (δ := gap V (0, 1) (a 0))
      (fun b hb _ => by rw [zero_mul]; exact gradNormSq_nonneg hb) ha le_rfl ht
  have g3 : B * ‖Tan.ofParam (a 0)‖ ^ 2 ≤ 1 / 32 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (h0.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hB0] at this
    linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  exact (norm_le_of_gap hV ho (ha.posDef t ht) ((g2.trans g1).trans g3)).trans
    (mul_le_mul_of_nonneg_left (g2.trans g1) (by positivity))

omit [NeZero d] in
/-- The flow in displacement coordinates solves `ξ' = ℱ(a⋆ + ξ)`. -/
theorem flow_deriv {a : ℝ → Param d} (ha : IsFlow V a) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => Tan.ofParam (a s)) (field V (Tan.ofParam (a t)))
      (Set.Ici 0) t := by
  have h := RemarkSupplementAux.hasDerivWithinAt_ofParam (ha.mean t ht) (ha.cov t ht)
  rwa [field, param_ofParam (ha.posDef t ht)]

/-- The flow is within `o(‖ξ₀‖)` of the solution of the linearized flow with the same start. -/
theorem flow_linear_near (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {t η : ℝ}
    (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ → Param d) (v : ℝ → Tan d), IsFlow V a →
      (∀ s, 0 ≤ s → HasDerivWithinAt v (-Lstar V (v s)) (Set.Ici 0) s) →
      Tan.ofParam (a 0) = v 0 → ‖v 0‖ ≤ r → ‖Tan.ofParam (a t) - v t‖ ≤ η * ‖v 0‖ := by
  obtain ⟨K, r₀, hK, hr₀, H⟩ := flow_bound hV ho
  set k := ‖Lstar V‖ + 1 with hk
  have hk0 : 0 < k := by positivity
  have hk1 : 1 ≤ k := by rw [hk]; linarith [norm_nonneg (Lstar V)]
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ * K * Real.exp (k * t) = η :=
    ⟨η / (K * Real.exp (k * t)), by positivity, by field_simp⟩
  obtain ⟨s, hs, hrem⟩ : ∃ s > 0, ∀ w : Tan d, ‖w‖ < s → ‖field V w + Lstar V w‖ ≤ θ * ‖w‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 (field_hasFDerivAt hV)).def hθ0
    obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨s, hs, fun w hw => ?_⟩
    simpa [LocalConvergenceAux.field_zero hV ho] using h2 (by simpa using hw)
  refine ⟨min r₀ (s / (2 * K)), by positivity, fun a v ha hv h0 hr => ?_⟩
  have hw : ∀ x, 0 ≤ x → ‖Tan.ofParam (a x)‖ ≤ K * ‖v 0‖ := fun x hx => by
    simpa only [h0] using H a ha (by rw [h0]; exact hr.trans (min_le_left _ _)) x hx
  have hsm : K * ‖v 0‖ < s := by
    have := mul_le_mul_of_nonneg_left (hr.trans (min_le_right _ _)) hK.le
    rw [show K * (s / (2 * K)) = s / 2 by field_simp] at this
    linarith
  have hD : ∀ x, 0 ≤ x → HasDerivWithinAt (fun s => Tan.ofParam (a s) - v s)
      (field V (Tan.ofParam (a x)) - -Lstar V (v x)) (Set.Ici 0) x := fun x hx =>
    (flow_deriv ha hx).fun_sub (hv x hx)
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t) (δ := 0) (K := k)
    (ε := θ * (K * ‖v 0‖))
    (fun x hx => ((hD x hx.1).mono Set.Icc_subset_Ici_self).continuousWithinAt)
    (fun x hx => (hD x hx.1).mono (Set.Ici_subset_Ici.2 hx.1)) (by simp [h0]) (fun x hx => ?_)
    t (Set.right_mem_Icc.2 ht)
  · refine key.trans ?_
    rw [gronwallBound_of_K_ne_0 hk0.ne', ← hθ]
    simp only [zero_mul, zero_add, sub_zero]
    have h1 : θ * (K * ‖v 0‖) / k ≤ θ * (K * ‖v 0‖) := div_le_self (by positivity) hk1
    have h2 : 0 ≤ Real.exp (k * t) - 1 := by
      have := Real.add_one_le_exp (k * t)
      linarith [mul_nonneg hk0.le ht]
    calc _ ≤ θ * (K * ‖v 0‖) * (Real.exp (k * t) - 1) := by gcongr
      _ ≤ θ * (K * ‖v 0‖) * Real.exp (k * t) := by gcongr; linarith
      _ = _ := by ring
  · have e : field V (Tan.ofParam (a x)) - -Lstar V (v x) =
        (field V (Tan.ofParam (a x)) + Lstar V (Tan.ofParam (a x)))
          - Lstar V (Tan.ofParam (a x) - v x) := by rw [map_sub]; abel
    rw [e]
    have b1 := hw x hx.1
    have b2 := (hrem _ (b1.trans_lt hsm)).trans (mul_le_mul_of_nonneg_left b1 hθ0.le)
    have b3 := (Lstar V).le_opNorm (Tan.ofParam (a x) - v x)
    have b4 := norm_nonneg (Tan.ofParam (a x) - v x)
    refine (norm_sub_le _ _).trans ?_
    rw [hk]; linarith

/-- The spectral radius is attained. -/
theorem specRad_mem (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {τ : ℝ}
    (hτ : 0 < τ) : ∃ c, Module.End.HasEigenvalue (linUpdate u V τ) c ∧
      specRad (linUpdate u V τ) = |c| := by
  obtain ⟨-, ⟨c₀, hc₀, -⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho u hτ
  refine Set.Nonempty.csSup_mem (s := {r | ∃ c, Module.End.HasEigenvalue (linUpdate u V τ) c ∧
    r = |c|}) ⟨_, _, LocalDeficitAux.sub_eigen hc₀, rfl⟩ ?_
  refine ((Module.End.finite_hasEigenvalue (linUpdate u V τ)).image fun c => |c|).subset ?_
  rintro r ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

end LocalComplementsAux

open LocalComplementsAux LocalConvergenceAux

/-! ## Expansions at the optimizer -/

/-- Proof of Corollary 6.3: `Δ(a⋆ + ξ) = ½ ⟨ℒ_⋆ ξ, ξ⟩_⋆ + o(‖ξ‖_⋆²)`. -/
theorem gap_expansion (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (fun ξ : Tan d => gap V (0, 1) ξ.param - 1 / 2 * inner ℝ (Lstar V ξ) ξ)
      =o[𝓝 0] fun ξ => ‖ξ‖ ^ 2 := by
  refine isLittleO_of_cubic (K := 32 * betaRel V 1) (by norm_num : (0 : ℝ) < 1 / 4) fun ξ hξ => ?_
  have h := objT_near hV ho hξ (x := 0) (y := ξ) (by simp) le_rfl
  rw [grad_zero hV ho, sub_zero, inner_zero_left, sub_zero, ← gap_param] at h
  rw [one_div_mul_eq_div]
  exact h.trans_eq (by ring)

/-- Proof of Corollary 6.3: `‖grad ℰ(a⋆ + ξ)‖²_{a⋆ + ξ} = ‖ℒ_⋆ ξ‖_⋆² + o(‖ξ‖_⋆²)`. -/
theorem gradNormSq_expansion (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (fun ξ : Tan d => gradNormSq V ξ.param - ‖Lstar V ξ‖ ^ 2) =o[𝓝 0] fun ξ => ‖ξ‖ ^ 2 := by
  have hβ := betaRel_pos hV
  set M := ‖Lstar V‖
  have hM : 0 ≤ M := norm_nonneg _
  refine isLittleO_of_cubic (K := 5 * (M + 16 * betaRel V 1) ^ 2
    + 64 * betaRel V 1 * (2 * M + 16 * betaRel V 1)) (by norm_num : (0 : ℝ) < 1 / 4) fun ξ hξ => ?_
  have h1 := grad_near hV ho hξ (x := 0) (y := ξ) (by simp) le_rfl
  rw [grad_zero hV ho, sub_zero, sub_zero] at h1
  obtain ⟨h2, h3⟩ := gradNormSq_near hV (ξ := ξ) le_rfl hξ
  have h4 : ‖Lstar V ξ‖ ≤ M * ‖ξ‖ := (Lstar V).le_opNorm ξ
  have h5 := abs_norm_sub_norm_le (grad V ξ) (Lstar V ξ)
  have r0 := norm_nonneg ξ
  have g0 := norm_nonneg (grad V ξ)
  have l0 := norm_nonneg (Lstar V ξ)
  set r := ‖ξ‖
  set g := ‖grad V ξ‖
  set l := ‖Lstar V ξ‖
  set b := betaRel V 1
  have h6 := h5.trans h1
  have h7 : g ≤ (M + 16 * b) * r := by
    have : 64 * b * r * r ≤ 16 * b * r := by nlinarith [mul_nonneg hβ.le r0]
    linarith [(abs_le.1 h6).2]
  have h8 : g ^ 2 ≤ (M + 16 * b) ^ 2 * r ^ 2 := by rw [← mul_pow]; gcongr
  have h9 : |gradNormSq V ξ.param - g ^ 2| ≤ 5 * r * g ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg r0 (sq_nonneg g), mul_nonneg (mul_nonneg r0 (sq_nonneg g))
      (sub_nonneg.2 hξ), mul_nonneg (mul_nonneg r0 r0) (sq_nonneg g)]
  have h10 : |g ^ 2 - l ^ 2| ≤ 64 * b * r * r * ((2 * M + 16 * b) * r) := by
    rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ g + l)]
    gcongr
    linarith
  calc |gradNormSq V ξ.param - l ^ 2| ≤ |gradNormSq V ξ.param - g ^ 2| + |g ^ 2 - l ^ 2| :=
        abs_sub_le _ _ _
    _ ≤ 5 * r * ((M + 16 * b) ^ 2 * r ^ 2) + 64 * b * r * r * ((2 * M + 16 * b) * r) :=
        add_le_add (h9.trans (by gcongr)) h10
    _ = _ := by ring

/-- Self-adjointness of `ℒ_⋆` gives `‖ℒ_⋆ ξ‖_⋆² ≥ γ_⋆ ⟨ℒ_⋆ ξ, ξ⟩_⋆`. -/
theorem Lstar_norm_sq_ge (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    gammaStar V * inner ℝ (Lstar V ξ) ξ ≤ ‖Lstar V ξ‖ ^ 2 := by
  have h1 := (Lstar_rayleigh hV ho ξ).1
  have h2 := real_inner_le_norm (Lstar V ξ) ξ
  have h3 := (gammaStar_le_one hV ho).1
  rcases (norm_nonneg ξ).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at h2
    nlinarith [sq_nonneg ‖Lstar V ξ‖]
  · have h4 : gammaStar V * ‖ξ‖ ≤ ‖Lstar V ξ‖ := le_of_mul_le_mul_right (by nlinarith) h0
    nlinarith [mul_le_mul_of_nonneg_left h2 h3.le,
      mul_le_mul_of_nonneg_right h4 (norm_nonneg (Lstar V ξ))]

/-- Proof of Corollary 6.3: for every `ρ < 2 γ_⋆`, `‖grad ℰ(a)‖²_a ≥ ρ Δ(a)` near `a⋆`. -/
theorem gradient_domination_near (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ρ : ℝ}
    (hρ : ρ < 2 * gammaStar V) :
    ∀ᶠ ξ : Tan d in 𝓝 0, ρ * gap V (0, 1) ξ.param ≤ gradNormSq V ξ.param := by
  have hγ := (gammaStar_le_one hV ho).1
  have c1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 64 * betaRel V 1 * r < gammaStar V :=
    ((by fun_prop : Continuous fun r : ℝ => 64 * betaRel V 1 * r).tendsto' 0 0 (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually_lt_const hγ
  have c2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ρ < 2 * (gammaStar V - 64 * betaRel V 1 * r) * (1 - 2 * r) ^ 2 :=
    ((by fun_prop : Continuous fun r : ℝ =>
      2 * (gammaStar V - 64 * betaRel V 1 * r) * (1 - 2 * r) ^ 2).tendsto' 0 (2 * gammaStar V)
      (by simp) |>.mono_left nhdsWithin_le_nhds).eventually_const_lt hρ
  obtain ⟨r, h1, h2, h3, h4⟩ := (c1.and (c2.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and self_mem_nhdsWithin))).exists
  filter_upwards [norm_small (d := d) h4] with ξ hξ
  exact (mul_le_mul_of_nonneg_right h2.le (gap_nonneg ho (posDef hξ.le (by linarith)))).trans
    (local_domination hV ho hξ.le h3 h1)

/-! ## The sublevel set (6.6) -/

/-- Section 6.2: with one numerical constant `c₀`, the sublevel set `{Δ ≤ δ_q}`,
`δ_q = c₀ α_⋆ γ_⋆² / β_⋆²`, is forward invariant under the flow and under both updates with
`Δt = (2 Λ_⋆)⁻¹`, and the rates of Corollaries 6.3 and 6.4 hold on it. -/
theorem sublevel_invariant :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (d : ℕ) [NeZero d] (V : Vec d → ℝ), UniformCurvature V →
      IsOptimal V (0, 1) →
      (∀ a : ℝ → Param d, IsFlow V a → gap V (0, 1) (a 0) ≤ c₀ * localThreshold V →
        ∀ t, 0 ≤ t → gap V (0, 1) (a t) ≤ c₀ * localThreshold V ∧
          gap V (0, 1) (a t) ≤ Real.exp (-gammaStar V * t) * gap V (0, 1) (a 0)) ∧
      ∀ u : Update,
        Set.MapsTo (exactUpdate u V (2 * lambdaStar V)⁻¹)
          {a | a.2.PosDef ∧ gap V (0, 1) a ≤ c₀ * localThreshold V}
          {a | a.2.PosDef ∧ gap V (0, 1) a ≤ c₀ * localThreshold V} ∧
        ∀ a : Param d, a.2.PosDef → gap V (0, 1) a ≤ c₀ * localThreshold V →
          ∀ n : ℕ, gap V (0, 1) ((exactUpdate u V (2 * lambdaStar V)⁻¹)^[n] a) ≤
            (1 - 1 / (8 * (lambdaStar V / gammaStar V))) ^ n * gap V (0, 1) a := by
  obtain ⟨c₀, hc₀, H⟩ := local_convergence
  refine ⟨c₀, hc₀, fun d _ V hV ho => ⟨fun a ha h0 t ht => ?_, fun u => ⟨fun a ha => ?_, (H d V hV ho).2 u⟩⟩⟩
  · have h1 := (H d V hV ho).1 a ha h0 t ht
    refine ⟨(h1.trans (mul_le_of_le_one_left (gap_nonneg ho (ha.posDef 0 le_rfl)) ?_)).trans h0, h1⟩
    have := (gammaStar_le_one hV ho).1
    exact Real.exp_le_one_iff.2 (by nlinarith)
  · obtain ⟨hγ, -, hΛ⟩ := gammaStar_le_one hV ho
    have h1 := (H d V hV ho).2 u a ha.1 ha.2 1
    rw [pow_one, Function.iterate_one] at h1
    refine ⟨iterate_posDef hV u (τ := (2 * lambdaStar V)⁻¹) (by positivity) ha.1 1,
      (h1.trans (mul_le_of_le_one_left (gap_nonneg ho ha.1) ?_)).trans ha.2⟩
    have : 0 ≤ 1 / (8 * (lambdaStar V / gammaStar V)) := by positivity
    linarith

/-! ## Comparison of the local and global steps -/

/-- Section 6.2: the local step `(2 Λ_⋆)⁻¹` is no smaller than the global step `(2 κ_aff)⁻¹`. -/
theorem local_step_ge (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    (2 * kappaAff V)⁻¹ ≤ (2 * lambdaStar V)⁻¹ := by
  obtain ⟨-, -, h1, h2⟩ := spectral_comparison hV ho
  have := (gammaStar_le_one hV ho).2.2
  gcongr
  exact h1.trans h2

/-! ## Optimality of the exponent `2 γ_⋆` -/

namespace LocalComplementsAux

/-- The gap along a curve `a⋆ + ε v + o(ε)`. -/
theorem gap_ray (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {w : ℝ → Tan d} {v : Tan d}
    (h : (fun ε : ℝ => w ε - ε • v) =o[𝓝[>] 0] fun ε => ε) :
    Tendsto (fun ε => gap V (0, 1) (w ε).param / ε ^ 2) (𝓝[>] 0)
      (𝓝 (1 / 2 * inner ℝ (Lstar V v) v)) := by
  have h1 := ray_limit h
  have hO : w =O[𝓝[>] 0] fun ε => ε := by
    have := h.isBigO.add (IsBigO.of_bound ‖v‖ (Eventually.of_forall fun ε => by
      rw [norm_smul, mul_comm]) : (fun ε : ℝ => ε • v) =O[𝓝[>] 0] fun ε => ε)
    simpa using this
  have h0 : Tendsto w (𝓝[>] 0) (𝓝 0) :=
    hO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h2 := (((gap_expansion hV ho).comp_tendsto h0).trans_isBigO
    (hO.norm_left.pow 2)).tendsto_div_nhds_zero
  have h3 : Tendsto (fun ε : ℝ => 1 / 2 * inner ℝ (Lstar V (ε⁻¹ • w ε)) (ε⁻¹ • w ε)) (𝓝[>] 0)
      (𝓝 (1 / 2 * inner ℝ (Lstar V v) v)) :=
    ((by fun_prop : Continuous fun x : Tan d => 1 / 2 * inner ℝ (Lstar V x) x).tendsto v).comp h1
  have h4 := h2.add h3
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  field_simp
  ring

end LocalComplementsAux

/-- Appendix D.4: the flow is differentiable with respect to its initial condition at `a⋆`, with
derivative the linearized flow `e^{-t ℒ_⋆}`. -/
theorem flow_hasFDerivAt (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    {a : Tan d → ℝ → Param d} (ha : ∀ᶠ ζ in 𝓝 0, IsFlow V (a ζ) ∧ a ζ 0 = ζ.param) {t : ℝ}
    (ht : 0 ≤ t) :
    HasFDerivAt (fun ζ => Tan.ofParam (a ζ t)) (NormedSpace.exp (t • (-Lstar V))) 0 := by
  have hv : ∀ ζ : Tan d, ∀ s, 0 ≤ s → HasDerivWithinAt
      (fun s : ℝ => NormedSpace.exp (s • (-Lstar V)) ζ)
      (-Lstar V (NormedSpace.exp (s • (-Lstar V)) ζ)) (Set.Ici 0) s := fun ζ s _ =>
    ((ContinuousLinearMap.apply ℝ (Tan d) ζ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Lstar V) s)).hasDerivWithinAt
  have hs : ∀ᶠ ζ : Tan d in 𝓝 0, IsFlow V (a ζ) ∧ Tan.ofParam (a ζ 0) = ζ := by
    filter_upwards [ha, LinearizedUpdatesAux.posDef_near] with ζ h1 h2
    exact ⟨h1.1, by rw [h1.2, ofParam_param h2]⟩
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ ζ : Tan d in 𝓝 0,
      ‖Tan.ofParam (a ζ t) - NormedSpace.exp (t • (-Lstar V)) ζ‖ ≤ η * ‖ζ‖ := fun η hη => by
    obtain ⟨r, hr, H⟩ := flow_linear_near hV ho ht hη
    filter_upwards [hs, norm_small hr] with ζ h1 h2
    simpa using H (a ζ) _ h1.1 (hv ζ) (by simpa using h1.2) (by simpa using h2.le)
  have h0 : Tan.ofParam (a 0 t) = 0 := by
    simpa using (key 1 one_pos).self_of_nhds
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro η hη
  simpa [h0] using key η hη

/-- Appendix D.4: started at `a₀ = a⋆ + ε ξ` with `ξ` a unit eigenvector for `γ_⋆`, the flow satisfies
`a_t - a⋆ = ε e^{-γ_⋆ t} ξ + o(ε)` for each fixed `t ≥ 0`. -/
theorem flow_expansion (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : Tan d}
    (hξ : ‖ξ‖ = 1) (hL : Lstar V ξ = gammaStar V • ξ) {a : ℝ → ℝ → Param d}
    (ha : ∀ᶠ ε in 𝓝[>] 0, IsFlow V (a ε) ∧ a ε 0 = (ε • ξ).param) {t : ℝ} (ht : 0 ≤ t) :
    (fun ε => Tan.ofParam (a ε t) - (ε * Real.exp (-gammaStar V * t)) • ξ) =o[𝓝[>] 0]
      fun ε => ε := by
  rw [isLittleO_iff]
  intro η hη
  obtain ⟨r, hr, H⟩ := flow_linear_near hV ho ht hη
  have hr' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ r :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr)
  filter_upwards [ha, hr', param_posDef_near ξ, self_mem_nhdsWithin] with ε h1 h2 h3 (h4 : 0 < ε)
  have hv : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (ε * Real.exp (-gammaStar V * s)) • ξ)
      (-Lstar V ((ε * Real.exp (-gammaStar V * s)) • ξ)) (Set.Ici 0) s := fun s _ => by
    have := ((((hasDerivAt_id s).const_mul (-gammaStar V)).exp.const_mul ε).smul_const ξ)
    refine this.hasDerivWithinAt.congr_deriv ?_
    rw [map_smul, hL, smul_smul, ← neg_smul]
    simp only [id]
    congr 1; ring
  have hn : ‖ε • ξ‖ = ε := by rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg h4.le]
  have := H (a ε) _ h1.1 hv (by rw [h1.2, ofParam_param h3]; simp) (by simpa [hn] using h2)
  simpa [hn, abs_of_pos h4] using this

/-- Appendix D.4: `lim_{ε ↓ 0} Δ(a_t) / Δ(a₀) = e^{-2 γ_⋆ t}`. With `local_flow_rate_optimal`, no uniform
local decay estimate has an exponent larger than `2 γ_⋆`. -/
theorem flow_gap_ratio (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : Tan d}
    (hξ : ‖ξ‖ = 1) (hL : Lstar V ξ = gammaStar V • ξ) {a : ℝ → ℝ → Param d}
    (ha : ∀ᶠ ε in 𝓝[>] 0, IsFlow V (a ε) ∧ a ε 0 = (ε • ξ).param) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε => gap V (0, 1) (a ε t) / gap V (0, 1) (a ε 0)) (𝓝[>] 0)
      (𝓝 (Real.exp (-2 * gammaStar V * t))) := by
  have hγ := (gammaStar_le_one hV ho).1
  have hq : inner ℝ (Lstar V ξ) ξ = gammaStar V := by
    rw [hL, inner_smul_left, real_inner_self_eq_norm_sq, hξ]; simp
  have h1 := gap_ray hV ho (v := Real.exp (-gammaStar V * t) • ξ)
    (by simpa only [smul_smul] using flow_expansion hV ho hξ hL ha ht)
  have h2 := gap_ray hV ho (w := fun ε => ε • ξ) (v := ξ) (by simp)
  rw [map_smul, inner_smul_left, inner_smul_right, hq, conj_trivial] at h1
  rw [hq] at h2
  have h3 := h1.div h2 (by positivity)
  have e : 1 / 2 * (Real.exp (-gammaStar V * t) * (Real.exp (-gammaStar V * t) * gammaStar V)) /
      (1 / 2 * gammaStar V) = Real.exp (-2 * gammaStar V * t) := by
    rw [show -2 * gammaStar V * t = -gammaStar V * t + -gammaStar V * t by ring, Real.exp_add]
    field_simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [ha, self_mem_nhdsWithin] with ε h4 (h5 : 0 < ε)
  rw [Pi.div_apply, param_ofParam (h4.1.posDef t ht), h4.2, div_div_div_cancel_right₀ (by positivity)]

/-! ## Optimality of the local contraction factor of the updates -/

omit [NeZero d] in
/-- Proof of Corollary 6.6: for each fixed `n`, `Φⁿ(a⋆ + ε ξ) - a⋆ = ε Jⁿ ξ + o(ε)` as `ε ↓ 0`, for
both updates and every step. The iterates stay in `𝒜`, where `Tan.ofParam a = a - a⋆`. -/
theorem iterate_expansion (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {τ : ℝ}
    (hτ : 0 < τ) (n : ℕ) (ξ : Tan d) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ((exactUpdate u V τ)^[n] (ε • ξ).param).2.PosDef) ∧
    (fun ε : ℝ => Tan.ofParam ((exactUpdate u V τ)^[n] (ε • ξ).param)
      - ε • (linUpdate u V τ ^ n) ξ) =o[𝓝[>] 0] fun ε => ε := by
  refine ⟨(param_posDef_near ξ).mono fun ε hε => iterate_posDef hV u hτ hε n, ?_⟩
  obtain ⟨h0, h1⟩ := updateMap_hasFDerivAt hV ho hτ u
  have h2 := ray_expansion (h1.iterate h0 n) (Function.iterate_fixed h0 n) ξ
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [param_posDef_near ξ] with ε hε
  rw [updateMap_iterate hV u hτ hε, linUpdate_pow]

/-- Proof of Corollary 6.6: no uniform local contraction factor of `Φⁿ` at the step `Δt` is better than
`spr(J)ⁿ`, in the norm of the linearized update. -/
theorem local_factor_ge (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {τ : ℝ}
    (hτ : 0 < τ) (n : ℕ) {q : ℝ}
    (h : ∀ᶠ ξ : Tan d in 𝓝 0, updateNorm u τ (Tan.ofParam ((exactUpdate u V τ)^[n] ξ.param)) ≤
      q * updateNorm u τ ξ) : specRad (linUpdate u V τ) ^ n ≤ q := by
  obtain ⟨S, -, hS, -⟩ := LocalDeficitAux.exists_isometry hV ho u hτ
  obtain ⟨c, hc, hs⟩ := specRad_mem hV ho u hτ
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hSc : Continuous fun x : Tan d => ‖S x‖ :=
    (LinearMap.continuous_of_finiteDimensional (S : Tan d →ₗ[ℝ] Tan d)).norm
  have h1 := (hSc.tendsto _).comp (ray_limit (iterate_expansion hV ho u hτ n v).2)
  rw [eigen_pow hv.apply_eq_smul, map_smul, norm_smul, norm_pow, Real.norm_eq_abs, ← hs] at h1
  have h2 : 0 < ‖S v‖ := norm_pos_iff.2 (S.map_ne_zero_iff.2 hv.2)
  refine le_of_mul_le_mul_right (le_of_tendsto h1 ?_) h2
  filter_upwards [(ray_tendsto v).eventually h, self_mem_nhdsWithin] with ε hε (h0 : 0 < ε)
  rw [hS, hS, map_smul, norm_smul, Real.norm_of_nonneg h0.le] at hε
  rw [Function.comp_apply, map_smul, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
    inv_mul_le_iff₀ h0]
  linarith

/-- Proof of Corollary 6.6: if `‖Φⁿ(a⋆ + ξ) - a⋆‖ ≤ C qⁿ ‖ξ‖` for all `n`, uniformly near `a⋆`, then
`q ≥ spr(J)`, for any prefactor `C`. -/
theorem local_contraction_ge (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {τ : ℝ}
    (hτ : 0 < τ) {q C : ℝ} (hq : 0 ≤ q)
    (h : ∀ᶠ ξ : Tan d in 𝓝 0, ∀ n : ℕ,
      updateNorm u τ (Tan.ofParam ((exactUpdate u V τ)^[n] ξ.param)) ≤
        C * q ^ n * updateNorm u τ ξ) : specRad (linUpdate u V τ) ≤ q := by
  have h1 : ∀ n : ℕ, specRad (linUpdate u V τ) ^ n ≤ C * q ^ n := fun n =>
    local_factor_ge hV ho u hτ n (h.mono fun ξ hξ => hξ n)
  by_contra! hlt
  rcases hq.eq_or_lt with rfl | hq
  · have := h1 1
    simp only [pow_one, mul_zero] at this
    linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hq).2 hlt)
    rw [div_pow, lt_div_iff₀ (by positivity)] at hn
    linarith [h1 n]

/-! ## The neighborhood in the proof of Proposition D.5 -/

namespace LocalComplementsAux

theorem radius_eq (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    gammaStar V / (256 * betaRel V 1) ≤ 1 / 256 ∧
      64 * betaRel V 1 * (gammaStar V / (256 * betaRel V 1)) = gammaStar V / 4 ∧
      2⁻¹ ^ 24 * localThreshold V ≤ 1 / 32 ∧
      8 * (2⁻¹ ^ 24 * localThreshold V) ≤
        alphaRel V 1 * (gammaStar V / (256 * betaRel V 1) / 3) ^ 2 := by
  obtain ⟨R, -, h1, h2, h3, h4⟩ := radius hV ho
  have hβ := betaRel_pos hV
  have : R = gammaStar V / (256 * betaRel V 1) := by
    rw [eq_div_iff (by positivity)]; linarith
  subst this
  exact ⟨h1, h2, h3, h4⟩

theorem threshold_mono (hV : UniformCurvature V) {c₀ : ℝ} (hc : c₀ ≤ 2⁻¹ ^ 24) {x : ℝ}
    (h : x ≤ c₀ * localThreshold V) : x ≤ 2⁻¹ ^ 24 * localThreshold V := by
  refine h.trans (mul_le_mul_of_nonneg_right hc ?_)
  have := (LocalConvergenceAux.normalized hV).pos
  rw [localThreshold]; positivity

/-- `‖ℒ_⋆ ξ‖ ≤ Λ_⋆ ‖ξ‖`. -/
theorem Lstar_norm_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    ‖Lstar V ξ‖ ≤ lambdaStar V * ‖ξ‖ := by
  obtain ⟨h1, -, h2⟩ := gammaStar_le_one hV ho
  have h3 : ∀ c, Module.End.HasEigenvalue (Lstar V : Tan d →ₗ[ℝ] Tan d) c → |c| ≤ lambdaStar V :=
    fun c hc => by
      have h3 := (lambdaStar_isGreatest hV ho).2 hc
      have h4 := (gammaStar_isLeast hV ho).2 hc
      exact abs_le.2 ⟨by linarith, h3⟩
  have h4 : ∀ x y : Tan d, inner ℝ (Lstar V x) y = inner ℝ x (Lstar V y) := Lstar_symmetric hV ho
  exact LinearizedUpdatesAux.norm_le_of_eigenvalues (LinearEquiv.refl ℝ (Tan d))
    (G := (Lstar V : Tan d →ₗ[ℝ] Tan d)) h4 (by linarith) h3 ξ

omit [NeZero d] in
/-- A symmetric matrix and its functions in one eigenbasis. -/
theorem exists_dg_cfc {S : Mat d} (hS : S.IsSymm) : ∃ (U : Mat d) (z : Fin d → ℝ),
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ S = dg U z ∧ ∀ f : ℝ → ℝ, cfc f S = dg U fun i => f (z i) := by
  have hH : S.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hH.eigenvectorUnitary : Mat d), hH.eigenvalues, ?_, ?_, ?_, fun f => ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  · rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp [Matrix.star_eq_conjTranspose, Function.comp_def]

omit [NeZero d] in
theorem dg_nonneg {U : Mat d} {w : Fin d → ℝ} (h : Uᵀ * U = 1) (hw : 0 ≤ dg U w) (i : Fin d) :
    0 ≤ w i := by
  have h1 := (Matrix.nonneg_iff_posSemidef.1 hw).conjTranspose_mul_mul_same U
  have h2 : Uᴴ * dg U w * U = Matrix.diagonal w := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc _ = (Uᵀ * U) * Matrix.diagonal w * (Uᵀ * U) := by noncomm_ring
      _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]
  rw [h2, Matrix.posSemidef_diagonal_iff] at h1
  exact h1 i

end LocalComplementsAux

/-- Proof of Proposition D.5: `{Δ ≤ δ} ⊆ {‖a - a⋆‖_⋆ ≤ R / 3}` with `R = γ_⋆ / (256 β_⋆)`,
`δ = c₀ α_⋆ γ_⋆² / β_⋆²` and `c₀ ≤ 2⁻²⁴`. -/
theorem sublevel_subset_ball (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {c₀ : ℝ}
    (hc : c₀ ≤ 2⁻¹ ^ 24) {a : Param d} (ha : a.2.PosDef)
    (h : gap V (0, 1) a ≤ c₀ * localThreshold V) :
    ‖Tan.ofParam a‖ ≤ gammaStar V / (256 * betaRel V 1) / 3 := by
  obtain ⟨-, -, h1, h2⟩ := radius_eq hV ho
  have := (gammaStar_le_one hV ho).1
  have := betaRel_pos hV
  exact norm_le hV ho ha (by positivity) h1 h2 (threshold_mono hV hc h)

/-- (D.10): `¾ γ_⋆ I ≼ ∇_⋆²ℰ(a) ≼ ⁵⁄₄ Λ_⋆ I` and `⅞ I ≼ C ≼ ⁹⁄₈ I` for `‖a - a⋆‖_⋆ ≤ R`. -/
theorem hessian_band (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ : Tan d}
    (h : ‖ξ‖ ≤ gammaStar V / (256 * betaRel V 1)) :
    (∀ η : Tan d,
      3 / 4 * gammaStar V * ‖η‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient (objT V)) ξ η) η ∧
      inner ℝ (fderiv ℝ (gradient (objT V)) ξ η) η ≤ 5 / 4 * lambdaStar V * ‖η‖ ^ 2) ∧
    (7 / 8 : ℝ) • (1 : Mat d) ≤ ξ.param.2 ∧ ξ.param.2 ≤ (9 / 8 : ℝ) • (1 : Mat d) := by
  obtain ⟨h1, h2, -, -⟩ := radius_eq hV ho
  have hone : (0 : Mat d) ≤ 1 := Matrix.PosSemidef.one.nonneg
  obtain ⟨b1, b2⟩ := band (h.trans h1)
  have hm : ∀ {x y : ℝ}, x ≤ y → x • (1 : Mat d) ≤ y • 1 := fun h =>
    smul_le_smul_of_nonneg_right h hone
  refine ⟨fun η => ?_, (hm (by norm_num)).trans b1, b2.trans (hm (by norm_num))⟩
  have h3 := hessian_variation hV ho ((hm (by norm_num)).trans b1) (b2.trans (hm (by norm_num)))
  have h4 : ‖fderiv ℝ (gradient (objT V)) ξ - Lstar V‖ ≤ gammaStar V / 4 := by
    refine h3.trans (le_trans ?_ h2.le)
    have := betaRel_pos hV
    gcongr
  have h5 := abs_le.1 ((abs_real_inner_le_norm
    ((fderiv ℝ (gradient (objT V)) ξ - Lstar V) η) η).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_of_opNorm_le _ h4 η) (norm_nonneg η)))
  rw [sub_apply, inner_sub_left] at h5
  obtain ⟨h6, h7⟩ := Lstar_rayleigh hV ho η
  obtain ⟨-, h8, h9⟩ := gammaStar_le_one hV ho
  have h10 := sq_nonneg ‖η‖
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right (h8.trans h9) h10]

/-- (D.11): `‖grad ℰ(a)‖²_a ≥ γ_⋆ Δ(a)` when `Δ(a) ≤ δ`. -/
theorem sublevel_domination (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {c₀ : ℝ}
    (hc : c₀ ≤ 2⁻¹ ^ 24) {a : Param d} (ha : a.2.PosDef)
    (h : gap V (0, 1) a ≤ c₀ * localThreshold V) :
    gammaStar V * gap V (0, 1) a ≤ gradNormSq V a := by
  obtain ⟨h1, h2, h3, h4⟩ := radius_eq hV ho
  have hγ := (gammaStar_le_one hV ho).1
  have hβ := betaRel_pos hV
  have hR : 0 < gammaStar V / (256 * betaRel V 1) := by positivity
  refine flow_rate hV ho hR.le (by linarith) (by linarith) h3 (h4.trans ?_) ?_ ha
    (threshold_mono hV hc h)
  · have := mul_nonneg (LocalConvergenceAux.normalized hV).pos.le
      (sq_nonneg (gammaStar V / (256 * betaRel V 1)))
    rw [div_pow]; linarith
  · rw [h2]; nlinarith [mul_pos hγ hR]

/-- The scalar functions `φ_R(z) = (1 - e^{-Δt z}) / (Δt z)`, extended by `1` at `z = 0`, and
`φ_KL(z) = 1 / (1 + Δt + Δt z)` of (D.12). -/
noncomputable def stepPhi (u : Update) (τ z : ℝ) : ℝ :=
  match u with
  | .riemannian => if z = 0 then 1 else (1 - Real.exp (-(τ * z))) / (τ * z)
  | .bregman => 1 / (1 + τ + τ * z)

omit [NeZero d] in
/-- (D.12): with `p_m = -g`, `p_C = H - C⁻¹` and `S = C^{1/2} p_C C^{1/2}`, either update moves `a` by
`(-Δt C p_m, -Δt C^{1/2} S φ_s(S) C^{1/2})`. -/
theorem update_displacement (hV : UniformCurvature V) (u : Update) {τ : ℝ} (hτ : 0 < τ) {a : Param d}
    (ha : a.2.PosDef) {S : Mat d}
    (hS : S = CFC.sqrt a.2 * (meanHess V a - a.2⁻¹) * CFC.sqrt a.2) :
    exactUpdate u V τ a - a = (-(τ • act a.2 (-score V a)),
      -(τ • (CFC.sqrt a.2 * (S * cfc (stepPhi u τ) S) * CFC.sqrt a.2))) := by
  obtain ⟨α, β, hN⟩ := LinearizedUpdatesAux.normalized hV
  have hs : (CFC.sqrt a.2)ᵀ = CFC.sqrt a.2 := sqrt_transpose _
  have hSs : S.IsSymm := by
    rw [hS, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, hs,
      (meanHess_isSymm hN a).eq, (posDef_isSymm ha.inv).eq, Matrix.mul_assoc]
  obtain ⟨U, z, h1, h2, h3, h4⟩ := exists_dg_cfc hSs
  rw [h4, h3, dg_mul h2]
  rw [conj_sub ha] at hS
  have hM : CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2 = dg U fun i => 1 + z i := by
    rw [← one_add_dg h1, ← h3, hS]; abel
  have key : (exactUpdate u V τ a).2 =
      CFC.sqrt a.2 * dg U (fun i => 1 - τ * (z i * stepPhi u τ (z i))) * CFC.sqrt a.2 := by
    cases u
    · change CFC.sqrt a.2 * NormedSpace.exp (τ • (1 - CFC.sqrt a.2 * meanHess V a * CFC.sqrt a.2)) *
        CFC.sqrt a.2 = _
      rw [hM, one_sub_dg h1, dg_smul, exp_diag h1]
      refine congrArg (fun w => CFC.sqrt a.2 * dg U w * CFC.sqrt a.2) (funext fun i => ?_)
      simp only [stepPhi]
      split_ifs with h0
      · simp [h0]
      · field_simp
        rw [sub_sub_cancel]; congr 1; ring
    · have hz : ∀ i, 1 + τ * (1 + z i) ≠ 0 := fun i => by
        have h5 : 0 ≤ dg U fun i => 1 + z i := by
          rw [← hM]
          have h6 : 0 ≤ meanHess V a :=
            (smul_nonneg hN.pos.le zero_le_one).trans (meanHess_bounds hN a).1
          have := (Matrix.nonneg_iff_posSemidef.1 h6).conjTranspose_mul_mul_same (CFC.sqrt a.2)
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs] at this
          exact this.nonneg
        have := dg_nonneg h2 h5 i
        positivity
      change (1 + τ) • (a.2⁻¹ + τ • meanHess V a)⁻¹ = _
      rw [LocalConvergenceAux.breg_cov ha h1 h2 hM hz]
      refine congrArg (fun w => CFC.sqrt a.2 * dg U w * CFC.sqrt a.2) (funext fun i => ?_)
      have h5 : 1 + τ + τ * z i ≠ 0 := by have := hz i; rwa [mul_add, mul_one, ← add_assoc] at this
      simp only [stepPhi]
      rw [mul_add, mul_one, ← add_assoc]
      field_simp
      ring
  refine Prod.ext ?_ ?_
  · have : (exactUpdate u V τ a).1 = a.1 + τ • act a.2 (score V a) := by cases u <;> rfl
    rw [Prod.fst_sub, this, HessianVariationAux.act_neg]
    simp
  · rw [Prod.snd_sub, key, ← one_sub_dg h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      sqrt_mul_sqrt ha, sub_sub_cancel_left, ← dg_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Proof of Proposition D.5: on the sublevel set and with `Δt = (2 Λ_⋆)⁻¹`, the displacement `η` of
either update satisfies `-⟨p, η⟩_⋆ ≥ (Δt/2) ‖grad ℰ(a)‖²_a`, `‖η‖_⋆² ≤ -(3Δt/2) ⟨p, η⟩_⋆` and
`‖η‖_⋆ ≤ (15/16) ‖a - a⋆‖_⋆`, and the objective decreases by at least `(Δt/4) ‖grad ℰ(a)‖²_a`. -/
theorem local_update_step (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {c₀ τ : ℝ}
    (hc : c₀ ≤ 2⁻¹ ^ 24) (hτ : τ = (2 * lambdaStar V)⁻¹) {a : Param d} (ha : a.2.PosDef)
    (h : gap V (0, 1) a ≤ c₀ * localThreshold V) {p η : Tan d}
    (hp : p = Tan.mk (-score V a) (meanHess V a - a.2⁻¹))
    (hη : η = Tan.ofParam (exactUpdate u V τ a) - Tan.ofParam a) :
    τ / 2 * gradNormSq V a ≤ -inner ℝ p η ∧ ‖η‖ ^ 2 ≤ -(3 * τ / 2 * inner ℝ p η) ∧
      ‖η‖ ≤ 15 / 16 * ‖Tan.ofParam a‖ ∧
      objective V (exactUpdate u V τ a) - objective V a ≤ -(τ / 4 * gradNormSq V a) := by
  obtain ⟨h1, h2, h3, h4⟩ := radius_eq hV ho
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hβ := betaRel_pos hV
  set R := gammaStar V / (256 * betaRel V 1) with hR
  have hR0 : 0 < R := by positivity
  set ξ := Tan.ofParam a with hξ
  have hn : ‖ξ‖ ≤ R / 3 := sublevel_subset_ball hV ho hc ha h
  have hξR : ‖ξ‖ ≤ R := by linarith
  have ea : ξ.param = a := param_ofParam ha
  have hpg : p = grad V ξ := by rw [hp, grad, ea]
  have hτΛ : τ * lambdaStar V = 1 / 2 := by rw [hτ]; field_simp
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 2 := by nlinarith
  have hpn : ‖p‖ ≤ 5 / 4 * lambdaStar V * ‖ξ‖ := by
    have g1 := grad_near hV ho (by linarith) (x := 0) (by simpa using hR0.le) hξR
    rw [grad_zero hV ho, sub_zero, sub_zero, h2, ← hpg] at g1
    have g2 := norm_le_norm_add_norm_sub' p (Lstar V ξ)
    nlinarith [Lstar_norm_le hV ho ξ, norm_nonneg ξ]
  have hpτ : τ * ‖p‖ ≤ 5 / 8 * ‖ξ‖ := by
    calc _ ≤ τ * (5 / 4 * lambdaStar V * ‖ξ‖) := by gcongr
      _ = 5 / 4 * (τ * lambdaStar V) * ‖ξ‖ := by ring
      _ = _ := by rw [hτΛ]; ring
  obtain ⟨η', e1, e2, e3⟩ := update_step hV u (ξ := ξ) (by linarith) hτ0 hτ1
    (by rw [← hpg]; linarith)
  have hn' : ‖η'‖ ≤ 15 / 16 * ‖ξ‖ := by
    have c1 : -inner ℝ p η' ≤ ‖p‖ * ‖η'‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    rcases (norm_nonneg η').eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      rw [← hpg] at e3
      nlinarith [mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 3 / 2 * τ)]
  have hnew : ‖ξ + η'‖ ≤ R := (norm_add_le _ _).trans (by linarith)
  have hη' : η = η' := by
    rw [hη, ← ea, e1, ofParam_param (posDef hnew (by linarith)), add_sub_cancel_left]
  subst hη'
  rw [ea, ← hpg] at e2
  rw [← hpg] at e3
  refine ⟨by linarith, by linarith, hn', ?_⟩
  have t1 := (abs_le.1 (objT_near hV ho (by linarith) hξR hnew)).2
  have t2 := (Lstar_rayleigh hV ho η).2
  rw [add_sub_cancel_left, h2, ← hpg] at t1
  rw [← ea, e1]
  change objT V (ξ + η) - objT V ξ ≤ _
  rw [ea]
  have e6 : lambdaStar V * ‖η‖ ^ 2 ≤ -(3 / 4 * inner ℝ p η) := by
    calc _ ≤ lambdaStar V * (3 / 2 * τ * -inner ℝ p η) := by gcongr
      _ = -(3 / 2 * (τ * lambdaStar V) * inner ℝ p η) := by ring
      _ = _ := by rw [hτΛ]; ring
  have e7 : gammaStar V * ‖η‖ ^ 2 ≤ lambdaStar V * ‖η‖ ^ 2 := by gcongr; linarith
  have e8 := mul_nonneg hτ0.le (gradNormSq_nonneg (V := V) ha)
  linarith

/-- The explicit form of the last display in the proof of Proposition D.5:
`α_⋆ γ_⋆² / β_⋆² ≥ 1 / (√6 κ_⋆^{5/2})`. -/
theorem localThreshold_ge (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    1 / (√6 * kappaRel V 1 ^ (5 / 2 : ℝ)) ≤ localThreshold V := by
  obtain ⟨hα, hγ, hγ1, hΛ, hβ⟩ := constants hV ho
  have h3 := (le_max_right _ _).trans (gammaStar_lower hV ho)
  have hκ : kappaRel V 1 = betaRel V 1 / alphaRel V 1 := rfl
  rw [localThreshold]
  set α := alphaRel V 1
  set β := betaRel V 1
  set γ := gammaStar V
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hκ0 : 0 < kappaRel V 1 := by rw [hκ]; positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e : (kappaRel V 1 ^ (5 / 2 : ℝ)) ^ 2 = β ^ 5 / α ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le,
      show (5 / 2 * ((2 : ℕ) : ℝ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hκ, div_pow]
  rw [div_pow, mul_pow, e, Real.sq_sqrt (by norm_num), div_pow, ← mul_div_assoc, one_pow,
    one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : α ^ 3 ≤ γ ^ 3 := by gcongr
  calc α ^ 5 * (β ^ 2) ^ 2 = (α ^ 2 * β ^ 4) * (α ^ 3 * 1) := by ring
    _ ≤ (α ^ 2 * β ^ 4) * (γ ^ 3 * (γ * (6 * β))) := by gcongr
    _ = _ := by ring

/-! ## Constants in the proof of Theorem 6.1 -/

/-- Proof of Theorem 6.1: `γ_⋆ ≥ 1 / √(6 κ_⋆)`. -/
theorem gammaStar_ge_sqrt (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    1 / √(6 * kappaRel V 1) ≤ gammaStar V := by
  have h1 := (le_max_left _ _).trans (gammaStar_lower hV ho)
  have h2 := (le_max_right _ _).trans (gammaStar_lower hV ho)
  have hγ := (gammaStar_le_one hV ho).1
  have hβ := betaRel_pos hV
  have hκ : 0 < kappaRel V 1 := div_pos hβ (constants hV ho).1
  refine abs_le_of_sq_le_sq' ?_ hγ.le |>.2
  rw [div_pow, Real.sq_sqrt (by positivity), sq (gammaStar V)]
  refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 (by positivity) hγ.le)
  field_simp

/-- Proof of Theorem 6.1: `α_⋆ < 1` for a non-Gaussian target. -/
theorem alphaRel_lt_one (hV : UniformCurvature V) (ho : IsOptimal V (0, 1))
    (hG : ¬ IsGaussianTarget V) : alphaRel V 1 < 1 := by
  have h := LocalConvergenceAux.normalized hV
  by_contra! h1
  refine hG (LocalSpectralAux.gaussian_of_hess h ho (LocalSpectralAux.hess_eq_one_of_le h ho
    fun z => le_trans ?_ (h.bounds z).1))
  simpa using smul_le_smul_of_nonneg_right h1 (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).nonneg

/-! ## Local complexity at fixed dimension -/

/-- Section 6.2: at fixed dimension, reducing the gap by a factor `ε` takes `O(L_⋆)` time for the flow
and `O(L_⋆²)` iterations for the updates; the constant depends only on `d`. -/
theorem fixed_dimension_counts :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (d : ℕ) [NeZero d], ∃ K : ℝ, 0 < K ∧ ∀ V : Vec d → ℝ, UniformCurvature V →
      IsOptimal V (0, 1) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ a : ℝ → Param d, IsFlow V a → gap V (0, 1) (a 0) ≤ c₀ * localThreshold V →
        ∀ t, K * Real.log (1 / ε) * logKappa V ≤ t →
          gap V (0, 1) (a t) ≤ ε * gap V (0, 1) (a 0)) ∧
      ∀ (u : Update) (a : Param d), a.2.PosDef → gap V (0, 1) a ≤ c₀ * localThreshold V →
        ∀ n : ℕ, K * Real.log (1 / ε) * logKappa V ^ 2 ≤ n →
          gap V (0, 1) ((exactUpdate u V (2 * lambdaStar V)⁻¹)^[n] a) ≤ ε * gap V (0, 1) a := by
  obtain ⟨c₀, hc₀, HC⟩ := local_convergence
  obtain ⟨cb, hcb, HB⟩ := local_spectral_bounds
  obtain ⟨cs, hcs, HS⟩ := local_spectral_condition
  refine ⟨c₀, hc₀, fun d _ => ⟨cb * (1 + √d) + 8 * cs * (1 + d), by positivity,
    fun V hV ho ε hε hε' => ?_⟩⟩
  obtain ⟨F, D⟩ := HC d V hV ho
  have b1 := (HB d V hV ho).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hcb.le)
  have b2 := (HS d V hV ho).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hcs.le)
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hL : 1 ≤ logKappa V := by
    have h1 : 1 ≤ kappaRel V 1 := (one_le_kappaAff hV).trans (kappa_comparison hV ho).1
    rw [logKappa, Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg h1]
  set L := logKappa V
  set γ := gammaStar V
  set Λ := lambdaStar V
  have hL0 : 0 < L := by linarith
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hsq : √(d * L) ≤ √d * L := by
    rw [Real.sqrt_mul hd]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨hL0.le, hLL⟩
  have k1 : γ⁻¹ ≤ (cb * (1 + √d) + 8 * cs * (1 + d)) * L := by
    have : cb * (L + √(d * L)) ≤ cb * (1 + √d) * L := by
      rw [mul_assoc]; gcongr; linarith
    have : 0 ≤ 8 * cs * (1 + d) * L := by positivity
    linarith
  have k2 : 8 * (Λ / γ) ≤ (cb * (1 + √d) + 8 * cs * (1 + d)) * L ^ 2 := by
    have : cs * (L ^ 2 + d * L) ≤ cs * (1 + d) * L ^ 2 := by
      rw [mul_assoc]; gcongr; nlinarith
    have : 0 ≤ cb * (1 + √d) * L ^ 2 := by positivity
    linarith
  have hexp : ∀ x, Real.log (1 / ε) ≤ x → Real.exp (-x) ≤ ε := fun x hx => by
    rw [one_div, Real.log_inv] at hx
    calc _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
      _ = ε := Real.exp_log hε
  constructor
  · intro a ha h0 t ht
    have h1 : γ⁻¹ * Real.log (1 / ε) ≤ t :=
      (mul_le_mul_of_nonneg_right k1 hl).trans (by linarith)
    have ht0 : 0 ≤ t := le_trans (by positivity) h1
    refine (F a ha h0 t ht0).trans (mul_le_mul_of_nonneg_right ?_ (gap_nonneg ho (ha.posDef 0 le_rfl)))
    rw [neg_mul]
    refine hexp _ ?_
    rwa [inv_mul_le_iff₀ hγ] at h1
  · intro u a ha h0 n hn
    have hχ : 1 ≤ Λ / γ := by rw [le_div_iff₀ hγ]; linarith
    have hχ0 : 0 < 8 * (Λ / γ) := by positivity
    refine (D u a ha h0 n).trans (mul_le_mul_of_nonneg_right ?_ (gap_nonneg ho ha))
    have h1 : 8 * (Λ / γ) * Real.log (1 / ε) ≤ n :=
      (mul_le_mul_of_nonneg_right k2 hl).trans (by linarith)
    have h2 : 0 ≤ 1 - 1 / (8 * (Λ / γ)) := by
      rw [sub_nonneg, div_le_one hχ0]; linarith
    calc (1 - 1 / (8 * (Λ / γ))) ^ n ≤ Real.exp (-(1 / (8 * (Λ / γ)))) ^ n := by
          gcongr; linarith [Real.add_one_le_exp (-(1 / (8 * (Λ / γ))))]
      _ = Real.exp (-(n / (8 * (Λ / γ)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ε := hexp _ (by rwa [le_div_iff₀ hχ0, mul_comm])

/-! ## Spectral radii in the proof of Corollary 6.6 -/

/-- Proof of Corollary 6.6: `spr(J_{R,Δt}) = max {|1 - Δt γ_⋆|, |1 - Δt Λ_⋆|}`. -/
theorem specRad_riem (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {τ : ℝ} (hτ : 0 < τ) :
    specRad (linUpdate .riemannian V τ) =
      max |1 - τ * gammaStar V| |1 - τ * lambdaStar V| := by
  have hg := (gammaStar_isLeast hV ho)
  have hl := (lambdaStar_isGreatest hV ho)
  apply le_antisymm
  · refine csSup_le ⟨_, _, LocalDeficitAux.sub_eigen (τ := τ) hg.1, rfl⟩ ?_
    rintro r ⟨c, hc, rfl⟩
    have h1 := LocalDeficitAux.eigen_sub (G := (Lstar V : Tan d →ₗ[ℝ] Tan d)) hτ.ne' hc
    have h2 := hg.2 h1
    have h3 := hl.2 h1
    rw [le_div_iff₀ hτ] at h2
    rw [div_le_iff₀ hτ] at h3
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · exact max_le (LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen hg.1))
      (LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen hl.1))

/-- Proof of Corollary 6.6: for the Riemannian update the best stable step is `2 / (Λ_⋆ + γ_⋆)`, with
deficit `2 γ_⋆ / (Λ_⋆ + γ_⋆)`. -/
theorem bestRate_riem (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V))) =
        bestRate .riemannian V ∧
      1 - bestRate .riemannian V = 2 * gammaStar V / (lambdaStar V + gammaStar V) := by
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hs : 0 < lambdaStar V + gammaStar V := by linarith
  have e1 : 1 - 2 / (lambdaStar V + gammaStar V) * gammaStar V =
      1 - 2 * gammaStar V / (lambdaStar V + gammaStar V) := by ring
  have e2 : 1 - 2 / (lambdaStar V + gammaStar V) * lambdaStar V =
      -(1 - 2 * gammaStar V / (lambdaStar V + gammaStar V)) := by field_simp; ring
  have h0 : 2 * gammaStar V / (lambdaStar V + gammaStar V) ≤ 1 := by
    rw [div_le_one hs]; linarith
  have hr : specRad (linUpdate .riemannian V (2 / (lambdaStar V + gammaStar V))) =
      1 - 2 * gammaStar V / (lambdaStar V + gammaStar V) := by
    rw [specRad_riem hV ho (by positivity), e1, e2, abs_neg, max_self, abs_of_nonneg (by linarith)]
  have hb : IsLeast {r | ∃ h, 0 < h ∧ specRad (linUpdate .riemannian V h) < 1 ∧
      r = specRad (linUpdate .riemannian V h)}
      (1 - 2 * gammaStar V / (lambdaStar V + gammaStar V)) := by
    refine ⟨⟨_, by positivity, ?_, hr.symm⟩, ?_⟩
    · rw [hr]
      have : 0 < 2 * gammaStar V / (lambdaStar V + gammaStar V) := by positivity
      linarith
    · rintro r ⟨h, hh, -, rfl⟩
      rw [specRad_riem hV ho hh]
      rcases le_total h (2 / (lambdaStar V + gammaStar V)) with h1 | h1
      · refine le_max_of_le_left (le_trans ?_ (le_abs_self _))
        rw [← e1]; gcongr
      · refine le_max_of_le_right (le_trans ?_ (neg_abs_le _ |> neg_le.1))
        rw [← neg_neg (1 - 2 * gammaStar V / _), ← e2]
        gcongr
  have : bestRate .riemannian V = _ := hb.csInf_eq
  rw [hr, this]
  exact ⟨rfl, sub_sub_cancel _ _⟩

/-- Proof of Corollary 6.6: `γ_{KL,Δt} ≤ γ_⋆`. -/
theorem gammaKL_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {τ : ℝ} (hτ : 0 < τ) :
    gammaKL V τ ≤ gammaStar V := by
  obtain ⟨-, ⟨c, hc, h⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho .bregman hτ
  exact ((LKL_spectrum hV ho hτ).1.2 hc).trans h

/-- Proof of Corollary 6.6: `1 - spr(J_{KL,Δt}) ≤ Δt γ_{KL,Δt}`. -/
theorem breg_deficit_le (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {τ : ℝ} (hτ : 0 < τ) :
    1 - specRad (linUpdate .bregman V τ) ≤ τ * gammaKL V τ := by
  have h := (le_abs_self _).trans (LocalDeficitAux.abs_le_specRad (J := linUpdate .bregman V τ)
    (LocalDeficitAux.sub_eigen (LKL_spectrum hV ho hτ).1.1))
  linarith

/-- Proof of Corollary 6.6: at `Δt = Λ_⋆⁻¹`, `1 - spr(J_{KL,Δt}) ≥ γ_⋆ / (Λ_⋆ + 1)`. -/
theorem breg_deficit_ge (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) :
    gammaStar V / (lambdaStar V + 1) ≤
      1 - specRad (linUpdate .bregman V (lambdaStar V)⁻¹) := by
  obtain ⟨hγ, -, hΛ⟩ := gammaStar_le_one hV ho
  have hΛ0 : 0 < lambdaStar V := by linarith
  have hτ : 0 < (lambdaStar V)⁻¹ := by positivity
  obtain ⟨hsp, ⟨c₀, hc₀, -⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho .bregman hτ
  suffices specRad (linUpdate .bregman V (lambdaStar V)⁻¹) ≤
    1 - gammaStar V / (lambdaStar V + 1) by linarith
  refine csSup_le ⟨_, _, LocalDeficitAux.sub_eigen hc₀, rfl⟩ ?_
  rintro r ⟨c, hc, rfl⟩
  obtain ⟨h1, h2⟩ := hsp _ (LocalDeficitAux.eigen_sub hτ.ne' hc)
  rw [div_inv_eq_mul] at h1 h2
  have h3 : 0 ≤ c := by
    have := le_of_mul_le_mul_right (h2.trans_eq (one_mul _).symm) hΛ0
    linarith
  have h4 : gammaStar V ≤ (1 - c) * (lambdaStar V + 1) := by
    refine h1.trans_eq ?_; field_simp
  rw [abs_of_nonneg h3]
  have := (div_le_iff₀ (by linarith : 0 < lambdaStar V + 1)).2 h4
  linarith

/-! ## Identities in the proofs of Theorem 6.1, Proposition D.2 and Lemma D.3 -/

namespace LocalComplementsAux

open HessianVariationAux in
omit [NeZero d] in
/-- The gradient of the objective along a ray from the optimizer. -/
theorem gradient_ray (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    HasDerivAt (fun ε : ℝ => JJ V (ε • ξ)) (Lstar V ξ) 0 ∧
      ∀ᶠ ε : ℝ in 𝓝 0, (ε • ξ).param.2.PosDef := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  have hr : HasDerivAt (fun ε : ℝ => ε • ξ) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have h0 : Tendsto (fun ε : ℝ => ε • ξ) (𝓝 0) (𝓝 0) := by simpa using hr.continuousAt.tendsto
  refine ⟨?_, h0.eventually LinearizedUpdatesAux.posDef_near⟩
  obtain ⟨D, hD, -⟩ := JJ_hasFDerivAt h zero_posDef
  rw [← Lstar_eq h hV ho hD]
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hD) hr

omit [NeZero d] in
theorem iteratedDeriv_two {f f' : ℝ → ℝ} {c : ℝ} (h : ∀ᶠ ε in 𝓝 0, HasDerivAt f (f' ε) ε)
    (h' : HasDerivAt f' c 0) : iteratedDeriv 2 f 0 = c := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (h'.congr_of_eventuallyEq (h.mono fun ε hε => hε.deriv)).deriv

omit [NeZero d] in
theorem memLp_integrable {f : Vec d → Vec d} (h : ∀ i, MemLp (fun z => f z i) 2 (stdG d)) :
    Integrable f (stdG d) :=
  Integrable.of_eval_piLp fun i => (h i).integrable one_le_two

omit [NeZero d] in
/-- Expansion of the weighted quadratic form of `u + X Z`. -/
theorem form_expand (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Vec d) (X : Mat d) :
    ∫ z, inner ℝ (u + act X z) (act (hess V z) (u + act X z)) ∂stdG d =
      ‖u‖ ^ 2 + 2 * inner ℝ u (∫ z, act (hess V z) (act X z) ∂stdG d) +
        ∫ z, inner ℝ (act X z) (act (hess V z) (act X z)) ∂stdG d := by
  obtain ⟨α, β, h⟩ := LocalSpectralAux.normalized hV
  have h1 : Integrable (fun z => act (hess V z) (act X z)) (stdG d) :=
    memLp_integrable fun i => by simpa using LocalSpectralAux.memLp_hess h 0 X i
  have e : ∀ z, inner ℝ (u + act X z) (act (hess V z) (u + act X z)) =
      inner ℝ u (act (hess V z) u) + 2 * inner ℝ u (act (hess V z) (act X z)) +
        inner ℝ (act X z) (act (hess V z) (act X z)) := fun z => by
    have e1 := LocalSpectralAux.act_symm (h.hess_isSymm z) (act X z) u
    rw [HessianVariationAux.act_add, inner_add_left, inner_add_right, inner_add_right]
    have e2 : inner ℝ (act X z) (act (hess V z) u) = inner ℝ u (act (hess V z) (act X z)) := by
      rw [HessianVariationAux.inner_act, (h.hess_isSymm z).eq, real_inner_comm]
    rw [e2]; ring
  simp_rw [e]
  have i1 := LocalSpectralAux.integrable_const_form h u
  have i2 := (h1.const_inner (𝕜 := ℝ) u).const_mul 2
  rw [integral_add (i1.fun_add i2) (LocalSpectralAux.integrable_WW h X), integral_add i1 i2,
    integral_const_mul, integral_inner h1, LocalSpectralAux.integral_form_const h ho]

end LocalComplementsAux

omit [NeZero d] in
/-- Proof of Proposition D.2: if `ℒ_⋆(u, X) = (v, Y)`, then `Dg(a⋆)[(u, X)] = -v` and
`DH(a⋆)[(u, X)] = Y - X`. -/
theorem score_meanHess_deriv (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    HasDerivAt (fun ε : ℝ => score V (ε • ξ).param) (-(Lstar V ξ).vec) 0 ∧
      HasDerivAt (fun ε : ℝ => meanHess V (ε • ξ).param) ((Lstar V ξ).mat - ξ.mat) 0 := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  obtain ⟨h1, -⟩ := gradient_ray hV ho ξ
  have hr : HasDerivAt (fun ε : ℝ => ε • ξ) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  obtain ⟨-, L, hL, hL'⟩ := HessianVariationAux.prec_hasFDerivAt
    (HessianVariationAux.zero_posDef (d := d))
  have h3 : HessianVariationAux.prec (0 : Tan d) = 1 := by
    simp [HessianVariationAux.prec, Tan.param]
  constructor
  · have h2 := (LinearizedUpdatesAux.vecL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).neg
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
    simp [LinearizedUpdatesAux.vecL_apply, HessianVariationAux.JJ]
  · open scoped Matrix.Norms.L2Operator in
    have h2 := (LinearizedUpdatesAux.matL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).add
      (hL.comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp))
    rw [hL', LinearizedUpdatesAux.matL_apply, h3, Matrix.one_mul, Matrix.mul_one,
      ← sub_eq_add_neg] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
    simp [LinearizedUpdatesAux.matL_apply, HessianVariationAux.JJ_mat h]

omit [NeZero d] in
/-- Proof of Proposition D.2: if `ℒ_⋆(u, X) = (v, Y)`, then
`DΦ_{KL,Δt}(a⋆)(u, X) = (u - Δt v, X - Δt / (1 + Δt) Y)`. -/
theorem linUpdate_bregman (τ : ℝ) (ξ : Tan d) :
    (linUpdate .bregman V τ ξ).vec = ξ.vec - τ • (Lstar V ξ).vec ∧
      (linUpdate .bregman V τ ξ).mat = ξ.mat - (τ / (1 + τ)) • (Lstar V ξ).mat := by
  refine ⟨rfl, ?_⟩
  change ξ.mat - τ • ((1 + τ)⁻¹ • (Lstar V ξ).mat) = _
  rw [smul_smul, div_eq_mul_inv]

omit [NeZero d] in
/-- Proof of Theorem 6.1: the second derivatives at `ε = 0` along `m_ε = ε u`, `C_ε = I + ε X` of the
expected potential, `E[(u + ½XZ)ᵀ ∇²V(Z) (u + ½XZ)] - ¼ ‖X‖_F²`, and of the entropy term
`-½ log det C_ε`, `½ ‖X‖_F²`. -/
theorem second_variation (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    iteratedDeriv 2 (fun ε : ℝ => ∫ θ, V θ ∂law (ε • ξ).param) 0 =
      (∫ z, inner ℝ (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)
        (act (hess V z) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)) ∂stdG d) - frobSq ξ.mat / 4 ∧
    iteratedDeriv 2 (fun ε : ℝ => -(1 / 2) * Real.log (ε • ξ).param.2.det) 0 = frobSq ξ.mat / 2 := by
  obtain ⟨α, β, h⟩ := HessianVariationAux.normalized hV
  obtain ⟨h1, hp⟩ := gradient_ray hV ho ξ
  have hr : ∀ ε : ℝ, HasDerivAt (fun ε : ℝ => ε • ξ) ξ ε := fun ε => by
    simpa using (hasDerivAt_id ε).smul_const ξ
  -- the entropy term
  have l1 : ∀ᶠ ε : ℝ in 𝓝 0, HasDerivAt (fun ε : ℝ => Real.log (ε • ξ).param.2.det)
      ((HessianVariationAux.prec (ε • ξ) * ξ.mat).trace) ε := hp.mono fun ε hε => by
    obtain ⟨L, hL, hL'⟩ := HessianVariationAux.logDet_hasFDerivAt hε
    rw [← hL']
    exact hL.comp_hasDerivAt ε (hr ε)
  have l2 : HasDerivAt (fun ε : ℝ => (HessianVariationAux.prec (ε • ξ) * ξ.mat).trace)
      (-frobSq ξ.mat) 0 := by
    obtain ⟨L, hL, hL'⟩ := HessianVariationAux.trace_prec_hasFDerivAt
      (HessianVariationAux.zero_posDef (d := d)) ξ.mat
    have h3 : HessianVariationAux.prec (0 : Tan d) = 1 := by
      simp [HessianVariationAux.prec, Tan.param]
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hL) (hr 0)
    rwa [hL', h3, Matrix.one_mul, Matrix.mul_one, Tan.trace_mul_self] at this
  refine ⟨?_, iteratedDeriv_two (l1.mono fun ε hε => hε.const_mul _)
    ((l2.const_mul (-(1 / 2))).congr_deriv (by ring))⟩
  -- the potential
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have p1 : ∀ᶠ ε : ℝ in 𝓝 0, HasDerivAt (fun ε : ℝ => ∫ θ, V θ ∂law (ε • ξ).param)
      (inner ℝ (HessianVariationAux.JJ V (ε • ξ)) ξ +
        (HessianVariationAux.prec (ε • ξ) * ξ.mat).trace / 2) ε := by
    filter_upwards [hp.eventually_nhds, l1] with ε h2 h3
    have h4 := (HessianVariationAux.objT_hasGradientAt h h2.self_of_nhds).hasFDerivAt.comp_hasDerivAt
      ε (hr ε)
    refine ((h4.add (h3.div_const 2)).sub_const c).congr_of_eventuallyEq (h2.mono fun x hx => ?_)
      |>.congr_deriv (by simp)
    simp only [Pi.add_apply, Function.comp_apply, objT, hc _ hx, energy]
    ring
  rw [iteratedDeriv_two p1 ((h1.inner ℝ (hasDerivAt_const (0 : ℝ) ξ)).add (l2.div_const 2)),
    LocalSpectralAux.Lstar_inner h ho, Tan.trace_mul_self, inner_zero_right]
  ring

omit [NeZero d] in
/-- Proof of Theorem 6.1, completing the square: with `b = E[∇²V(Z) X Z]` and
`W = E[(XZ)ᵀ ∇²V(Z) (XZ)]`, `Q_⋆(u, X) = ‖u + ½ b‖² + ¼ ‖X‖_F² + ¼ (W - ‖b‖²)` and `‖b‖² ≤ W`. -/
theorem quadratic_completion (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d)
    {b : Vec d} {W : ℝ} (hb : b = ∫ z, act (hess V z) (act ξ.mat z) ∂stdG d)
    (hW : W = ∫ z, inner ℝ (act ξ.mat z) (act (hess V z) (act ξ.mat z)) ∂stdG d) :
    inner ℝ (Lstar V ξ) ξ =
        ‖ξ.vec + (1 / 2 : ℝ) • b‖ ^ 2 + frobSq ξ.mat / 4 + (W - ‖b‖ ^ 2) / 4 ∧ ‖b‖ ^ 2 ≤ W := by
  obtain ⟨α, β, h⟩ := LocalSpectralAux.normalized hV
  have e1 : ∫ z, act (hess V z) (act ((2⁻¹ : ℝ) • ξ.mat) z) ∂stdG d = (1 / 2 : ℝ) • b := by
    rw [hb, ← integral_smul]
    simp only [HessianVariationAux.smul_act, HessianVariationAux.act_smul, one_div]
  have e2 : ∫ z, inner ℝ (act ((2⁻¹ : ℝ) • ξ.mat) z)
      (act (hess V z) (act ((2⁻¹ : ℝ) • ξ.mat) z)) ∂stdG d = W / 4 := by
    simp_rw [LocalSpectralAux.half_form]
    rw [integral_div, ← hW]
  constructor
  · rw [LocalSpectralAux.Lstar_inner h ho, form_expand hV ho, e1, e2, Tan.trace_mul_self,
      norm_add_sq_real, norm_smul, mul_pow]
    norm_num
    ring
  · have h1 := form_expand hV ho (-b) ξ.mat
    rw [← hb, ← hW, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq] at h1
    have h2 : 0 ≤ ∫ z, inner ℝ (-b + act ξ.mat z) (act (hess V z) (-b + act ξ.mat z)) ∂stdG d :=
      integral_nonneg fun z => LocalSpectralAux.form_nonneg h z _
    rw [h1] at h2
    linarith

/-- Proof of Theorem 6.1: `‖(u, X)‖_⋆² ≤ (4 + 2 β_⋆) Q_⋆(u, X)`. -/
theorem norm_sq_le_quadratic (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    ‖ξ‖ ^ 2 ≤ (4 + 2 * betaRel V 1) * inner ℝ (Lstar V ξ) ξ := by
  have h := LocalConvergenceAux.normalized hV
  have h1 := LocalSpectralAux.norm_sq_le h ho ξ
  have h2 := (LocalSpectralAux.form_curv h ho ξ).1
  have h3 : LocalSpectralAux.WW V ξ.mat ≤ betaRel V 1 * frobSq ξ.mat := by
    have h4 := integral_norm_sq_affine 0 ξ.mat
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
    rw [← h4, ← integral_const_mul, LocalSpectralAux.WW]
    exact integral_mono (LocalSpectralAux.integrable_WW h _)
      ((by simpa using ExpansionAux.integrable_affine_sq 0 ξ.mat :
        Integrable (fun z => ‖act ξ.mat z‖ ^ 2) (stdG d)).const_mul _) fun z =>
      (LocalSpectralAux.form_bounds h z (act ξ.mat z)).2
  have h5 : 0 ≤ frobSq ξ.mat := LinearizedUpdatesAux.frobSq_nonneg _
  have h6 := betaRel_pos hV
  have h7 : frobSq ξ.mat ≤ 4 * inner ℝ (Lstar V ξ) ξ := by
    have := mul_nonneg h.pos.le (add_nonneg (sq_nonneg ‖ξ.vec‖) (div_nonneg h5 zero_le_four))
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h7 h6.le]

/-- Proof of Theorem 6.1: `Q_⋆(u, X) - α_⋆ ‖(u, X)‖_⋆²` equals
`E[(u + ½XZ)ᵀ (∇²V(Z) - α_⋆ I) (u + ½XZ)] + ¼ (1 - α_⋆) ‖X‖_F²`. -/
theorem quadratic_sub_alpha (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    inner ℝ (Lstar V ξ) ξ - alphaRel V 1 * ‖ξ‖ ^ 2 =
      (∫ z, inner ℝ (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)
        (act (hess V z - alphaRel V 1 • 1) (ξ.vec + act ((2⁻¹ : ℝ) • ξ.mat) z)) ∂stdG d) +
      (1 - alphaRel V 1) / 4 * frobSq ξ.mat := by
  have h := LocalConvergenceAux.normalized hV
  have e : ∀ z w : Vec d, inner ℝ w (act (hess V z - alphaRel V 1 • 1) w) =
      inner ℝ w (act (hess V z) w) - alphaRel V 1 * ‖w‖ ^ 2 := fun z w => by
    rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, ← inner_sub_right]
    simp [act]
  simp_rw [e]
  rw [integral_sub (LocalSpectralAux.integrable_form h _ _ _ _) ((ExpansionAux.integrable_affine_sq _ _).const_mul _),
    integral_const_mul, integral_norm_sq_affine, LocalSpectralAux.Lstar_inner h ho,
    Tan.trace_mul_self, Tan.norm_sq]
  have h2 : frobSq ((2⁻¹ : ℝ) • ξ.mat) = frobSq ξ.mat / 4 := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2]; ring

/-- Proof of Lemma D.3: with `S = C^{1/2}`, `Δ(m, C) = E[V(m + SZ) - V(Z)] - log det S`, and this is at
least `Tr(S - I) - log det S + ½ α_⋆ (‖m‖² + ‖S - I‖_F²)`. -/
theorem gap_formula (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {a : Param d}
    (ha : a.2.PosDef) :
    gap V (0, 1) a = (∫ z, (V (a.1 + act (CFC.sqrt a.2) z) - V z) ∂stdG d)
        - Real.log (CFC.sqrt a.2).det ∧
      (CFC.sqrt a.2 - 1).trace - Real.log (CFC.sqrt a.2).det
        + alphaRel V 1 / 2 * (‖a.1‖ ^ 2 + frobSq (CFC.sqrt a.2 - 1)) ≤ gap V (0, 1) a := by
  have h := LocalConvergenceAux.normalized hV
  obtain ⟨c, hc⟩ := objective_eq_energy h
  have hs : (CFC.sqrt a.2).IsHermitian := (sqrt_posDef ha).isHermitian
  obtain ⟨hpos, htr, hfr, -, -, hdet⟩ := LocalGapAux.spectral ha hs
  have hlog : Real.log (CFC.sqrt a.2).det = Real.log a.2.det / 2 := by
    rw [(KLAux.det_sqrt ha).2, Real.log_pow]; norm_num
  have hSS : CFC.sqrt a.2 * (CFC.sqrt a.2)ᵀ = a.2 := by rw [sqrt_transpose, sqrt_mul_sqrt ha]
  have e1 := ExpansionAux.integral_law hV.contDiff.continuous a.1 (CFC.sqrt a.2)
  rw [hSS, Prod.mk.eta] at e1
  have i2 : Integrable V (stdG d) := by
    simpa [HessianVariationAux.act_one] using ExpansionAux.integrable_V h 0 1
  constructor
  · rw [gap, hc _ ha, hc _ ho.posDef, energy, energy, LocalSpectralAux.law_std,
      integral_sub (ExpansionAux.integrable_V h _ _) i2, hlog, e1]
    simp
    ring
  · refine le_trans (le_of_eq ?_) (gap_lower hV ho ha hs)
    rw [Matrix.trace_sub, htr, hfr, hlog, hdet]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring

/-! ## Further steps in the proofs of Proposition D.5, Corollary 6.6 and Theorem 6.1 -/

/-- Proof of Proposition D.5: with `p = ∇_⋆ℰ(a)`, on the ball of radius `R` around `a⋆`,
`Δ(a) ≤ ⟨p, a - a⋆⟩_⋆ - ⅜ γ_⋆ ‖a - a⋆‖_⋆² ≤ 2 / (3 γ_⋆) ‖p‖_⋆²`, `‖grad ℰ(a)‖²_a ≥ (49/64) ‖p‖_⋆²` and
`‖p‖_⋆ ≤ (5/4) Λ_⋆ ‖a - a⋆‖_⋆`. -/
theorem ball_gradient_bounds (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) {ξ p : Tan d}
    (h : ‖ξ‖ ≤ gammaStar V / (256 * betaRel V 1)) (hp : p = gradient (objT V) ξ) :
    gap V (0, 1) ξ.param ≤ inner ℝ p ξ - 3 / 8 * gammaStar V * ‖ξ‖ ^ 2 ∧
      inner ℝ p ξ - 3 / 8 * gammaStar V * ‖ξ‖ ^ 2 ≤ 2 / (3 * gammaStar V) * ‖p‖ ^ 2 ∧
      49 / 64 * ‖p‖ ^ 2 ≤ gradNormSq V ξ.param ∧ ‖p‖ ≤ 5 / 4 * lambdaStar V * ‖ξ‖ := by
  obtain ⟨h1, h2, -, -⟩ := radius_eq hV ho
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hR := (norm_nonneg ξ).trans h
  set R := gammaStar V / (256 * betaRel V 1)
  have hpg : p = grad V ξ := by rw [hp, (objT_gradient hV (posDef h (by linarith))).gradient]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t1 := (abs_le.1 (objT_near hV ho (by linarith) h (y := 0) (by simpa using hR))).1
    have t2 := (Lstar_rayleigh hV ho ξ).1
    rw [zero_sub, map_neg, inner_neg_neg, norm_neg, inner_neg_right, h2, ← hpg] at t1
    rw [gap_param]
    linarith
  · have t := real_inner_le_norm p ξ
    have e : 2 / (3 * gammaStar V) * ‖p‖ ^ 2 - (‖p‖ * ‖ξ‖ - 3 / 8 * gammaStar V * ‖ξ‖ ^ 2) =
        2 / (3 * gammaStar V) * (‖p‖ - 3 / 4 * gammaStar V * ‖ξ‖) ^ 2 := by field_simp; ring
    have : 0 ≤ 2 / (3 * gammaStar V) * (‖p‖ - 3 / 4 * gammaStar V * ‖ξ‖) ^ 2 := by positivity
    linarith
  · have t := (gradNormSq_near hV (h.trans h1) (by norm_num)).1
    rw [← hpg] at t
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans t
    norm_num
  · have g1 := grad_near hV ho (by linarith) (x := 0) (by simpa using hR) h
    rw [grad_zero hV ho, sub_zero, sub_zero, h2, ← hpg] at g1
    have g2 := norm_le_norm_add_norm_sub' p (Lstar V ξ)
    nlinarith [Lstar_norm_le hV ho ξ, norm_nonneg ξ]

/-- Proof of Proposition D.5: on the sublevel set, with `Δt = (2 Λ_⋆)⁻¹`, every eigenvalue `z` of
`S = C^{1/2} (H - C⁻¹) C^{1/2}` satisfies `Δt |z| ≤ 1/8` and `8/13 ≤ φ_s(z) ≤ 8/7`. -/
theorem stepPhi_bounds (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {c₀ τ : ℝ}
    (hc : c₀ ≤ 2⁻¹ ^ 24) (hτ : τ = (2 * lambdaStar V)⁻¹) {a : Param d} (ha : a.2.PosDef)
    (h : gap V (0, 1) a ≤ c₀ * localThreshold V) {S : Mat d}
    (hS : S = CFC.sqrt a.2 * (meanHess V a - a.2⁻¹) * CFC.sqrt a.2) {z : ℝ} (hz : z ∈ spectrum ℝ S) :
    τ * |z| ≤ 1 / 8 ∧ 8 / 13 ≤ stepPhi u τ z ∧ stepPhi u τ z ≤ 8 / 7 := by
  obtain ⟨hγ, hγ1, hΛ⟩ := gammaStar_le_one hV ho
  have hR := (radius_eq hV ho).1
  set ξ := Tan.ofParam a with hξ
  have ea : ξ.param = a := param_ofParam ha
  have hn : ‖ξ‖ ≤ gammaStar V / (256 * betaRel V 1) / 3 := sublevel_subset_ball hV ho hc ha h
  have hn0 := norm_nonneg ξ
  have hnR : ‖ξ‖ ≤ gammaStar V / (256 * betaRel V 1) := by linarith
  have hC := (hessian_band hV ho hnR).2
  obtain ⟨-, -, -, hp⟩ := ball_gradient_bounds hV ho hnR rfl
  rw [(objT_gradient hV (by rw [ea]; exact ha)).gradient] at hp
  have hτΛ : τ * lambdaStar V = 1 / 2 := by rw [hτ]; field_simp
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 2 := by nlinarith
  -- the eigenvalue against the Frobenius norm
  have hzS : z ^ 2 ≤ frobSq S := by
    have hSs : S.IsSymm := by
      obtain ⟨α, β, hN⟩ := LinearizedUpdatesAux.normalized hV
      rw [hS, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
        sqrt_transpose, (meanHess_isSymm hN a).eq, (posDef_isSymm ha.inv).eq, Matrix.mul_assoc]
    have hH : S.IsHermitian := by
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hz
    have e : act S (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i :=
      WithLp.ofLp_injective 2 (hH.mulVec_eigenvectorBasis i)
    have := act_norm_sq_le S (hH.eigenvectorBasis i)
    rwa [e, norm_smul, hH.eigenvectorBasis.orthonormal.1 i, mul_one, one_pow, mul_one,
      Real.norm_eq_abs, sq_abs] at this
  have hx : (τ * |z|) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have f1 := (frobSq_conj (ea ▸ ha) (by norm_num) (by norm_num) hC.1 hC.2 (grad V ξ).mat).2
    have hg : (grad V ξ).mat = meanHess V a - a.2⁻¹ := by rw [grad_mat hV (by rw [ea]; exact ha), ea]
    rw [hg, ea, ← hS, ← hg] at f1
    have f2 := frobSq_le (grad V ξ)
    have f3 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have f4 : z ^ 2 ≤ (9 / 8) ^ 2 * (2 * (5 / 4 * lambdaStar V * ‖ξ‖) ^ 2) := by linarith
    calc (τ * |z|) ^ 2 = τ ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ τ ^ 2 * ((9 / 8) ^ 2 * (2 * (5 / 4 * lambdaStar V * ‖ξ‖) ^ 2)) := by gcongr
      _ = (τ * lambdaStar V) ^ 2 * (2025 / 512) * ‖ξ‖ ^ 2 := by ring
      _ ≤ _ := by rw [hτΛ]; nlinarith [sq_nonneg ‖ξ‖]
  have hx' : τ * |z| ≤ 1 / 8 := (abs_le_of_sq_le_sq' hx hn0).2.trans (by linarith)
  have hxa : |τ * z| ≤ 1 / 8 := by rwa [abs_mul, abs_of_pos hτ0]
  obtain ⟨x1, x2⟩ := abs_le.1 hxa
  refine ⟨hx', ?_⟩
  cases u
  · simp only [stepPhi]
    split_ifs with h0
    · norm_num
    · have hne : τ * z ≠ 0 := mul_ne_zero hτ0.ne' h0
      have h5 := Real.abs_exp_sub_one_sub_id_le (x := -(τ * z)) (by rw [abs_neg]; linarith)
      have h6 : |(1 - Real.exp (-(τ * z))) / (τ * z) - 1| ≤ 1 / 8 := by
        rw [div_sub_one hne, abs_div, div_le_iff₀ (abs_pos.2 hne)]
        rw [show 1 - Real.exp (-(τ * z)) - τ * z = -(Real.exp (-(τ * z)) - 1 - -(τ * z)) by ring,
          abs_neg]
        refine h5.trans ?_
        rw [neg_sq, ← sq_abs, sq]
        gcongr
      obtain ⟨h7, h8⟩ := abs_le.1 h6
      constructor <;> linarith
  · simp only [stepPhi]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Proof of Corollary 6.6: a step is stable exactly when `Δt λ < 2` for every eigenvalue `λ` of the
linearized generator. -/
theorem stable_iff (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (u : Update) {τ : ℝ}
    (hτ : 0 < τ) : specRad (linUpdate u V τ) < 1 ↔
      ∀ c, Module.End.HasEigenvalue (updateGen u V τ) c → τ * c < 2 := by
  obtain ⟨hsp, ⟨c₀, hc₀, -⟩, -⟩ := LocalDeficitAux.gen_spectrum hV ho u hτ
  have hγ := (gammaStar_le_one hV ho).1
  constructor
  · intro hs c hc
    have := (abs_lt.1 ((LocalDeficitAux.abs_le_specRad (LocalDeficitAux.sub_eigen hc)).trans_lt hs)).1
    linarith
  · intro H
    obtain ⟨c, hc, hs⟩ := specRad_mem hV ho u hτ
    rw [hs, abs_lt]
    have h1 := LocalDeficitAux.eigen_sub hτ.ne' hc
    have h2 := H _ h1
    have h3 := (hsp _ h1).1
    rw [mul_div_cancel₀ _ hτ.ne'] at h2
    have h4 : 0 < (1 - c) / τ := pos_of_mul_pos_left (hγ.trans_le h3) (by linarith)
    have h5 : 0 < 1 - c := (div_pos_iff_of_pos_right hτ).1 h4
    constructor <;> linarith

namespace LocalComplementsAux

theorem root_bound {x : ℝ} (h : |x| ≤ 1) : |√(1 + x) - (1 + x / 2 - x ^ 2 / 8)| ≤ |x| ^ 3 := by
  have h1 := (abs_le.1 h).1
  have h0 : 0 ≤ 1 + x := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = √(1 + x) - 1 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t + 1 := by rw [ht]; simp
  have hx : x = t * (t + 2) := by
    have := Real.sq_sqrt h0
    rw [show √(1 + x) = t + 1 by rw [ht]; ring] at this
    linarith
  have hle : |t| ≤ |x| := by
    rw [hx, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg t) ((le_abs_self (t + 2)).trans' (by linarith))
  have e : √(1 + x) - (1 + x / 2 - x ^ 2 / 8) = t ^ 3 / 2 + t ^ 4 / 8 := by
    rw [show √(1 + x) = t + 1 by rw [ht]; ring, hx]; ring
  rw [e]
  calc _ ≤ |t| ^ 3 / 2 + |t| ^ 4 / 8 := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_div, abs_div, abs_pow, abs_pow]; norm_num
    _ ≤ |x| ^ 3 / 2 + |x| ^ 4 / 8 := by gcongr
    _ ≤ |x| ^ 3 := by
        have : |x| ^ 4 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) h (by norm_num)
        have := pow_nonneg (abs_nonneg x) 3
        linarith

end LocalComplementsAux

omit [NeZero d] in
/-- Proof of Theorem 6.1: `C_ε^{1/2} = I + ½ ε X - ⅛ ε² X² + o(ε²)` for `C_ε = I + ε X`. -/
theorem sqrt_expansion (ξ : Tan d) (i j : Fin d) :
    (fun ε : ℝ => (CFC.sqrt (ε • ξ).param.2 -
      (1 + (ε / 2) • ξ.mat - (ε ^ 2 / 8) • (ξ.mat * ξ.mat)) : Mat d) i j) =o[𝓝 0] fun ε => ε ^ 2 := by
  have hX : ξ.mat.IsSymm := ξ.mat_transpose
  obtain ⟨U, w, h1, h2, h3⟩ := exists_diag hX
  have hr : ∀ k, (fun ε : ℝ => √(1 + ε * w k) - (1 + ε / 2 * w k - ε ^ 2 / 8 * w k ^ 2)) =o[𝓝 0]
      fun ε => ε ^ 2 := fun k => by
    have hO : (fun ε : ℝ => √(1 + ε * w k) - (1 + ε / 2 * w k - ε ^ 2 / 8 * w k ^ 2)) =O[𝓝 0]
        fun ε => ε ^ 3 := by
      refine IsBigO.of_bound (|w k| ^ 3) ?_
      have hsm : ∀ᶠ ε : ℝ in 𝓝 0, |ε * w k| < 1 :=
        ((by fun_prop : Continuous fun ε : ℝ => |ε * w k|).tendsto' 0 0 (by simp)).eventually_lt_const
          one_pos
      filter_upwards [hsm] with ε hε
      rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, ← mul_pow, ← abs_mul, mul_comm (w k)]
      have hb := root_bound hε.le
      rwa [show ε / 2 * w k = ε * w k / 2 by ring,
        show ε ^ 2 / 8 * w k ^ 2 = (ε * w k) ^ 2 / 8 by ring]
    exact hO.trans_isLittleO (isLittleO_pow_pow (by norm_num))
  have hs := IsLittleO.sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    (hr k).const_mul_left (U i k * U j k)
  refine hs.congr' ?_ EventuallyEq.rfl
  have hp : ∀ᶠ ε : ℝ in 𝓝 0, ∀ k, 0 ≤ 1 + ε * w k := eventually_all.2 fun k =>
    ((by fun_prop : Continuous fun ε : ℝ => 1 + ε * w k).tendsto' 0 1 (by simp)).eventually_const_le
      one_pos
  filter_upwards [hp] with ε hε
  have e1 : (ε • ξ).param.2 = dg U fun k => 1 + ε * w k := by
    rw [← one_add_dg h1, ← dg_smul, dg, ← h3]; rfl
  have e2 : 1 + (ε / 2) • ξ.mat - (ε ^ 2 / 8) • (ξ.mat * ξ.mat) =
      dg U fun k => 1 + ε / 2 * w k - ε ^ 2 / 8 * w k ^ 2 := by
    rw [h3, dg_mul h2, dg_smul, dg_smul, one_add_dg h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.diagonal_sub]
    simp only [sq]
  rw [e1, sqrt_diag h2 hε, e2, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
    Matrix.mul_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

omit [NeZero d] in
/-- Proof of Theorem 6.1: `E[∇V(Z)ᵀ X² Z] = ‖X‖_F²` by Gaussian integration by parts. -/
theorem gradient_square_moment (hV : UniformCurvature V) (ho : IsOptimal V (0, 1)) (ξ : Tan d) :
    ∫ z, inner ℝ (gradient V z) (act (ξ.mat * ξ.mat) z) ∂stdG d = frobSq ξ.mat := by
  obtain ⟨α, β, h⟩ := LocalSpectralAux.normalized hV
  have h1 := integral_gradient_pairing h 0 0 1 (ξ.mat * ξ.mat)
  simp only [zero_add, HessianVariationAux.act_one, Matrix.transpose_one, Matrix.mul_one,
    (LocalSpectralAux.stationary h ho).2.2, Matrix.transpose_mul, ξ.mat_transpose, inner_zero_right,
    neg_zero, Tan.trace_mul_self] at h1
  exact h1

end FisherRaoGVI
