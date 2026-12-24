module

public import FisherRaoGVI.Objective

/-! # Equation (2.8): the local expansion of the KL divergence -/

@[expose] public section

open Filter Topology Asymptotics InformationTheory
open scoped Matrix MatrixOrder

namespace FisherRaoGVI

variable {d : ℕ}

namespace KLExpansionAux

/-- `log det (I + W)` and the norm of `W` through the eigenvalues of `W`. -/
theorem exists_eigen {C U : Mat d} (hC : C.PosDef) (hU : U.IsSymm) : ∃ w : Fin d → ℝ,
    frobSq ((CFC.sqrt C)⁻¹ * U * (CFC.sqrt C)⁻¹) = ∑ i, w i ^ 2 ∧
    (C⁻¹ * U).trace = ∑ i, w i ∧
    ∀ e : ℝ, (C + e • U).det = C.det * ∏ i, (1 + e * w i) ∧
      ((∀ i, 0 < 1 + e * w i) → (C + e • U).PosDef) := by
  have hR := sqrt_posDef hC
  have hd := hR.det_pos.ne'.isUnit
  have hs := OptimumAux.sqrt_transpose hC
  have hW : ((CFC.sqrt C)⁻¹ * U * (CFC.sqrt C)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hs,
      hU.eq, Matrix.mul_assoc]
  obtain ⟨Q, w, h1, h2, h3⟩ := exists_diag hW
  have hUW : U = CFC.sqrt C * ((CFC.sqrt C)⁻¹ * U * (CFC.sqrt C)⁻¹) * CFC.sqrt C := by
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  refine ⟨w, by rw [h3, frobSq_diag h2], ?_, fun e => ?_⟩
  · rw [← trace_diag h2, ← h3, Matrix.trace_mul_comm _ (CFC.sqrt C)⁻¹, ← Matrix.mul_assoc,
      ← Matrix.mul_inv_rev, sqrt_mul_sqrt hC]
  · have e1 : C + e • U = CFC.sqrt C * RetractionAux.dg Q (fun i => 1 + e * w i) * CFC.sqrt C := by
      have : RetractionAux.dg Q (fun i => 1 + e * w i) =
          1 + e • ((CFC.sqrt C)⁻¹ * U * (CFC.sqrt C)⁻¹) := by
        rw [h3, RetractionAux.dg_smul, ← RetractionAux.dg_one h1, ← sub_eq_iff_eq_add',
          RetractionAux.dg_sub]
        simp
      rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, sqrt_mul_sqrt hC, Matrix.mul_smul,
        Matrix.smul_mul, ← hUW]
    refine ⟨?_, fun hw => ?_⟩
    · rw [e1, Matrix.det_mul, Matrix.det_mul, RetractionAux.dg_det h1, (KLAux.det_sqrt hC).2]
      ring
    · have := KappaAux.posDef_conj hd (RetractionAux.dg_posDef h1 h2 hw)
      rwa [hs, ← e1] at this

theorem scalar_bound {x : ℝ} (h : |x| ≤ 1 / 2) : |x - Real.log (1 + x) - x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  have h2 : 0 ≤ |x| ^ 3 := by positivity
  rw [abs_neg, le_div_iff₀ (by linarith)] at h1
  have h3 : |x - Real.log (1 + x) - x ^ 2 / 2| =
      |∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 - -x)| := by
    rw [← abs_neg]
    congr 1
    norm_num [Finset.sum_range_succ]
    ring
  rw [h3]
  nlinarith [abs_nonneg (∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 - -x))]

end KLExpansionAux

open KLExpansionAux

/-- (2.8): `KL(ρ_{a+εξ} ‖ ρ_a) = ε² ‖ξ‖²_a / 2 + O(ε³)`. -/
theorem klDiv_expansion {a : Param d} (ha : a.2.PosDef) (u : Vec d) {U : Mat d} (hU : U.IsSymm) :
    (fun ε : ℝ => (klDiv (law (a.1 + ε • u, a.2 + ε • U)) (law a)).toReal
      - ε ^ 2 / 2 * metricSq a u U) =O[𝓝 0] fun ε => ε ^ 3 := by
  obtain ⟨w, h1, h2, h3⟩ := exists_eigen ha hU
  have hev : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, |e * w i| ≤ 1 / 2 := by
    refine eventually_all.2 fun i => ?_
    have : Tendsto (fun e : ℝ => |e * w i|) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun e : ℝ => |e * w i| := by fun_prop
      simpa using h.tendsto 0
    exact this.eventually_le_const (by norm_num)
  have hS : (0 : ℝ) < a.2.det := ha.det_pos
  refine IsBigO.of_bound (∑ i, |w i| ^ 3) ?_
  filter_upwards [hev] with e he
  have hpos (i) : 0 < 1 + e * w i := by linarith [(abs_le.1 (he i)).1]
  have hb := (h3 e).2 hpos
  have hdet : (a.2 + e • U).det / a.2.det = ∏ i, (1 + e * w i) := by rw [(h3 e).1]; field_simp
  rw [klDiv_law ha hb, metricSq, h1, add_sub_cancel_left, hdet, Real.log_prod fun i _ => (hpos i).ne',
    Matrix.mul_add, Matrix.nonsing_inv_mul _ hS.ne'.isUnit, Matrix.trace_add, Matrix.trace_one,
    Matrix.mul_smul, Matrix.trace_smul, h2, OptimumAux.act_smul, inner_smul_left, inner_smul_right]
  have e1 : (e * (e * inner ℝ u (act a.2⁻¹ u)) + (d + e • ∑ i, w i) - d
      - ∑ i, Real.log (1 + e * w i)) / 2 - e ^ 2 / 2 * (inner ℝ u (act a.2⁻¹ u) + (∑ i, w i ^ 2) / 2)
      = (∑ i, (e * w i - Real.log (1 + e * w i) - (e * w i) ^ 2 / 2)) / 2 := by
    simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, ← Finset.sum_div, smul_eq_mul]
    ring
  simp only [conj_trivial, Fintype.card_fin]
  rw [e1, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, div_le_iff₀ two_pos, Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (scalar_bound (he i)).trans_eq ?_
  rw [abs_mul, abs_pow]; ring

end FisherRaoGVI
