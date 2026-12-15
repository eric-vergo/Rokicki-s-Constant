/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorGridPrefix

/-! # Almost sure convergence from local second moments -/

open Finset Filter Topology MeasureTheory
open scoped ENNReal
namespace RokickiConstant.PrimeXor.Grid

theorem rowLaw_proof : rowLaw := by
  intro Ω _ μ _ Y A ha hm hb ho
  let f (ω : Ω) (L n) := Y L n ω
  let g (L q : ℕ) (ω) := probe (f ω) L q
  let z (L : ℕ) (ω) := total (f ω) L
  have hp (L i j) : Integrable (fun ω ↦ Y L i ω * Y L j ω) μ := by
    refine Integrable.of_bound (by fun_prop) ((A*L)^2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (hb _ _ _) (hb _ _ _) (abs_nonneg _) (by positivity)
  have hr (L i j) : (∫ ω, Y L i ω * Y L j ω ∂μ) ≤
      if j ∈ Icc (i-8*L) (i+8*L) then (A*L)^2 else 0 := by
    split
    · refine le_trans (integral_mono (hp L i j) (integrable_const ((A*L)^2)) ?_) ?_
      · intro ω
        refine (le_abs_self _).trans ?_
        rw [abs_mul,sq]
        exact mul_le_mul (hb _ _ _) (hb _ _ _) (abs_nonneg _) (by positivity)
      simp
    rename_i h
    simp only [mem_Icc] at h
    by_cases h' : i+8*L < j
    · exact (ho L i j h').le
    simp_rw [mul_comm (Y L i _)]
    exact (ho L j i (by omega)).le
  have he (L q ω) : g L q ω =
      (∑ i ∈ range (cut L q), ∑ j ∈ range (cut L q), Y L i ω * Y L j ω) /
        ((2:ℝ)^L)^2 := by
    unfold g probe f
    rw [div_pow,sq (∑ _ ∈ range _, _),sum_mul]
    simp only [mul_sum]
  have hi (L q) : Integrable (g L q) μ := by
    rw [show g L q = _ from funext (he L q)]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hp L i j).div_const _
  have hv (L q : ℕ) (hl : 0 < L) :
      ∫ ω, g L q ω ∂μ ≤ 17*A^2*(L:ℝ)^3 / (2:ℝ)^L := by
    simp_rw [he]
    rw [integral_div,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp L i j)]
    have hrow (i : ℕ) : ∫ ω, (∑ j ∈ range (cut L q), Y L i ω * Y L j ω) ∂μ ≤
        (17*L:ℝ)*(A*L)^2 := by
      rw [integral_finsetSum _ (fun j _ ↦ hp L i j)]
      refine (sum_le_sum (fun j _ ↦ hr L i j)).trans ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h : ((range (cut L q)).filter (· ∈ Icc (i-8*L) (i+8*L))).card ≤ 17*L := by
        refine (card_le_card (show _ ⊆ Icc (i-8*L) (i+8*L) from
          fun _ hi ↦ (mem_filter.mp hi).2)).trans ?_
        rw [Nat.card_Icc]
        omega
      exact_mod_cast h
    refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ hrow i) (by positivity)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    have hc : (cut L q:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (min_le_right _ _ : cut L q ≤ 2^L)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)).trans_eq (by field_simp)
  have hz (L ω) : 0 ≤ z L ω := total_nonneg _ _
  have hzi (L) : Integrable (z L) μ := integrable_finsetSum _ fun q _ ↦ hi L q
  have hzs : Summable (fun L ↦ ∫ ω, z L ω ∂μ) := by
    have hs : Summable (fun L : ℕ ↦ (L:ℝ)^5 * (1/2:ℝ)^L) :=
      summable_pow_mul_geometric_of_norm_lt_one 5 (by norm_num)
    refine Summable.of_nonneg_of_le (fun L ↦ integral_nonneg (hz L)) ?_ (hs.mul_left (17*A^2))
    intro L
    change (∫ ω, ∑ q ∈ range (L^2), g L q ω ∂μ) ≤ _
    rw [integral_finsetSum _ (fun q _ ↦ hi L q)]
    by_cases hL : L = 0
    · simp [hL]
    refine (sum_le_sum (fun q _ ↦ hv L q (Nat.pos_of_ne_zero hL))).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,one_div,inv_pow]
    ring
  have hzm (L) : Measurable (z L) := by unfold z total probe f; fun_prop
  have hu : ∫⁻ ω, ∑' L, ENNReal.ofReal (z L ω) ∂μ ≠ ∞ := by
    rw [lintegral_tsum (fun L ↦ (hzm L).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hzi _) (Eventually.of_forall (hz _))]
    exact hzs.tsum_ofReal_lt_top.ne
  filter_upwards [ae_lt_top (by fun_prop) hu] with ω hω
  have hsum := ENNReal.summable_toReal hω.ne
  simp only [ENNReal.toReal_ofReal (hz _ _)] at hsum
  exact prefix_limit (f ω) A ha (fun L n ↦ hb L n ω) hsum.tendsto_atTop_zero

end RokickiConstant.PrimeXor.Grid

#print axioms RokickiConstant.PrimeXor.Grid.rowLaw_proof
