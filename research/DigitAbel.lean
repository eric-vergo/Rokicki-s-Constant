/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitProfileTargets

/-! # An Abel estimate from the prefix density -/

open Filter Topology Real Finset
namespace RokickiConstant

noncomputable def prefixError (n : ℕ) : ℝ :=
  (∑ k ∈ range n, (rokickiDigit k : ℝ)) - n/2

noncomputable def errorSeries (z : ℂ) : ℂ :=
  ∑' n, (prefixError n : ℂ)*z^n

private theorem prefix_bound (h : halfDigitMean) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |prefixError n| ≤ ε*n+B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε he)
  refine ⟨N,by positivity,fun n ↦ ?_⟩
  unfold prefixError
  by_cases hn : N < n
  · have hh := hN n hn.le
    rw [Real.dist_eq,abs_lt] at hh
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨hl,hu⟩ := hh
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hp] at hl
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hp] at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hle : (n:ℝ) ≤ N := by exact_mod_cast le_of_not_gt hn
    have hb : (∑ k ∈ range n, (rokickiDigit k : ℝ)) ≤ n := by
      calc
        _ ≤ ∑ _k ∈ range n, (1:ℝ) := sum_le_sum fun i _ ↦ by exact_mod_cast rokickiDigit_le_one i
        _ = _ := by simp
    have hp : 0 ≤ (∑ k ∈ range n, (rokickiDigit k : ℝ)) := by positivity
    have he' : 0 ≤ ε*n := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem error_majorant {z : ℂ} (hz : ‖z‖ < 1) {ε B : ℝ}
    (hb : ∀ n : ℕ, |prefixError n| ≤ ε*n+B) :
    Summable (fun n : ℕ ↦ (prefixError n : ℂ)*z^n) ∧
    ‖errorSeries z‖ ≤ ε * (‖z‖/(1-‖z‖)^2) + B * (1-‖z‖)⁻¹ := by
  have hr : ‖‖z‖‖ < 1 := by simpa using hz
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left ε).add
    ((hasSum_geometric_of_norm_lt_one hr).mul_left B)
  have hle (n : ℕ) : ‖(prefixError n : ℂ)*z^n‖ ≤ ε*(n*‖z‖^n)+B*‖z‖^n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hb n) (by positivity)
  have hf := Summable.of_norm_bounded hs.summable hle
  exact ⟨hf,(norm_tsum_le_tsum_norm hf.norm).trans
    ((hf.norm.tsum_le_tsum hle hs.summable).trans_eq hs.tsum_eq)⟩

theorem digit_abel (h : halfDigitMean) {z : ℂ} (hz : ‖z‖ < 1) :
    digitSeries z = z / (2*(1-z)) + (1-z)*errorSeries z := by
  obtain ⟨B,_,hb⟩ := prefix_bound h (show (0:ℝ) < 1 by norm_num)
  have hs := (error_majorant hz hb).1
  have hg := (summable_geometric_of_norm_lt_one hz).mul_left (z/2)
  have hd := (summable_digitSeries_iff z).mpr hz
  have hstep (n : ℕ) : (prefixError (n+1) : ℂ)*z^(n+1) =
      z*((prefixError n : ℂ)*z^n) + (rokickiDigit n : ℂ)*z^(n+1) - z/2*z^n := by
    simp only [prefixError,sum_range_succ,pow_succ]
    push_cast
    ring
  have ht := hs.tsum_eq_zero_add
  simp only [prefixError,range_zero,sum_empty,Nat.cast_zero,zero_div,sub_self,
    Complex.ofReal_zero,pow_zero,zero_mul,zero_add] at ht
  change errorSeries z = ∑' n : ℕ, (prefixError (n+1) : ℂ)*z^(n+1) at ht
  simp_rw [hstep] at ht
  rw [((hs.mul_left z).add hd).tsum_sub hg,(hs.mul_left z).tsum_add hd,
    hs.tsum_mul_left,(summable_geometric_of_norm_lt_one hz).tsum_mul_left,
    tsum_geometric_of_norm_lt_one hz] at ht
  change errorSeries z = z*errorSeries z + digitSeries z - _ at ht
  simp only [div_eq_mul_inv,mul_inv_rev] at ht ⊢
  linear_combination -ht

theorem small_error_series (h : halfDigitMean) {α : Type*} {l : Filter α} {z : α → ℂ}
    (hr : Tendsto (fun a ↦ ‖z a‖) l (𝓝[<] 1)) :
    Tendsto (fun a ↦ ((1-‖z a‖ : ℝ) : ℂ)^2 * errorSeries (z a)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,_,hb⟩ := prefix_bound h (half_pos he)
  have ht : Tendsto (fun a ↦ ε/2 * ‖z a‖ + B*(1-‖z a‖)) l (𝓝 (ε/2)) := by
    have hh := tendsto_nhdsWithin_iff.mp hr |>.1
    simpa using (hh.const_mul (ε/2)).add ((hh.const_sub 1).const_mul B)
  filter_upwards [ht.eventually (gt_mem_nhds (half_lt_self he)),
    (tendsto_nhdsWithin_iff.mp hr).2] with a ha hz
  change ‖z a‖ < 1 at hz
  rw [dist_zero_right,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hz.le)]
  apply lt_of_le_of_lt _ ha
  apply le_trans (mul_le_mul_of_nonneg_left (error_majorant hz hb).2 (sq_nonneg _))
  have hn := (sub_pos.mpr hz).ne'
  field_simp
  exact le_of_eq (by ring)

end RokickiConstant
