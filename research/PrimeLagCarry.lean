/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCarryCount
import research.PrimeLagApproxTargets

/-! # Uniform tests on multiples of the reading and its approximants -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.MarkedMoments.Lag.Add

private theorem buffer (h : primeLagNearLinearLaw) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ 1 → ∃ i ∈ Ico (2*n) (4*n), rokickiDigit i = a := by
  obtain ⟨c, hc, hs⟩ := h 1 zero_lt_one
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ ↦ by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually (hs 0 le_rfl), eventually_gt_atTop 0] with n hn hn₀ a ha
  have hu := hn 1 one_pos (by simp) a ha
  have hp : 0 < lagCount (2*n) 1 a := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at hu
    exact (not_lt_of_ge hu) (by positivity)
  obtain ⟨i, hi⟩ := card_pos.mp hp
  rw [mem_filter, mem_Ico] at hi
  exact ⟨i, mem_Ico.mpr (by omega), hi.2.1⟩

private theorem absorb (A ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ (log n)^A → (d:ℝ)^(1+ε) ≤ c/2 * n := by
  have ht : Tendsto (fun n : ℕ ↦ (log n)^(A*(1+ε)) / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (A*(1+ε)) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_le_const (by positivity : 0 < c/2), eventually_ge_atTop 1]
    with n hn hn₀ d hd
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn₀)
  rw [Real.rpow_mul hl] at hn
  exact (Real.rpow_le_rpow (by positivity) hd (by positivity)).trans
    ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hn)

theorem digitLaw_of_pairs (h : primeLagNearLinearLaw) : digitLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA,buffer h,absorb A ε c hε hc] with n hn hb hm d hd hu y hy a ha
  have hg : (lagCount n d a : ℝ) ≤ occurrences y n a + (1:ℝ) := by
    exact_mod_cast finiteLaw_proof n d hb y hy a ha
  linarith only [hn d hd hu a ha,hm d hu,
    mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (d:ℝ)^(1+ε))]

theorem rationalLaw_of_digits (h : digitLaw) : rationalLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA] with n hn d hd hu u D hD he
  refine hn d hd hu _ ?_
  have hs' : (2:ℝ)^(4*n) * (2^d+1) ≤ (D:ℝ)^2 := by exact_mod_cast hD
  have hp : 0 < (D:ℝ)^2 := lt_of_lt_of_le (by positivity) hs'
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^d+1), abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
  exact hs'

end RokickiConstant.MarkedMoments.Lag.Add

#print axioms RokickiConstant.MarkedMoments.Lag.Add.digitLaw_of_pairs
#print axioms RokickiConstant.MarkedMoments.Lag.Add.rationalLaw_of_digits
