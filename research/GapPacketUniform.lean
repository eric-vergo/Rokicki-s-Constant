/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketSieve
import research.GapWheelTargets

/-! # Uniform truncation of spans and exceptional prime differences -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg ErdosTailOrbit

private theorem offset_bound (i h : ℕ) :
    (primeOffset i h : ℝ) ≤ 2^h * gapTail i := by
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [primeOffset, Nat.cast_sub (hm.monotone (Nat.le_add_right i h))]
  exact GapWheelTargets.spanBound_proof i h _ le_rfl

theorem wide_packet_rare (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2*N)).filter fun i ↦ ⌊K*log N⌋₊ < primeOffset i h).card : ℝ) ≤ ε*N := by
  let K := 2^h*2/ε
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  have ht := shellTailLaw_proof (fun _ ↦ 0) (by simp)
  filter_upwards [ht.eventually_le_const (by norm_num : (1:ℝ)<2),
    eventually_gt_atTop 1] with N hu hn
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  let S := (Ico N (2*N)).filter fun i ↦ ⌊K*log N⌋₊ < primeOffset i h
  have hs (i) (hi : i ∈ S) : K*log N ≤ 2^h * gapTail i :=
    ((Nat.lt_of_floor_lt (mem_filter.mp hi).2).le).trans (offset_bound i h)
  have hg : ∑ i ∈ Ico N (2*N), gapTail i ≤ 2*(N*log N) := by
    simpa using (sum_terminal N 0).trans_le ((div_le_iff₀ (by positivity)).mp hu)
  have hc := sum_le_sum hs
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hc
  apply le_of_mul_le_mul_right _ (show 0 < K*log N by positivity)
  refine hc.trans ((mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ ↦ (gapTail_positive i).le)).trans hg)
      (by positivity : 0 ≤ (2:ℝ)^h)).trans_eq ?_)
  unfold K
  field_simp

open Classical in
theorem uncontrolled_rare (h : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2*N)).filter fun i ↦ ¬controlled h ⌊K*log N⌋₊ R i).card : ℝ) ≤ ε*N := by
  obtain ⟨C,hC,hb⟩ := bad_anchor_bound
  let R := max 1 (((h:ℝ)+1)*C*K/ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hr := zero_lt_one.trans_le hR
  refine ⟨R,hR,?_⟩
  filter_upwards [hb,eventually_ge_atTop h,eventually_gt_atTop 1] with N hN hh hn
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  let H := ⌊K*log N⌋₊
  have hu := (hN H R hr).trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_pos hK hx).le) (by positivity))
  refine (Nat.cast_le.mpr (uncontrolled_count N h H hh R)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ (show 0 < R*log N by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (h:ℝ)+1)).trans ?_
  have ht := (div_le_iff₀ hε).mp (show ((h:ℝ)+1)*C*K/ε ≤ R from le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ N*log N by positivity)]

theorem controlled_rare (t : ℕ) {K R ε : ℝ} (hK : 0 < K) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ S I : Finset ℕ,
      (S.card : ℝ) ≤ δ * log N → I ⊆ Ico N (2*N) →
      (∀ i ∈ I, primeOffset i (t+1) ≤ ⌊K*log N⌋₊) →
      (∀ i ∈ I, controlled (t+1) ⌊K*log N⌋₊ R i) →
      (∀ i ∈ I, blockNumerator i (t+1) ∈ S) → (I.card : ℝ) ≤ ε*N := by
  obtain ⟨C,hC,hc⟩ := controlled_count t
  have hr := zero_lt_one.trans_le hR
  let δ := ε / ((K+1)^t * (C*R^((t+1+1)^2)))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [hc,(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    1] with N hN hx S I hs hi hb he hp
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  have hH : (⌊K*log N⌋₊:ℝ) + 1 ≤ (K+1)*log N := by
    linarith [Nat.floor_le (mul_pos hK hx').le]
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ (t+1) by positivity)
  refine (hN _ R hR S I hi hb he hp).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hH t) hs (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  unfold δ
  rw [mul_pow, pow_succ (log N)]
  field_simp

end RokickiConstant.GapCarry
