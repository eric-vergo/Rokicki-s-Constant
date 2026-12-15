/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordCount
import research.GapPacketUniform

/-! # Sieve bound on a fixed collection of return times -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem word_return_bound {d h q H : ℕ} (hd : 0 < d) (hq : q*(h+1) ≤ H+d*h)
    {s K R ε : ℝ} (hs : s*((q+1:ℕ):ℝ) < ((q*(h+1):ℕ):ℝ))
    (hK : 0 < K) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L ≤ N, log N ≤ (2:ℝ)^L →
      ∀ S : Finset (Fin (h+1) → ℕ), (S.card:ℝ) ≤ (log N)^s →
      ∀ J ∈ separatedReturns H d h q, ∀ I ⊆ Ico N (2*N),
      (∀ i ∈ I, primeOffset i (H+d*h) ≤ ⌊K*log N⌋₊) →
      (∀ i ∈ I, controlled (H+d*h) ⌊K*log N⌋₊ R i) →
      (∀ i ∈ I, signatureWord L d h i ∈ S) →
      (∀ i ∈ I, ∀ j ∈ J, signatureWord L d h (i+(j.val+1)) ∈ S) →
      (I.card:ℝ) ≤ ε*N := by
  let B := H+d*h
  let u := q*(h+1)
  obtain ⟨C,hC,hc⟩ := controlled_tuple_count B
  obtain ⟨k,hk⟩ := exists_nat_gt K
  have hr := zero_lt_one.trans_le hR
  let A : ℝ := 2^B*k+1
  let a := A^u * (K+1)^(B-u) * (C*R^((B+1)^2))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,hl.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (sub_pos.mpr hs)).comp hl).eventually_ge_atTop (a/ε)]
    with N hN hx ha L hL hm S ht J hj I hi hb he hu hv
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  change a/ε ≤ (log N)^((u:ℝ)-s*((q+1:ℕ):ℝ)) at ha
  rw [rpow_sub hx',rpow_mul_natCast hx'.le,rpow_natCast,div_le_div_iff₀ hε
    (by positivity)] at ha
  have hH : (⌊K*log N⌋₊:ℝ) + 1 ≤ (K+1)*log N := by
    linarith [Nat.floor_le (mul_pos hK hx').le]
  have hk' : ⌊K*log N⌋₊ ≤ k*2^L := by
    have := (Nat.floor_le (mul_pos hK hx').le).trans (mul_le_mul hk.le hm hx'.le
      (Nat.cast_nonneg _))
    exact_mod_cast this
  have hn := word_tuple_count hd hj I S hk' (fun _ h ↦ hL.trans (mem_Ico.mp (hi h)).1)
    hb hu hv
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ B by positivity)
  refine (hN _ R hR I hi hb he).trans ?_
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) ht (q+1))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH (B-u))
      (by unfold A; positivity : 0 ≤ A^u)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (hn.trans hh) (by positivity :
    0 ≤ C*N*R^((B+1)^2))).trans ?_
  have h₀ : log N^B = log N^u * log N^(B-u) := by rw [← pow_add,Nat.add_sub_of_le hq]
  rw [h₀,mul_pow]
  have hp := mul_le_mul_of_nonneg_right ha (show 0 ≤ N * log N^(B-u) by positivity)
  unfold a at hp
  convert hp using 1 <;> ring

end RokickiConstant.GapCarry
