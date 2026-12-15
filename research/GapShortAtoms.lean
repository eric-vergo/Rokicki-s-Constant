/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapShortShell
import research.GapPairLifts
import research.GapRankWheel

/-! # Uniform atom bound after a single cut on total span -/

open Finset Real
namespace RokickiConstant.GapCarry
open PNT PrimeTupleSelberg PrimeGapDensity

theorem short_atom {N : ℕ} (hn : 1 < N) (hp : (allPrime (3*N):ℝ) ≤ 6*N*log N)
    {L : ℝ} (hl : 200 ≤ L) (he : log (log N) ≤ L) (hr : L^4 ≤ log N)
    {k : ℕ} (hk : 0 < k) (hu : (k:ℝ) ≤ L^2)
    {I : Finset ℕ} (hi : I ⊆ Ico N (2*N))
    (hb : ∀ i ∈ I, (primeOffset i (2*k):ℝ) ≤ L^4*log N)
    (w : Fin k → ℕ) (hw : ∀ i ∈ I, pairWord k i = w) :
    (I.card:ℝ)*log N^k ≤ N*L^(36*k) := by
  let H := ⌊L^4*log N⌋₊
  let J := I.image (packetTuple (2*k))
  let X := allPrime (3*N)
  let Q (T : Finset ℕ) (p : ℕ) := ∀ t ∈ T, (p+t).Prime
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ha : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le ha
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have h₀ : I.card ≤ ∑ T ∈ J, primeCount (Q T) X := by
    refine le_trans ?_ (primeCount_exists_le J Q X)
    unfold primeCount
    refine card_le_card_of_injOn allPrime ?_ hm.injective.injOn
    intro i h
    have := mem_Ico.mp (hi h)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨hm (by omega : i < 3*N), Nat.prime_nth_prime _,
      _,mem_image_of_mem (packetTuple (2*k)) h,packetTuple_prime i (2*k)⟩
  have h₁ (T) (hT : T ∈ J) :
      (primeCount (Q T) X:ℝ)*log N^(2*k) ≤ N*L^(31*k) := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp hT
    refine short_shell hn hp hl he hr hk hu _ (packetTuple_card ..) ?_
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact (Nat.cast_le.mpr ((offset_mono i).monotone
      (Nat.le_of_lt_succ (mem_range.mp hj)))).trans (hb i h)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀)
    (show 0 ≤ log N^(2*k) by positivity)
  rw [Nat.cast_sum,sum_mul] at h₂
  have h₃ := h₂.trans (sum_le_sum h₁)
  rw [sum_const,nsmul_eq_mul] at h₃
  have h₄ := pair_lifts (I := I) (H := H) {w} (fun i hi ↦ Nat.le_floor (hb i hi))
    (fun i hi ↦ mem_singleton.mpr (hw i hi))
  rw [card_singleton,Nat.cast_one,one_mul] at h₄
  have h₅ : (H:ℝ)+1 ≤ L^5*log N := by
    have hm := Nat.floor_le (show 0 ≤ L^4*log N by positivity)
    have hv : 1 ≤ L^4*log N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha)
      ((one_le_pow₀ ha).trans hr)
    unfold H
    linarith only [hm,hv,mul_le_mul_of_nonneg_right hl
      (show 0 ≤ L^4*log N by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  rw [mul_assoc,← pow_add,← two_mul]
  refine h₃.trans ((mul_le_mul_of_nonneg_right (h₄.trans (pow_le_pow_left₀ (by positivity)
    h₅ k)) (by positivity)).trans_eq ?_)
  rw [mul_pow,← pow_mul,show 36*k=5*k+31*k by omega,pow_add]
  ring

theorem span_loss {N : ℕ} (hn : 1 < N) (hp : (allPrime (3*N):ℝ) ≤ 6*N*log N)
    {L : ℝ} (hl : 200 ≤ L) (hr : L^4 ≤ log N)
    {k : ℕ} (hu : (k:ℝ) ≤ L^2) (I : Finset ℕ) (hi : I ⊆ Ico N (2*N))
    (hs : N ≤ 2*I.card) :
    let J := I.filter (fun i ↦ (primeOffset i (2*k):ℝ) ≤ L^4*log N)
    (I.card:ℝ) - J.card ≤ 24*I.card/L^2 := by
  let J := I.filter (fun i ↦ (primeOffset i (2*k):ℝ) ≤ L^4*log N)
  have ha : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le ha
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have he : 2*k ≤ N := by
    have hd : 2*(k:ℝ) ≤ N := by
      nlinarith [log_le_sub_one_of_pos (show 0 < (N:ℝ) by positivity),
        mul_le_mul_of_nonneg_right (show 2 ≤ L^2 by nlinarith) (sq_nonneg L)]
    exact_mod_cast hd
  have ht (i) (h : i ∈ I \ J) : L^4*log N ≤ (primeOffset i (2*k):ℝ) :=
    le_of_not_ge fun hb ↦ (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hb⟩)
  have h₁ : ∑ i ∈ I \ J, primeOffset i (2*k) ≤ (2*k)*allPrime (3*N) :=
    (sum_le_sum_of_subset (sdiff_subset.trans hi)).trans (primeOffset_sum N _ he)
  have h₂ := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,card_sdiff_of_subset (filter_subset _ _),
    Nat.cast_sub (card_le_card (filter_subset _ _))] at h₂
  have hw := h₂.trans (Nat.cast_le.mpr h₁)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hw
  have h₃ : (N:ℝ) ≤ 2*I.card := by exact_mod_cast hs
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤2 by norm_num))
    hp (Nat.cast_nonneg _) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < L^2*log N by positivity)
  linarith only [hw.trans h₄,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ L^2*log N by positivity)]

end RokickiConstant.GapCarry
