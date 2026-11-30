/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasTargets
import research.CrossBaseRunGrowth

/-! # Exact bounds for the real cross-base bias -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

private def primePrefix : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def prefixDigit (n : ℕ) : ℕ := if primePrefix[n]! % 4 = 3 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem prefixDigit_eq {n : ℕ} (hn : n < 24) : rokickiDigit n = prefixDigit n := by
  have hc : ∀ j : Fin 24, (primePrefix[j.val]!).Prime ∧
      Nat.count Nat.Prime (primePrefix[j.val]!) = j.val + 1 := by decide +kernel
  obtain ⟨hp, hi⟩ := hc ⟨n, hn⟩
  have he := Nat.nth_count hp
  rw [hi] at he
  simp only [rokickiDigit, prefixDigit, he]

private theorem prefix_eq (b : ℕ) (hb : 2 ≤ b) :
    (b : ℝ) ^ 24 * rokickiConstantBase b - expansionTail b rokickiDigit 24 =
      ((∑ j ∈ Finset.range 24, prefixDigit j * b ^ (24 - 1 - j) : ℕ) : ℝ) := by
  rw [rokickiConstantBase,
    pow_mul_tsum_sub_expansionTail hb (fun j ↦ (rokickiDigit_le_one j).trans_lt (by omega)) 24]
  push_cast
  exact Finset.sum_congr rfl fun j hj ↦ by rw [prefixDigit_eq (Finset.mem_range.mp hj)]

/-- The first 24 actual odd-prime digits bound both the binary and quartic readings. -/
theorem primePrefix_bounds :
    (11750764 : ℝ) ≤ 2 ^ 24 * rokickiConstant ∧ 2 ^ 24 * rokickiConstant ≤ 11750765 ∧
    75888050902096 ≤ 4 ^ 24 * rokickiConstantBase 4 ∧
    4 ^ 24 * rokickiConstantBase 4 ≤ 75888050902096 + 1 / 3 := by
  have hc : (∑ j ∈ Finset.range 24, prefixDigit j * 2 ^ (24 - 1 - j)) = 11750764 ∧
      (∑ j ∈ Finset.range 24, prefixDigit j * 4 ^ (24 - 1 - j)) = 75888050902096 := by decide +kernel
  have h₂ := prefix_eq 2 (by decide)
  have h₄ := prefix_eq 4 (by decide)
  rw [hc.1, rokickiConstantBase_two] at h₂
  rw [hc.2] at h₄
  have h₂' := expansionTail_mem_Icc (by decide : 2 ≤ 2)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 2)) 24
  have h₄' := expansionTail_mem_Icc (by decide : 2 ≤ 4)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 4)) 24
  have h₄'' := sub_one_mul_expansionTail_le_one (by decide : 2 ≤ 4) rokickiDigit_le_one 24
  norm_num at h₂ h₄ h₄'' ⊢
  exact ⟨by linarith [h₂'.1], by linarith [h₂'.2], by linarith [h₄'.1], by linarith⟩

/-- The first 24 odd primes, with the remaining digits allowed their full geometric tails. -/
theorem distinctFailureQuarticInterval_proof : distinctFailureQuarticInterval := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := primePrefix_bounds
  norm_num [distinctFailureQuarticInterval, distinctFailureBias, Set.mem_Icc] at *
  constructor <;> linarith

/-- The binary prefix already separates the limiting bias from three eighths. -/
theorem three_eighths_lt_binary_bias : (3 : ℝ) / 8 < 2 * rokickiConstant - 1 := by
  have h := primePrefix_bounds.1
  norm_num at h
  linarith

/-- Exact binary and octic geometric-tail enclosures after the first 24 odd primes. -/
theorem distinctFailureOcticInterval :
    distinctFailureBias 8 ∈ Set.Icc (1583483049577931632703 / 3541774862152233910272 : ℝ)
      (24741930346236576193 / 55340232221128654848) := by
  obtain ⟨hl, hu, _⟩ := primePrefix_bounds
  have hc : (∑ j ∈ Finset.range 24, prefixDigit j * 8 ^ (24 - 1 - j)) = 600674641582684930624 := by
    decide +kernel
  have h := prefix_eq 8 (by decide)
  rw [hc] at h
  have ht := (expansionTail_mem_Icc (by decide : 2 ≤ 8)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 8)) 24).1
  have hm := sub_one_mul_expansionTail_le_one (by decide : 2 ≤ 8) rokickiDigit_le_one 24
  norm_num [distinctFailureBias, Set.mem_Icc] at *
  constructor <;> linarith

/-- Exact binary and sextic geometric-tail enclosures after the first 24 odd primes. -/
theorem distinctFailureSexticInterval :
    distinctFailureBias 6 ∈ Set.Icc (1454555589566581799 / 3158920892214411264 : ℝ)
      (161617340031386215 / 350991210246045696) := by
  obtain ⟨hl, hu, _⟩ := primePrefix_bounds
  have hc : (∑ j ∈ Finset.range 24, prefixDigit j * 6 ^ (24 - 1 - j)) = 815343158692557468 := by
    decide +kernel
  have h := prefix_eq 6 (by decide)
  rw [hc] at h
  have ht := (expansionTail_mem_Icc (by decide : 2 ≤ 6)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 6)) 24).1
  have hm := sub_one_mul_expansionTail_le_one (by decide : 2 ≤ 6) rokickiDigit_le_one 24
  norm_num [distinctFailureBias, Set.mem_Icc] at *
  constructor <;> linarith

/-- Exact enclosures for the baseline and the strict conditional expression
on tenth-power eligible primes, accounting for the square class of five. -/
theorem correctedTenthIntervals :
    2 * rokickiConstant - 1 / 2 ∈
      Set.Icc (1889115 / 2097152 : ℝ) (7556461 / 8388608) ∧
    45 / 11 * (rokickiConstant - 5 * rokickiConstantBase 10) ∈
      Set.Icc (350819214406015926027599 / 440000000000000000000000 : ℝ)
        (14032772867775060869229 / 17600000000000000000000) := by
  obtain ⟨hl, hu, _⟩ := primePrefix_bounds
  have hc : (∑ j ∈ Finset.range 24, prefixDigit j * 10 ^ (24 - 1 - j)) =
      101100110100110101101100 := by decide +kernel
  have h := prefix_eq 10 (by decide)
  rw [hc] at h
  have ht := (expansionTail_mem_Icc (by decide : 2 ≤ 10)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 10)) 24).1
  have hm := sub_one_mul_expansionTail_le_one (by decide : 2 ≤ 10) rokickiDigit_le_one 24
  norm_num [Set.mem_Icc] at *
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Strict ordering of the three genuine conditional probabilities follows
already from the first 24 original odd-prime digits. -/
theorem octic_lt_sextic_lt_quartic :
    distinctFailureBias 8 < distinctFailureBias 6 ∧ distinctFailureBias 6 < distinctFailureBias 4 := by
  have h₄ := distinctFailureQuarticInterval_proof
  change distinctFailureBias 4 ∈ Set.Icc _ _ at h₄
  exact ⟨lt_of_le_of_lt distinctFailureOcticInterval.2
      (lt_of_lt_of_le (by norm_num) distinctFailureSexticInterval.1),
    lt_of_le_of_lt distinctFailureSexticInterval.2 (lt_of_lt_of_le (by norm_num) h₄.1)⟩

/-- Irrationality at six reduces to a mixed-base relation involving the
original constant and its radix-six reading. -/
theorem irrational_sextic_bias_iff :
    Irrational (distinctFailureBias 6) ↔ Irrational (rokickiConstant - 3 * rokickiConstantBase 6) := by
  have he : distinctFailureBias 6 = ((5 / 2 : ℚ) : ℝ) * (rokickiConstant - 3 * rokickiConstantBase 6) := by
    norm_num [distinctFailureBias]
  rw [he,irrational_ratCast_mul_iff]
  norm_num

end RokickiConstant.CrossBase
