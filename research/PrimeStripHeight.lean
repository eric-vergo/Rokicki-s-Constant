/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeStripTargets

/-! # Almost all dyadic odd-prime starts admit short strips -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

/-- Elementary prime-height bound including the guard primes. -/
theorem oddPrime_guard_le (j : ℕ) (hj : 2 ≤ j) :
    oddPrime (2 ^ j + 2 * j) ≤ 16 * 2 ^ j * j := by
  let X := 16 * 2 ^ j * j
  have hpow : 2 * j ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have hx : 4 ≤ X := by unfold X; nlinarith
  have hxr : (X : ℝ) = 16 * 2 ^ j * j := by unfold X; push_cast; rfl
  have hxpos : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hl : log X ≤ 4 * j * log 2 := by
    have hp : (X : ℝ) ≤ (2 : ℝ) ^ (4 * j) := by
      have hh : X ≤ 2 ^ (4 + j + j) := by
        rw [pow_add, pow_add]
        exact Nat.mul_le_mul_left _ (by omega : j ≤ 2 ^ j)
      exact_mod_cast hh.trans (Nat.pow_le_pow_right (by decide) (by omega : 4 + j + j ≤ 4 * j))
    simpa only [log_pow, Nat.cast_mul, Nat.cast_ofNat] using
      log_le_log (by positivity : 0 < (X : ℝ)) hp
  have hpi : 4 * (2 : ℝ) ^ j ≤ X.primeCounting := by
    refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hx)
    rw [le_div_iff₀ (log_pos hxpos)]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_
    rw [hxr]
    ring
  have hpn : 4 * 2 ^ j ≤ X.primeCounting := by exact_mod_cast hpi
  by_contra! h
  have hle : X.primeCounting ≤ 2 ^ j + 2 * j + 1 :=
    (Nat.monotone_primeCounting' (show X + 1 ≤ oddPrime (2 ^ j + 2 * j) from h)).trans_eq
      (Nat.primeCounting'_nth_eq _)
  omega

private theorem span_sum_le (N K : ℕ) :
    ∑ m ∈ range N, (oddPrime (m + K) - oddPrime m) ≤ K * oddPrime (N + K) := by
  have h := (sum_range_add oddPrime K N).symm.trans
    (by rw [Nat.add_comm K N, sum_range_add oddPrime N K])
  have hu : ∑ m ∈ range K, oddPrime (N + m) ≤ K * oddPrime (N + K) := by
    simpa using sum_le_card_nsmul (range K) (fun m ↦ oddPrime (N + m)) (oddPrime (N + K))
      (fun m hm ↦ oddPrime_strictMono.monotone (Nat.add_le_add_left (mem_range.mp hm).le _))
  have he : ∑ m ∈ range N, (oddPrime (m + K) - oddPrime m) +
      ∑ m ∈ range N, oddPrime m = ∑ m ∈ range N, oddPrime (m + K) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ Nat.sub_add_cancel
      (oddPrime_strictMono.monotone (Nat.le_add_right m K))
  simp_rw [Nat.add_comm K] at h
  omega

/-- The fraction of starts whose next 2j odd primes span more than j³
is at most 32/j. -/
theorem longStrip_bound (j : ℕ) (hj : 2 ≤ j) :
    ((range (2 ^ j)).filter fun m ↦ oddPrime m + j ^ 3 < oddPrime (m + 2 * j)).card * j ≤
      32 * 2 ^ j := by
  let B := (range (2 ^ j)).filter fun m ↦ oddPrime m + j ^ 3 < oddPrime (m + 2 * j)
  have hb : B.card * j ^ 3 ≤ 2 * j * (16 * 2 ^ j * j) := by
    calc
      B.card * j ^ 3 = ∑ _m ∈ B, j ^ 3 := by simp
      _ ≤ ∑ m ∈ B, (oddPrime (m + 2 * j) - oddPrime m) := by
        apply sum_le_sum
        intro m hm
        have := (mem_filter.mp hm).2
        omega
      _ ≤ ∑ m ∈ range (2 ^ j), (oddPrime (m + 2 * j) - oddPrime m) :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := (span_sum_le _ _).trans (Nat.mul_le_mul_left _ (oddPrime_guard_le j hj))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < j ^ 2)
  change B.card * j * j ^ 2 ≤ _
  convert hb using 1 <;> ring

end RokickiConstant.GapWords
