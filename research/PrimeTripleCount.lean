/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTripleTargets

/-! # From two forward primes to a second moment over consecutive anchors -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT GapCarry

private theorem count_triangle (f : ℕ → ℝ) (hf : ∀ d, f d ^ 2 = f d) (H : ℕ) :
    (∑ d ∈ Ioc 0 H, f d) ^ 2 =
      (∑ d ∈ Ioc 0 H, f d) + 2 * ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc h H, f h * f k := by
  induction H with
  | zero => simp
  | succ H ih =>
    have he (h) (hh : h ∈ Ioc 0 H) :
        (∑ k ∈ Ioc h (H+1), f h * f k) = (∑ k ∈ Ioc h H, f h * f k) + f h * f (H+1) :=
      sum_Ioc_succ_top (mem_Ioc.mp hh).2 _
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _)
      (fun h ↦ ∑ k ∈ Ioc h (H+1), f h * f k), sum_congr rfl he, sum_add_distrib,
      ← sum_mul, Ioc_self, sum_empty, add_zero]
    nlinarith only [ih, hf (H+1)]

private noncomputable def shift (n h : ℕ) : ℝ := if (allPrime n+h).Prime then 1 else 0

private theorem future_factorial (n : ℕ) (a : ℝ) :
    (futureCount n a : ℝ) * (futureCount n a - 1 : ℝ) =
      2 * ∑ h ∈ Ioc 0 ⌊a⌋₊, ∑ k ∈ Ioc h ⌊a⌋₊, shift n h * shift n k := by
  have he : (futureCount n a : ℝ) = ∑ h ∈ Ioc 0 ⌊a⌋₊, shift n h := by
    rw [futureCount, show Icc 1 ⌊a⌋₊ = Ioc 0 ⌊a⌋₊ by ext; simp; omega]
    simp [shift, sum_boole]
  rw [he]
  have ht := count_triangle (shift n) (fun d ↦ by unfold shift; split <;> norm_num) ⌊a⌋₊
  linarith

private theorem count_le_triples {N L : ℕ} (hl : L ≤ N) (h k : ℕ) :
    ∑ i ∈ Ico N (2*N), shift (i+L) h * shift (i+L) k ≤
      (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) (allPrime (3*N)) : ℝ) := by
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have he (i : ℕ) : shift (i+L) h * shift (i+L) k =
      if (allPrime (i+L)+h).Prime ∧ (allPrime (i+L)+k).Prime then (1:ℝ) else 0 := by
    unfold shift
    split <;> split <;> simp_all
  simp_rw [he]
  rw [sum_boole, Nat.cast_le]
  unfold primeCount
  refine card_le_card_of_injOn (fun i ↦ allPrime (i+L)) ?_ ?_
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have := (mem_Ico.mp hi).2
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨hm (by omega), Nat.prime_nth_prime _, hp⟩
  · intro i _ j _ hij
    exact Nat.add_right_cancel (hm.injective hij)

theorem future_factorial_sum {N L : ℕ} (hl : L ≤ N) (a : ℝ) :
    ∑ i ∈ Ico N (2*N), (futureCount (i+L) a : ℝ) * (futureCount (i+L) a - 1 : ℝ) ≤
      2 * ∑ h ∈ Ioc 0 ⌊a⌋₊, ∑ k ∈ Ioc h ⌊a⌋₊,
        (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) (allPrime (3*N)) : ℝ) := by
  simp_rw [future_factorial]
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ ?_) (by norm_num)
  rw [sum_comm]
  exact sum_le_sum fun k _ ↦ count_le_triples hl h k

theorem future_second_sum {N L : ℕ} (hl : L ≤ N) (a : ℝ) :
    ∑ i ∈ Ico N (2*N), (futureCount (i+L) a : ℝ)^2 ≤
      N + 4 * ∑ h ∈ Ioc 0 ⌊a⌋₊, ∑ k ∈ Ioc h ⌊a⌋₊,
        (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) (allPrime (3*N)) : ℝ) := by
  have h (x : ℝ) : x^2 ≤ 1 + 2 * (x * (x-1)) := by nlinarith [sq_nonneg (x-1)]
  refine (sum_le_sum fun i _ ↦ h (futureCount (i+L) a)).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ico, show 2*N-N=N by omega,
    nsmul_eq_mul, mul_one, ← mul_sum]
  linarith only [future_factorial_sum hl a]

end RokickiConstant.PrimeTupleSelberg
