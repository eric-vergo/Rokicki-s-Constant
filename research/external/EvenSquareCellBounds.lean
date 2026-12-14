/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquarePeriod
import research.external.EvenSquarePeriodicMean

/-! # The cost of stopping the prime tests early -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

private theorem decided_of_no_divisor {k j N m : ℕ} (hc : cell k j m)
    (h : ∀ i < k, ¬ oddPrime (N + i) ∣ m) : decidedCell k j N m := by
  classical
  refine ⟨fun i hi ↦ Nat.nth_lt_of_lt_count (hi.trans_le ?_), hc⟩
  rw [Nat.count_eq_card_filter_range]
  let f (r : ℕ) := oddPrime (N + r)
  have hf : StrictMono f := fun _ _ hr ↦ oddPrime_strictMono (Nat.add_lt_add_left hr N)
  have he : ((range k).image f).card = k := by
    rw [card_image_of_injective _ hf.injective, card_range]
  refine he.ge.trans (card_le_card ?_)
  intro q hq
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
  have hp := prime_oddPrime (N + r)
  have h3 := oddPrime_strictMono.monotone (Nat.zero_le (N + r))
  rw [oddPrime_zero] at h3
  have h2 : f r ≠ 2 := by unfold f; omega
  refine mem_filter.mpr ⟨mem_range.mpr (hf (mem_range.mp hr)), hp, h2, Or.inl ?_⟩
  exact fun hd ↦ h r (mem_range.mp hr)
    ((hp.dvd_mul.mp hd).resolve_left (fun he ↦
      h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)))

/-- Any undecided exponent has a divisor among the last k tested odd primes.
This bound does not require independence of the different divisibilities. -/
theorem undecided_bound (k j N X : ℕ) :
    proportion (cell k j) X ≤ proportion (decidedCell k j N) X +
      k * (((X / oddPrime N : ℕ) : ℝ) / X) := by
  classical
  let S (i : ℕ) := (range X).filter fun t ↦ oddPrime (N + i) ∣ t + 1
  have hu : ((range k).biUnion S).card ≤ k * (X / oddPrime N) := by
    apply card_biUnion_le.trans
    refine le_trans (sum_le_sum (g := fun _ ↦ X / oddPrime N) fun i _ ↦ ?_) (by simp)
    unfold S
    rw [Nat.card_multiples]
    exact Nat.div_le_div_left (oddPrime_strictMono.monotone (Nat.le_add_right N i)) (oddPrime_pos N)
  unfold proportion
  rw [← mul_div_assoc, ← add_div, ← Nat.cast_mul, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left hu _))
  intro t ht
  obtain ⟨hx, hc⟩ := mem_filter.mp ht
  by_cases h : ∃ i < k, oddPrime (N + i) ∣ t + 1
  · obtain ⟨i, hi, hd⟩ := h
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hx, hd⟩⟩))
  · exact mem_union.mpr (Or.inl (mem_filter.mpr
      ⟨hx, decided_of_no_divisor hc (by simpa using h)⟩))

theorem decided_limit (k j N : ℕ) :
    Tendsto (proportion (decidedCell k j N)) atTop (𝓝 (cellApprox k j N)) :=
  periodic_limit (modulus_pos _) (decided_period k j N)

theorem approx_mono (k j : ℕ) : Monotone (cellApprox k j) := by
  intro n m h
  apply le_of_tendsto_of_tendsto (decided_limit k j n) (decided_limit k j m)
  refine Eventually.of_forall (proportion_mono fun t _ ht ↦ ⟨fun i hi ↦ ?_, ht.2⟩)
  exact (ht.1 i hi).trans_le (oddPrime_strictMono.monotone (Nat.add_le_add_right h k))

end RokickiConstant.EvenSquares
