/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LocalRaceTargets

/-! # Reading a prime-count discrepancy as a subword excess -/

open Filter Real Finset

namespace RokickiConstant.Stammer

open MarkedMoments

theorem excess_subword_le {n Y Z : ℕ} (hy : oddPrime n ≤ Y) (hyz : Y ≤ Z)
    (hz : Z ≤ oddPrime (2*n)) {V : ℝ} (hv : primeDiscrepancy Y Z 4 V) :
    ∃ i : ℕ, i + (intervalPrimes Y Z).card ≤ n ∧
      |excess (n+i) (intervalPrimes Y Z).card| ≤ 2 * V := by
  let C := Nat.count Nat.Prime
  let i := C Y - (n+1)
  let k := C Z - C Y
  let f (j : ℕ) := oddPrime (n+i+j)
  have hy' : n+1 ≤ C Y := by
    have h := Nat.count_monotone Nat.Prime hy
    rwa [oddPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h
  have hz' : C Z ≤ 2*n+1 :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hz
  have hi : C Y ≤ C Z := Nat.count_monotone Nat.Prime hyz
  have he : (range k).image f = intervalPrimes Y Z := by
    ext p
    rw [mem_image, intervalPrimes, mem_filter, mem_Ico]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hj' := mem_range.mp hj
      refine ⟨⟨(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp ?_,
        (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp ?_⟩,prime_oddPrime _⟩
      · change C Y ≤ n + i + j + 1
        unfold i
        omega
      · change n + i + j + 1 < C Z
        unfold i k at *
        omega
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      have h₃ : C Y ≤ C p := Nat.count_monotone Nat.Prime h₁
      have h₄ : C p < C Z := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr
        (by rw [Nat.nth_count hp]; exact h₂)
      refine ⟨C p - C Y, mem_range.mpr (by unfold k; omega), ?_⟩
      unfold f oddPrime
      rw [show n + i + (C p - C Y) + 1 = C p from by unfold i; omega]
      exact Nat.nth_count hp
  have hinj : Function.Injective f := fun a b hab ↦
    Nat.add_left_cancel (oddPrime_strictMono.injective hab)
  have hcard : (intervalPrimes Y Z).card = k := by
    rw [← he, card_image_of_injective _ hinj, card_range]
  refine ⟨i, by rw [hcard]; unfold i k; omega, ?_⟩
  have hc := hv 3 (by decide)
  have hs : (#{p ∈ intervalPrimes Y Z | p ≡ 3 [MOD 4]} : ℝ) =
      ∑ j ∈ range k, (rokickiDigit (n+i+j) : ℝ) := by
    rw [← sum_boole, ← he, sum_image hinj.injOn]
    apply sum_congr rfl
    intro j _
    simp [f, oddPrime, rokickiDigit, Nat.ModEq]
  rw [hs, hcard, show Nat.totient 4 = 2 by decide, Nat.cast_ofNat] at hc
  rw [hcard, excess]
  rw [abs_le] at hc ⊢
  constructor <;> linarith

end RokickiConstant.Stammer
