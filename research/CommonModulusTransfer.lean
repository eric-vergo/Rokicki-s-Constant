/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusTargets

/-! # Comparing the native prime enumeration with a common modulus -/

open Finset
namespace RokickiConstant

variable {q Q b : ℕ} [NeZero q] [NeZero Q]

/-- Above the common modulus, the difference between native and common prime counts is the
number of prime factors of the common modulus absent from the native modulus. -/
theorem count_coprimePrime_eq_add_exceptional (hq : q ∣ Q) {x : ℕ} (hx : Q < x) :
    Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) x =
      Nat.count (fun p ↦ p.Prime ∧ p.Coprime Q) x + exceptionalPrimeCount q Q := by
  let A := (range x).filter (fun p ↦ p.Prime ∧ p.Coprime q)
  let B := (range x).filter (fun p ↦ p.Prime ∧ p.Coprime Q)
  have hsub : B ⊆ A := by
    intro p hp
    obtain ⟨hp', hpp, hcop⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp', hpp, hcop.of_dvd_right hq⟩
  have hd : A \ B = Q.primeFactors \ q.primeFactors := by
    ext p
    simp only [A, B, mem_sdiff, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpx, hp, hc⟩, hn⟩
      exact ⟨⟨hp, by by_contra hh; exact hn ⟨hpx, hp, hp.coprime_iff_not_dvd.mpr hh⟩, NeZero.ne Q⟩,
        fun hh ↦ (hp.coprime_iff_not_dvd.mp hc) hh.2.1⟩
    · rintro ⟨⟨hp, hpQ, -⟩, hn⟩
      exact ⟨⟨(Nat.le_of_dvd (NeZero.pos Q) hpQ).trans_lt hx, hp,
        hp.coprime_iff_not_dvd.mpr (fun h ↦ hn ⟨hp, h, NeZero.ne q⟩)⟩,
        fun hh ↦ (hp.coprime_iff_not_dvd.mp hh.2.2) hpQ⟩
  simp only [Nat.count_eq_card_filter_range, exceptionalPrimeCount, ← hd]
  change A.card = B.card + (A \ B).card
  rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub]

/-- The two ordered lists agree term by term after their respective explicit cuts. -/
theorem coprimePrime_commonCut_add_eq (hq : q ∣ Q) (i : ℕ) :
    coprimePrime q (commonCutCount q Q + i) = coprimePrime Q (commonCutCount Q Q + i) := by
  let n := commonCutCount Q Q + i
  let p := coprimePrime Q n
  have hlarge : Q < p := by
    apply lt_of_lt_of_le (Nat.lt_succ_self Q)
    exact (Nat.gc_count_nth (infinite_setOf_prime_and_coprime (NeZero.ne Q)) _ _).mp
      (Nat.le_add_right _ i)
  have hc := count_coprimePrime_eq_add_exceptional hq hlarge
  have hcut := count_coprimePrime_eq_add_exceptional hq (Nat.lt_succ_self Q)
  have hcQ : Nat.count (fun p ↦ p.Prime ∧ p.Coprime Q) p = n :=
    Nat.count_nth_of_infinite (infinite_setOf_prime_and_coprime (NeZero.ne Q)) n
  have hindex : Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) p = commonCutCount q Q + i := by
    change commonCutCount q Q = commonCutCount Q Q + exceptionalPrimeCount q Q at hcut
    dsimp [n] at hcQ
    omega
  rw [← hindex]
  exact Nat.nth_count ⟨prime_coprimePrime (NeZero.ne Q) n,
    (coprime_coprimePrime (NeZero.ne Q) n).of_dvd_right hq⟩

/-- The normalized digit tail and a finite rational prefix recover a native prime reading. -/
private theorem weighted_split (hb : 2 ≤ b) (w : (ZMod q)ˣ → ℚ) (j : ℕ) :
    Real.weightedResidueConstant q b w = (nativePrimePrefix q b j w : ℝ) +
      seriesTail b (fun i ↦ (w (coprimePrimeUnit q i) : ℝ)) j / b ^ j := by
  have hd (n : ℕ) : |(w (coprimePrimeUnit q n) : ℝ)| ≤
      ∑ u : (ZMod q)ˣ, |(w u : ℝ)| :=
    single_le_sum (f := fun u ↦ |(w u : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ (coprimePrimeUnit q n))
  simpa [Real.weightedResidueConstant, nativePrimePrefix] using
    tsum_div_pow_eq_sum_add_seriesTail hb hd j

/-- Transfer between native enumerations with exact exceptional-prime scaling and an
explicit finite rational offset. -/
theorem commonModulusTransfer (hq : q ∣ Q) (hb : 2 ≤ b) (w : (ZMod q)ˣ → ℚ) :
    CommonModulusTransfer hq b w := by
  let W := w ∘ ZMod.unitsMap hq
  let K := commonCutCount Q Q
  let J := commonCutCount q Q
  let e := exceptionalPrimeCount q Q
  have hJ : J = K + e := count_coprimePrime_eq_add_exceptional hq (Nat.lt_succ_self Q)
  have hd (i : ℕ) : coprimePrimeUnit q (J + i) = ZMod.unitsMap hq (coprimePrimeUnit Q (K + i)) := by
    apply Units.ext
    change (coprimePrimeUnit q (J + i) : ZMod q) =
      (ZMod.castHom hq (ZMod q)) (coprimePrimeUnit Q (K + i))
    rw [coe_coprimePrimeUnit, coe_coprimePrimeUnit, map_natCast, coprimePrime_commonCut_add_eq hq]
  have ht : seriesTail b (fun i ↦ (w (coprimePrimeUnit q i) : ℝ)) J =
      seriesTail b (fun i ↦ (W (coprimePrimeUnit Q i) : ℝ)) K := by
    unfold seriesTail
    apply tsum_congr
    intro i
    dsimp only
    rw [hd]
    rfl
  change Real.weightedResidueConstant q b w =
    ((nativePrimePrefix q b J w - 1 / (b : ℚ) ^ e * nativePrimePrefix Q b K W : ℚ) : ℝ) +
      ((1 / (b : ℚ) ^ e : ℚ) : ℝ) * Real.weightedResidueConstant Q b W
  rw [weighted_split hb w J, weighted_split hb W K, ht]
  push_cast
  rw [hJ, pow_add]
  ring

end RokickiConstant
