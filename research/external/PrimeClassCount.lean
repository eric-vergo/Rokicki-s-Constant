/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassLeadTargets

/-! # Exact conversion of the reduced prime order to strict cutoff counts -/

open Finset Filter Real Erdos696
namespace RokickiConstant.PrimeClass

variable {q : ℕ} [NeZero q]

theorem reduced_sum (f : ℕ → ℝ) (i : ℕ) :
    ∑ p ∈ range (coprimePrime q i) with p.Prime ∧ p.Coprime q, f p =
      ∑ j ∈ range i, f (coprimePrime q j) := by
  have h := infinite_setOf_prime_and_coprime (NeZero.ne q)
  unfold coprimePrime
  induction i with
  | zero =>
    have he := Nat.count_nth_of_infinite h 0
    rw [Nat.count_eq_card_filter_range,Finset.card_eq_zero] at he
    rw [he,sum_empty,range_zero,sum_empty]
  | succ i ih =>
    rw [Nat.filter_range_nth_eq_insert_of_infinite h,
      sum_insert (by simp),ih,sum_range_succ,add_comm]

theorem count_eq {m a : ℕ} (hm : q ∣ m) (ha : a.Coprime m) (i : ℕ) :
    count q i m a = piMod (↑(coprimePrime q i - 1) : ℝ) m a := by
  have hp := (prime_coprimePrime (NeZero.ne q) i).pos
  have he (p : ℕ) (he : p ≡ a [MOD m]) : p.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one,(he.of_dvd hm).gcd_eq]
    exact (ha.of_dvd_right hm).gcd_eq_one
  rw [piMod_natCast_eq]
  unfold BoundedGaps.Maynard.primeCountUpTo count
  rw [show coprimePrime q i - 1 + 1 = coprimePrime q i by omega,
    ← reduced_sum (q := q) (fun p ↦ if p ≡ a [MOD m] then (1:ℝ) else 0),sum_boole,
    filter_filter]
  congr 2
  ext p
  simp only [mem_filter]
  change (_ ∧ (_ ∧ _) ∧ p ≡ a [MOD m]) ↔ _ ∧ _ ∧ p ≡ a [MOD m]
  exact ⟨fun h ↦ ⟨h.1,h.2.1.1,h.2.2⟩,fun h ↦ ⟨h.1,⟨h.2.1,he p h.2.2⟩,h.2.2⟩⟩

theorem class_sum (w : (ZMod q)ˣ → ℝ) (i : ℕ) :
    ∑ j ∈ range i, w (coprimePrimeUnit q j) =
      ∑ u : (ZMod q)ˣ, w u * count q i q (u : ZMod q).val := by
  unfold count
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have he (u : (ZMod q)ˣ) : coprimePrime q j ≡ (u : ZMod q).val [MOD q] ↔
      coprimePrimeUnit q j = u := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← coe_coprimePrimeUnit,
      Units.val_inj]
  simp [he]

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.count_eq
#print axioms RokickiConstant.PrimeClass.class_sum
