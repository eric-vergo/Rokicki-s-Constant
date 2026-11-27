/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimeCounting

/-!
# The least quadratic nonresidue

For an odd prime `p`, the least positive integer that is not a square modulo `p` exists, lies
below `p`, and is prime: a product of squares is a square, so a composite nonsquare has a smaller
nonsquare factor. Consequently the least nonresidue is the `t`-th prime (counting from `0`)
exactly when the primes before it are squares and it is not.

This file also records the quadratic reciprocity law in the form used for counting residue
classes, and the fact that the nonzero residues modulo an odd prime are evenly split between
squares and nonsquares.

## Main definitions

* `RokickiConstant.leastNonresidue p`: the least positive nonsquare modulo `p`.
* `RokickiConstant.leastNonresidueIndex p`: its position in the enumeration of the primes,
  counting from `0` for the prime `2`.

## Main statements

* `RokickiConstant.prime_leastNonresidue`: the least nonresidue of an odd prime is prime.
* `RokickiConstant.isSquare_of_lt_leastNonresidue`: every smaller positive integer is a square.
* `RokickiConstant.leastNonresidue_eq_nth_iff`: the least nonresidue is the `t`-th prime exactly
  when the primes of index below `t` are squares and the `t`-th prime is not.
* `RokickiConstant.isSquare_prime_iff`: quadratic reciprocity for two distinct odd primes.
* `RokickiConstant.card_filter_isSquare_iff`: each sign is taken by half of the nonzero residues.

## Tags

least quadratic nonresidue, quadratic reciprocity
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace RokickiConstant

/-- The least positive integer that is not a square modulo `p`. For an odd prime `p` this set is
nonempty (`exists_pos_not_isSquare`); otherwise the value may be the junk value `0`. -/
noncomputable def leastNonresidue (p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod p)}

/-- The index of the least nonresidue in the enumeration `Nat.nth Nat.Prime` of the primes. -/
noncomputable def leastNonresidueIndex (p : ℕ) : ℕ :=
  Nat.count Nat.Prime (leastNonresidue p)

section OddPrime

variable {p : ℕ} [Fact p.Prime]

/-- A positive nonsquare below an odd prime. -/
theorem exists_pos_not_isSquare (hp : p ≠ 2) :
    ∃ n, 0 < n ∧ n < p ∧ ¬IsSquare (n : ZMod p) := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨a.val, Nat.pos_of_ne_zero fun h ↦ ha ?_, ZMod.val_lt a, by rwa [ZMod.natCast_zmod_val]⟩
  rw [(ZMod.val_eq_zero a).mp h]
  exact IsSquare.zero

/-- The least nonresidue is a positive nonsquare. -/
theorem leastNonresidue_spec (hp : p ≠ 2) :
    0 < leastNonresidue p ∧ ¬IsSquare (leastNonresidue p : ZMod p) := by
  obtain ⟨n, hn, -, hns⟩ := exists_pos_not_isSquare hp
  exact Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod p)}) ⟨n, hn, hns⟩

/-- The least nonresidue is not a square. -/
theorem not_isSquare_leastNonresidue (hp : p ≠ 2) : ¬IsSquare (leastNonresidue p : ZMod p) :=
  (leastNonresidue_spec hp).2

/-- Every positive integer below the least nonresidue is a square. -/
theorem isSquare_of_lt_leastNonresidue {a : ℕ} (ha : 0 < a) (hlt : a < leastNonresidue p) :
    IsSquare (a : ZMod p) := by
  by_contra h
  exact Nat.notMem_of_lt_sInf hlt ⟨ha, h⟩

/-- The least nonresidue is at most any positive nonsquare. -/
theorem leastNonresidue_le {n : ℕ} (hn : 0 < n) (hns : ¬IsSquare (n : ZMod p)) :
    leastNonresidue p ≤ n :=
  Nat.sInf_le ⟨hn, hns⟩

/-- The least nonresidue of an odd prime is smaller than the prime. -/
theorem leastNonresidue_lt (hp : p ≠ 2) : leastNonresidue p < p := by
  obtain ⟨n, hn, hnp, hns⟩ := exists_pos_not_isSquare hp
  exact (leastNonresidue_le hn hns).trans_lt hnp

/-- The least nonresidue is at least `2`, since `1` is a square. -/
theorem two_le_leastNonresidue (hp : p ≠ 2) : 2 ≤ leastNonresidue p := by
  obtain ⟨hpos, hns⟩ := leastNonresidue_spec hp
  by_contra h
  have h1 : leastNonresidue p = 1 := by omega
  rw [h1] at hns
  exact hns ⟨1, by simp⟩

/-- The least nonresidue of an odd prime is prime. -/
theorem prime_leastNonresidue (hp : p ≠ 2) : (leastNonresidue p).Prime := by
  set l := leastNonresidue p with hl
  have h2 : 2 ≤ l := two_le_leastNonresidue hp
  by_contra hprime
  have hlt : l.minFac < l := (Nat.not_prime_iff_minFac_lt h2).mp hprime
  have hpos : 0 < l.minFac := Nat.minFac_pos l
  have hdvd : l.minFac ∣ l := Nat.minFac_dvd l
  have hq : 0 < l / l.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hpos
  have hq' : l / l.minFac < l := Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
  have hmul : ((l : ℕ) : ZMod p) = (l.minFac : ZMod p) * ((l / l.minFac : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact not_isSquare_leastNonresidue hp (hl ▸ hmul ▸
    (isSquare_of_lt_leastNonresidue hpos hlt).mul (isSquare_of_lt_leastNonresidue hq hq'))

/-- The least nonresidue is the prime whose index is `leastNonresidueIndex p`. -/
theorem nth_leastNonresidueIndex (hp : p ≠ 2) :
    Nat.nth Nat.Prime (leastNonresidueIndex p) = leastNonresidue p :=
  Nat.nth_count (prime_leastNonresidue hp)

/-- The least nonresidue is the `t`-th prime exactly when the earlier primes are squares and the
`t`-th prime is not. -/
theorem leastNonresidue_eq_nth_iff (hp : p ≠ 2) (t : ℕ) :
    leastNonresidue p = Nat.nth Nat.Prime t ↔
      (∀ i < t, IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p)) ∧
        ¬IsSquare ((Nat.nth Nat.Prime t : ℕ) : ZMod p) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro h
    refine ⟨fun i hi ↦ isSquare_of_lt_leastNonresidue (Nat.prime_nth_prime i).pos
      (h ▸ hmono hi), h ▸ not_isSquare_leastNonresidue hp⟩
  · rintro ⟨hsq, hns⟩
    have hle := leastNonresidue_le (Nat.prime_nth_prime t).pos hns
    rw [← nth_leastNonresidueIndex hp] at hle ⊢
    have h₁ : leastNonresidueIndex p ≤ t := hmono.le_iff_le.mp hle
    rcases h₁.lt_or_eq with h₁ | h₁
    · have h := hsq _ h₁
      rw [nth_leastNonresidueIndex hp] at h
      exact absurd h (not_isSquare_leastNonresidue hp)
    · rw [h₁]

/-- The index of the least nonresidue is `t` exactly when the primes of index below `t` are
squares and the `t`-th prime is not. -/
theorem leastNonresidueIndex_eq_iff (hp : p ≠ 2) (t : ℕ) :
    leastNonresidueIndex p = t ↔
      (∀ i < t, IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p)) ∧
        ¬IsSquare ((Nat.nth Nat.Prime t : ℕ) : ZMod p) := by
  rw [← leastNonresidue_eq_nth_iff hp, ← nth_leastNonresidueIndex hp]
  exact (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff.symm

end OddPrime

/-- **Quadratic reciprocity** for distinct odd primes `p` and `s`, as a statement about squares:
`s` is a square modulo `p` exactly when `p` is a square modulo `s`, unless both are `3` modulo `4`,
in which case exactly one of them is. -/
theorem isSquare_prime_iff {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (hp2 : p ≠ 2) (hs2 : s ≠ 2)
    (hps : p ≠ s) :
    IsSquare (s : ZMod p) ↔ (IsSquare (p : ZMod s) ↔ ¬(p % 4 = 3 ∧ s % 4 = 3)) := by
  have := Fact.mk hp
  have := Fact.mk hs
  have hodd (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : q % 4 = 1 ∨ q % 4 = 3 := by
    have := hq.eq_one_or_self_of_dvd 2
    have : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    omega
  rcases hodd p hp hp2 with h | h
  · have hn : ¬(p % 4 = 3 ∧ s % 4 = 3) := by omega
    simp only [hn, not_false_eq_true, iff_true]
    exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h hs2
  rcases hodd s hs hs2 with h' | h'
  · have hn : ¬(p % 4 = 3 ∧ s % 4 = 3) := by omega
    simp only [hn, not_false_eq_true, iff_true]
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h' hp2).symm
  · have hn : p % 4 = 3 ∧ s % 4 = 3 := ⟨h, h'⟩
    rw [iff_false_intro (not_not_intro hn), iff_false]
    exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h h' hps

/-- Modulo an odd prime, the nonzero squares and the nonsquares are equally numerous: for either
truth value `b`, exactly `(s - 1) / 2` nonzero residues `x` satisfy `IsSquare x ↔ b`. -/
theorem card_filter_isSquare_iff {s : ℕ} [Fact s.Prime] (hs : s ≠ 2) (b : Prop) [Decidable b]
    [DecidablePred (IsSquare : ZMod s → Prop)] :
    2 * #{x : ZMod s | x ≠ 0 ∧ (IsSquare x ↔ b)} = s - 1 := by
  have hchar : ringChar (ZMod s) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  set A := #{x : ZMod s | x ≠ 0 ∧ IsSquare x}
  set B := #{x : ZMod s | ¬IsSquare x}
  have hsum : (∑ x : ZMod s, quadraticChar (ZMod s) x) = (A : ℤ) - B := by
    have hpt (x : ZMod s) : quadraticChar (ZMod s) x =
        (if x ≠ 0 ∧ IsSquare x then 1 else 0) - (if ¬IsSquare x then 1 else 0) := by
      by_cases h0 : x = 0
      · subst h0; simp [IsSquare.zero]
      by_cases hx : IsSquare x
      · simp [h0, hx, (quadraticChar_one_iff_isSquare h0).mpr hx]
      · simp [h0, hx, quadraticChar_neg_one_iff_not_isSquare.mpr hx]
    simp only [hpt, sum_sub_distrib, sum_boole, A, B]
  have hAB : A = B := by
    have := quadraticChar_sum_zero hchar
    omega
  have htot : A + B = s - 1 := by
    have hdisj : Disjoint (univ.filter fun x : ZMod s ↦ x ≠ 0 ∧ IsSquare x)
        (univ.filter fun x : ZMod s ↦ ¬IsSquare x) :=
      disjoint_filter.mpr fun _ _ h h' ↦ h' h.2
    have hunion : (univ.filter fun x : ZMod s ↦ x ≠ 0 ∧ IsSquare x) ∪
        (univ.filter fun x : ZMod s ↦ ¬IsSquare x) = univ.erase 0 := by
      ext x
      by_cases h0 : x = 0
      · subst h0; simp [IsSquare.zero]
      · by_cases hx : IsSquare x <;> simp [h0, hx]
    rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card]
  by_cases hb : b
  · have : #{x : ZMod s | x ≠ 0 ∧ (IsSquare x ↔ b)} = A := by simp [A, hb]
    omega
  · have : #{x : ZMod s | x ≠ 0 ∧ (IsSquare x ↔ b)} = B := by
      simp only [hb, iff_false, B]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro hx rfl
      exact hx IsSquare.zero
    omega

end RokickiConstant
