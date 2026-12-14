/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareGlobalTargets
import research.external.EvenSquareRanks
import RokickiConstant.General.Irrational

/-! # A finite digit deletion formula for the class-three probability -/

open Finset
namespace RokickiConstant.EvenSquares

/-- Binary digits after omitting the forced and repeated tests. -/
noncomputable def bit (b i : ℕ) : ℕ := if Nat.nth (fresh b) i % 4 = 3 then 1 else 0

theorem bit_le (b i : ℕ) : bit b i ≤ 1 := by unfold bit; split <;> decide

theorem classMass_eq (b : ℕ) : classMass b = binaryTail (bit b) 0 := by
  rw [binaryTail_zero, classMass]
  apply tsum_congr
  intro i
  unfold bit
  split <;> simp

private theorem prime_count {b q : ℕ} (hb : 2 ≤ b) (hq : b < q)
    [DecidablePred (fresh b)] :
    Nat.count Nat.Prime q = Nat.count (fresh b) q + deletions b + 1 := by
  classical
  let S := (range q).filter Nat.Prime
  let T := S.filter (· ≠ 2)
  have hs : S.card = T.card + 1 := by
    have he : S.filter (fun r ↦ ¬ r ≠ 2) = {2} := by
      ext r
      simp only [S, ne_eq, Decidable.not_not, mem_filter, mem_singleton, and_iff_right_iff_imp,
        mem_range]
      rintro rfl
      exact ⟨by omega, Nat.prime_two⟩
    rw [← card_filter_add_card_filter_not (s := S) (p := (· ≠ 2)), he, card_singleton]
  have ht : T.filter (fresh b) = (range q).filter (fresh b) := by
    ext r
    simp only [T, S, mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1.1, h.2⟩, fun h ↦ ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2⟩⟩
  have hd : (T.filter fun r ↦ ¬ fresh b r).card = deletions b := by
    unfold deletions
    congr 1
    ext r
    simp only [T, S, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨⟨_, hr⟩, hn⟩, hf⟩
      have hd : r ∣ b := by by_contra e; exact hf ⟨hr, hn, Or.inl e⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd), hr, hn, hf⟩
    · rintro ⟨hl, hr, hn, hf⟩
      exact ⟨⟨⟨by omega, hr⟩, hn⟩, hf⟩
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, hs,
    ← card_filter_add_card_filter_not (s := T) (p := fresh b), ht, hd]

/-- Once the prime exceeds the radix, the two enumerations have a constant offset. -/
theorem nth_shift {b n : ℕ} (hb : 2 ≤ b) (hn : b ≤ n + 2) :
    Nat.nth (fresh b) n = oddPrime (n + deletions b) := by
  classical
  let q := Nat.nth (fresh b) n
  have hq : fresh b q := Nat.nth_mem_of_infinite (fresh_infinite hb) n
  have hlt : b < q := by
    have H := Nat.nth_strictMono (fresh_infinite hb)
    have h0 := (Nat.nth_mem_of_infinite (fresh_infinite hb) 0).1.two_le
    have h2 := (Nat.nth_mem_of_infinite (fresh_infinite hb) 0).2.1
    have he := H.add_le_nat n 0
    simp only [add_zero] at he
    unfold q
    omega
  have he := prime_count hb hlt
  rw [show Nat.count (fresh b) q = n from Nat.count_nth_of_infinite (fresh_infinite hb) n] at he
  unfold oddPrime
  rw [← he, Nat.nth_count hq.1]

theorem tail_eq {b N : ℕ} (hb : 2 ≤ b) (hN : b ≤ N) :
    binaryTail (bit b) N = binaryTail Real.rokickiDigit (N + deletions b) := by
  unfold binaryTail
  apply tsum_congr
  intro k
  unfold bit
  rw [nth_shift hb (by omega : b ≤ N + k + 2), Nat.add_right_comm N k]
  rfl

/-- Deleting k digits multiplies the series by 2^k up to a rational correction. -/
theorem affine_mass {b : ℕ} (hb : 2 ≤ b) :
    ∃ r : ℚ, classMass b = 2 ^ deletions b * Real.rokickiConstant + r := by
  have H := two_pow_mul_tsum_sub_binaryTail (bit_le b) b
  rw [← binaryTail_zero, ← classMass_eq, tail_eq hb le_rfl] at H
  have G := two_pow_mul_tsum_sub_binaryTail Real.rokickiDigit_le_one (b + deletions b)
  rw [pow_add] at G
  refine ⟨((∑ i ∈ range b, (bit b i : ℚ) * 2 ^ (b - 1 - i)) -
    (∑ i ∈ range (b + deletions b), (Real.rokickiDigit i : ℚ) *
      2 ^ (b + deletions b - 1 - i))) / 2 ^ b, ?_⟩
  push_cast
  unfold Real.rokickiConstant
  rw [← H, ← G]
  field_simp
  ring

/-- Every fixed radix has an irrational class-three probability. -/
theorem irrational_mass {b : ℕ} (hb : 2 ≤ b) : Irrational (classMass b) := by
  obtain ⟨r, hr⟩ := affine_mass hb
  rw [hr, irrational_add_ratCast_iff]
  have H := (irrational_natCast_mul_iff (n := 2 ^ deletions b)).mpr
    ⟨by positivity, Real.irrational_rokickiConstant'⟩
  simpa using H

end RokickiConstant.EvenSquares
