/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.FortyTwoDegree
import research.external.FortyTwoWitness

/-! # Degrees for finite sets of positive quadratic tests -/

open Polynomial NumberField Erdos980
open RokickiConstant.IntegralSplitting
namespace RokickiConstant.FortyTwoNonresidue

/-- Insert one quadratic binomial for each selected rational prime. -/
noncomputable def pattern (S : Finset ℕ) : ℤ[X] :=
  tests * ∏ q ∈ S, (X ^ 2 - C (q : ℤ))

theorem pattern_monic (S : Finset ℕ) : (pattern S).Monic :=
  tests_monic.mul (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ (by decide))

private theorem pattern_insert (S : Finset ℕ) {q : ℕ} (h : q ∉ S) :
    pattern (insert q S) = pattern S * (X ^ 2 - C (q : ℤ)) := by
  rw [pattern, pattern, Finset.prod_insert h, mul_left_comm, mul_comm (X ^ 2 - C (q : ℤ))]

theorem pattern_split (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 42) :
    (reduction p (pattern S)).Splits ↔ eligible p ∧ ∀ q ∈ S, IsSquare (q : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hn (by decide)
  induction S using Finset.induction_on with
  | empty => simpa [pattern] using tests_split hp hn
  | @insert q S h ih =>
    rw [pattern_insert S h]
    unfold reduction at ih ⊢
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_C, map_natCast, splits_mul ((pattern_monic S).map _).ne_zero
        (X_pow_sub_C_ne_zero (by decide : 0 < 2) _)]
    refine (and_congr_left' ih).trans ?_
    rw [
      X_pow_sub_C_splits_iff_isKthPower (by decide : 0 < 2) (IsPrimitiveRoot.neg_one p hp2)]
    have hs : IsKthPower 2 (q : ZMod p) ↔ IsSquare (q : ZMod p) :=
      ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm.trans (pow_two _)⟩,
        fun ⟨a, ha⟩ ↦ ⟨a, (pow_two _).trans ha.symm⟩⟩
    rw [hs, Finset.forall_mem_insert]
    tauto

private theorem roots_square {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 7)
    (hs : ∀ r ∈ S, (r : ZMod p) ≠ 0 ∧ IsSquare (r : ZMod p))
    {R : Type*} [CommRing R] [IsDomain R] (x : R) (hx : aeval x (pattern S) = 0) :
    ∃ d : ℤ, x ^ 42 = d ∧ (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [pattern, map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hx
  rcases hx with ht | ⟨r, hr, he⟩
  · rcases eval_tests x ht with h | h
    · exact ⟨1, by simpa using h, by simp, by simp⟩
    · refine ⟨2, by simpa using h, ?_, ?_⟩
      · rw [Int.cast_ofNat, ← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
      · rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
        exact h8
  · rw [map_sub, map_pow, aeval_X, aeval_C, map_natCast, sub_eq_zero] at he
    refine ⟨(r : ℤ) ^ 21, ?_, ?_, ?_⟩
    · rw [show 42 = 2 * 21 from rfl, pow_mul, he, Int.cast_pow, Int.cast_natCast]
    · rw [Int.cast_pow, Int.cast_natCast]
      exact pow_ne_zero _ (hs r hr).1
    · rw [Int.cast_pow, Int.cast_natCast]
      exact (hs r hr).2.pow _

private theorem degree_step {S : Finset ℕ} {q p : ℕ} (h : q ∉ S) (hp : p.Prime)
    (h42 : p % 42 = 1) (h8 : p % 8 = 1 ∨ p % 8 = 7)
    (hs : ∀ r ∈ S, (r : ZMod p) ≠ 0 ∧ IsSquare (r : ZMod p)) (ha : ¬ IsSquare (q : ZMod p)) :
    Module.finrank ℚ (FieldOf (pattern (insert q S))) =
      Module.finrank ℚ (FieldOf (pattern S)) * 2 := by
  have hn := nonsquare_of_residue (pattern_monic S) hp h42 (roots_square hp h8 hs)
    (a := (q : ℤ)) (by simpa using ha)
  have H := @degree_mul_quadratic _ ((pattern_monic S).map (Int.castRingHom ℚ))
    (FieldOf (pattern S)) _ _ (IsSplittingField.splittingField _) (q : ℤ) hn
  unfold FieldOf rationalModel
  rw [pattern_insert S h, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_C, map_natCast]
  simpa using! H

/-- Every tested prime other than the duplicate at seven contributes a factor two. -/
theorem pattern_degree (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 7) :
    Module.finrank ℚ (FieldOf (pattern S)) = Module.finrank ℚ (FieldOf tests) * 2 ^ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · subst S
      rw [show pattern ∅ = tests by simp [pattern]]
      simp
    have hex : ∃ q ∈ S, q = 3 → S.erase q = ∅ := by
      by_cases hall : ∀ q ∈ S, q = 3
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr he
        refine ⟨q, hq, fun _ ↦ Finset.eq_empty_of_forall_notMem fun r hr ↦ ?_⟩
        obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
        exact hne ((hall r hr).trans (hall q hq).symm)
      · push Not at hall
        obtain ⟨q, hq, hne⟩ := hall
        exact ⟨q, hq, fun e ↦ (hne e).elim⟩
    obtain ⟨q, hq, hfirst⟩ := hex
    let T := S.erase q
    have ht : q ∉ T := Finset.notMem_erase _ _
    have hT : T ⊂ S := Finset.erase_ssubset hq
    have hstep : Module.finrank ℚ (FieldOf (pattern (insert q T))) =
        Module.finrank ℚ (FieldOf (pattern T)) * 2 := by
      by_cases h₃ : q = 3
      · have h0 : T = ∅ := hfirst h₃
        apply degree_step ht both_patterns_occur.1.1.1 (by decide) (by decide) (by simp [h0])
        simpa [h₃] using both_patterns_occur.1.2.1
      · obtain ⟨hq', h₂, h₇⟩ := hS q hq
        obtain ⟨p, hp, hm, hs, ha⟩ := separating_prime T (fun r hr ↦
          ⟨(hS r (hT.1 hr)).1, (hS r (hT.1 hr)).2.1⟩) hq' h₂ h₃ h₇ ht
        exact degree_step ht hp (by omega) (by omega) hs ha
    have hi := ih T hT (fun r hr ↦ hS r (hT.1 hr))
    rw [hi, mul_assoc, ← pow_succ, ← Finset.card_insert_of_notMem ht] at hstep
    have heq : insert q T = S := Finset.insert_erase hq
    rw [heq] at hstep
    exact hstep

end RokickiConstant.FortyTwoNonresidue
