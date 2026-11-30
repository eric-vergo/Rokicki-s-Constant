/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShiftedRidoutTargets

/-! # Integer translations in the two-adic convergent criterion -/

open Filter Real Topology

namespace RokickiConstant.ThirdGrid

/-- Every ordinary convergent translates by the same integer as the real number. -/
theorem convergent_add_intCast (x : ℝ) (s : ℤ) (n : ℕ) :
    (x + s).convergent n = x.convergent n + s := by
  cases n with
  | zero => simp
  | succ n => simp; abel

/-- The reduced numerator of an integer translate has no cancellation factor. -/
theorem translated_num (r : ℚ) (s : ℤ) : (r + s).num = r.num + s * r.den := by
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hh := (r + s).num_div_den
  rw [Rat.add_intCast_den] at hh
  have hr := (div_eq_iff hd).mp r.num_div_den
  have he := (div_eq_iff hd).mp hh
  exact_mod_cast (show ((r+s).num : ℚ) = (r.num : ℚ) + (s:ℚ)*r.den by
    rw [he, hr, add_mul])

/-- A fixed translated numerator escaping the two-adic bound forces transcendence,
assuming the stated one-place Ridout theorem. -/
theorem shiftedRidoutLaw_proof : shiftedRidoutLaw := by
  intro x s hx hR hshift
  obtain ⟨ε,hε,hf⟩ := hshift
  have H : FrequentLargeTwoPart (x+s) := by
    refine ⟨ε,hε,hf.mono fun n hn ↦ ?_⟩
    dsimp only
    rw [convergent_add_intCast, Rat.add_intCast_den]
    exact ⟨hn.1,true,by simpa [valuationEntry,translated_num] using hn.2⟩
  have htrans := transcendental_of_frequentLargeTwoPart (hx.add_intCast s) hR H
  intro ha
  apply htrans
  apply ha.add
  simpa using (isAlgebraic_algebraMap (A := ℝ) (s : ℚ))

/-- The criterion at any fixed shift for Rokicki's constant. -/
theorem transcendental_rokickiConstant_of_frequentShiftedNumerator (s : ℤ) (hR : RidoutAtTwo)
    (h : FrequentShiftedNumerator rokickiConstant s) : Transcendental ℚ rokickiConstant :=
  shiftedRidoutLaw_proof _ s irrational_rokickiConstant' hR h

#print axioms transcendental_rokickiConstant_of_frequentShiftedNumerator

end RokickiConstant.ThirdGrid
