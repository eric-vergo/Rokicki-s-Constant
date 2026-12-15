/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedLayerCountTargets

/-! # Elimination of the common period in both ranks -/

open Finset
namespace RokickiConstant.MixedPower

theorem layerCountLaw_proof : layerCountLaw := by
  intro F k L P hL he
  constructor
  · intro hn
    have hpos : 0 < F.card := by
      by_contra! h
      have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      exact hn (by simp [parallelVectors,hempty])
    calc
      _ < P^7*F.card^7 := Nat.mul_lt_mul_of_pos_right hL (by positivity)
      _ = (F.card*P)^7 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (he.1 hn) _
  · intro hpar
    by_cases h : 1 < F.card
    · obtain ⟨R,hR,hP,hc⟩ := he.2 hpar h
      have hpow : L < (6^7)^R := by
        rw [← pow_mul,mul_comm 7, pow_mul]
        exact hL.trans_le (Nat.pow_le_pow_left hP.le _)
      have hlog : Nat.log (6^7) L < R := by
        by_cases hz : L = 0
        · simpa [hz] using hR
        · exact Nat.log_lt_of_lt_pow hz hpow
      have hh : F.card - 1 ≤ 2*k/(Nat.log (6^7) L + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr
        ((Nat.mul_le_mul_left (F.card-1) hlog).trans hc)
      rw [add_comm]
      exact (Nat.sub_le_iff_le_add).mp hh
    · exact le_trans (le_of_not_gt h) (Nat.le_add_right _ _)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.layerCountLaw_proof
