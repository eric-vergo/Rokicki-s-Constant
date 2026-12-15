/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassWords
import RokickiConstant.General.Decoding

/-! # Floor digits of the numbers represented by frequent-word streams -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag MarkedMoments.Lag.Binary

/-- Digit i+1 after the point, taking the terminating expansion at dyadics. -/
noncomputable def digit (x : ℝ) (i : ℕ) : Fin 2 :=
  ⟨⌊2 ^ (i+1) * x⌋₊ % 2, Nat.mod_lt _ (by decide)⟩

def decodingLaw : Prop :=
  ∀ z : ℕ → Fin 2, wordLaw z →
    digit (∑' i, ((z i).val:ℝ) / 2 ^ (i+1)) = z

def legendreDigitLaw (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  digit (legendreConstant ℓ 2) = legendreBits ℓ ∧ wordLaw (digit (legendreConstant ℓ 2))

/-- The length-one escape statement excludes an eventually all-one tail. -/
theorem decodingLaw_proof : decodingLaw := by
  intro z hz
  obtain ⟨c,_,h,_⟩ := hz
  have hu (N : ℕ) : ∃ k, N ≤ k ∧ (z k).val ≠ 1 := by
    obtain ⟨n,hn,hN⟩ := ((h 0 le_rfl).and (eventually_ge_atTop N)).exists
    let w : Words.Loops.Block 1 := fun _ ↦ 1
    have hm := hn 1 0 (by decide) (by simp) {w} (by simp)
    have hc : 0 < (omitted z n 1 {w}).card := by
      exact_mod_cast (exp_pos _).trans_le hm
    obtain ⟨i,hi⟩ := card_pos.mp hc
    obtain ⟨hs,hw⟩ := mem_filter.mp hi
    refine ⟨i,hN.trans (mem_Ico.mp hs).1,fun hi ↦ hw ?_⟩
    apply mem_singleton.mpr
    funext j
    have hj : j.val = 0 := by omega
    apply Fin.ext
    simpa [Words.Loops.word, w, hj] using hi
  funext i
  apply Fin.ext
  exact nat_floor_two_pow_mul_tsum_mod_two (fun k ↦ Nat.le_of_lt_succ (z k).isLt) hu i

theorem decoded_legendre {ℓ : ℕ} [Fact ℓ.Prime] (h : legendreWordLaw ℓ) : legendreDigitLaw ℓ := by
  unfold legendreDigitLaw
  rw [h.2, decodingLaw_proof _ h.1]
  exact ⟨rfl,h.1⟩

#print digit
#print legendreDigitLaw

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.decodingLaw_proof
#print axioms RokickiConstant.PrimeClass.decoded_legendre
