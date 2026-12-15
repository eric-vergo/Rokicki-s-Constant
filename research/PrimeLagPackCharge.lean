/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackTransport

/-! # Finite comparison with the common odd divisor -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

theorem chargeLaw_proof : chargeLaw := by
  intro n D M S hn hs h
  obtain ⟨g,k,hg,hd,hw,hp⟩ := oddWalkLaw_proof D S hn hs
  have hc := odd_frame (hw.transport fun d h₁ ↦ step_frame (h d h₁))
  refine ⟨g,hg,hd,?_⟩
  refine (Nat.mul_le_mul_left (S.card*max 1 g) hc).trans ?_
  exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul_right M hp)

theorem core.card_le {g D : ℕ} {S : Finset ℕ} (hc : core S g) (hs : S ⊆ Icc 1 D) :
    S.card * max 1 g ≤ D := by
  by_cases hg : g = 0
  · simpa [hg,Nat.card_Icc] using card_le_card hs
  rw [max_eq_right (by omega : 1 ≤ g)]
  refine (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp ?_
  have hb (d : ℕ) (hd : d ∈ S) : d / g * g = d := by
    obtain ⟨j,hj⟩ := hc.2.1 (by omega) d hd
    exact Nat.div_mul_cancel (dvd_iff_exists_eq_mul_left.mpr ⟨_,hj⟩)
  refine le_trans (card_le_card_of_injOn (fun d ↦ d/g)
    (t := Icc 1 (D/g)) ?_ ?_) (by simp [Nat.card_Icc])
  · intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hd)
    refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right h₂⟩
    by_contra! hn
    have := hb d hd
    change d/g < 1 at hn
    rw [Nat.lt_one_iff.mp hn,zero_mul] at this
    omega
  intro d hd e he heq
  exact (hb d hd).symm.trans ((congrArg (· * g) heq).trans (hb e he))

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.chargeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.core.card_le
