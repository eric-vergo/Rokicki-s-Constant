/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSignatureTargets
import research.GapTailDecode
import research.GapTailParity
import research.GapCollisionPeriod

/-! # A backward congruence for the terminal integer -/

open Filter Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem label_step {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    blockNumerator n (L+1) + ⌊gapTail (n+(L+1))⌋₊ =
      2 * (blockNumerator n L + ⌊gapTail (n+L)⌋₊) + ⌊gapTail (n+L+1)⌋₊ % 2 := by
  rw [blockNumerator,← add_assoc]
  have := twice_floor_tail (show 1 ≤ n+L by omega)
  omega

theorem label_congr {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hp : ∀ k, ⌊gapTail (n+k)⌋₊ % 2 = ⌊gapTail (m+k)⌋₊ % 2) (L : ℕ) :
    blockNumerator n L + ⌊gapTail (n+L)⌋₊ ≡
      blockNumerator m L + ⌊gapTail (m+L)⌋₊ [MOD 2^L] := by
  induction L with
  | zero => unfold Nat.ModEq; rw [pow_zero,Nat.mod_one,Nat.mod_one]
  | succ L ih =>
    rw [label_step hn,label_step hm,pow_succ',add_assoc n L,add_assoc m L,hp]
    exact (ih.mul_left' 2).add_right _

theorem pastLabelLawAt_of_divisibility {T : ℕ → ℕ}
    (hT : ∀ t : ℕ, 0 < t → ∀ᶠ N in atTop, t ∣ T N) : pastLabelLawAt T := by
  intro hq
  obtain ⟨t,ht,hp⟩ := rational_phase hq
  obtain ⟨a,ha⟩ := eventually_atTop.1 hp
  filter_upwards [hT _ ht,eventually_ge_atTop (2*a+2)]
    with N hd ha' L hL i hi j hj he hf
  have hu : i ≡ j [MOD t] := Nat.ModEq.of_dvd hd he
  have hv := ha a le_rfl i (by omega) j (by omega) hu
  have hw : ⌊gapTail i⌋₊ = ⌊gapTail j⌋₊ := by omega
  have hs (k : ℕ) : ⌊gapTail (i-L+k)⌋₊%2 = ⌊gapTail (j-L+k)⌋₊%2 :=
    ha a le_rfl _ (by omega) _ (by omega)
      ((hu.sub (by omega : L ≤ i) (by omega : L ≤ j) Nat.ModEq.rfl).add_right k)
  have hh := label_congr (by omega : 1 ≤ i-L) (by omega : 1 ≤ j-L) hs L
  rw [Nat.sub_add_cancel (by omega : L ≤ i),Nat.sub_add_cancel (by omega : L ≤ j),hw] at hh
  exact Nat.ModEq.add_right_cancel' _ hh

theorem pastLabelLaw_proof : pastLabelLaw :=
  pastLabelLawAt_of_divisibility collisionPeriodLaw_proof.2.2

end RokickiConstant.GapCarry
