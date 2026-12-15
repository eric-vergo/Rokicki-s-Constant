/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapTailDecodeTargets
import research.GapCarryMean

/-! # Two successive integer tails determine the exact odd-prime gap -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

theorem twice_floor_tail {i : ℕ} (hi : 1 ≤ i) :
    2*⌊gapTail i⌋₊ = Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i +
      2*(⌊gapTail (i+1)⌋₊ / 2) := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp (n) (hn : 0 < n) : Nat.nth Nat.Prime n % 2 = 1 := by
    have := hm hn
    rw [Nat.nth_prime_zero_eq_two] at this
    exact Nat.odd_iff.mp ((Nat.prime_nth_prime n).odd_of_ne_two this.ne')
  let a := (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i)/2
  have he : 2*a = Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i := by
    have := hp i hi
    have := hp (i+1) (by omega)
    unfold a
    omega
  have hh : 2*(a:ℝ) = (Nat.nth Nat.Prime (i+1):ℝ) - Nat.nth Nat.Prime i := by
    rw [← Nat.cast_sub (hm.monotone (Nat.le_succ i))]
    exact_mod_cast he
  have hu : gapTail i = gapTail (i+1)/2 + a := by linarith [gapTail_succ i]
  rw [hu,Nat.floor_add_natCast (by have := gapTail_positive (i+1); positivity),
    show ⌊gapTail (i+1)/2⌋₊ = ⌊gapTail (i+1)⌋₊/2 by
      simpa using Nat.floor_div_natCast (gapTail (i+1)) 2]
  omega

theorem tailDecodeLaw_proof : tailDecodeLaw := by
  let Y := fun i ↦ ⌊gapTail i⌋₊
  have hd (n : ℕ) : decodeOdd Y n = Nat.nth Nat.Prime (n+1) := by
    induction n with
    | zero => simp [decodeOdd,Nat.nth_prime_one_eq_three]
    | succ n ih =>
      rw [decodeOdd,Finset.sum_range_succ,← add_assoc]
      have hm : Nat.nth Nat.Prime (n+1) < Nat.nth Nat.Prime (n+2) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n+1 < n+2 by omega)
      have he : 2*Y (n+1) = Nat.nth Nat.Prime (n+2) - Nat.nth Nat.Prime (n+1) +
          2*(Y (n+2)/2) := twice_floor_tail (by omega)
      change decodeOdd Y n + 2*(Y (n+1)-Y (n+2)/2) = Nat.nth Nat.Prime (n+2)
      omega
  refine ⟨fun _ hi ↦ twice_floor_tail hi,hd,?_⟩
  change decodeRokicki Y = Real.rokickiConstant
  unfold decodeRokicki Real.rokickiConstant
  refine tsum_congr fun n ↦ ?_
  simp [hd,Real.rokickiDigit]

end RokickiConstant.GapCarry
