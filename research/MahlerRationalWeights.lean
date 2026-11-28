/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerNativeWeights
import research.MahlerWeightAffine
import research.MahlerWeightPrimitive

/-! # Mahler independence of nonconstant rational weights on the native prime enumeration -/

namespace RokickiConstant

/-- One and the dilations of a nonconstant rational weight series are jointly independent
over the rational function field in every integer radix, after any characteristic-zero
field extension. -/
theorem ShiuHypothesis.independentNativeWeightDilates {q b : ℕ} [NeZero q]
    (h : ShiuHypothesis q) (hb : 2 ≤ b) (w : (ZMod q)ˣ → ℚ) (hn : ∃ u v, w u ≠ w v)
    (K : Type*) [Field K] [CharZero K] :
    IndependentNativeWeightDilates K b (by omega) (fun u ↦ (w u : K)) := by
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨W, c, a, hc, he, hw⟩ := exists_primitive_weight w hn
  obtain ⟨u, v, huv⟩ := hw p hp
  have hi := (h.independentNativeWeightDilates_of_mod hb hpb W huv K).affine
    (by exact_mod_cast hc : (c : K) ≠ 0) (a : K)
  convert hi using 2
  rename_i x
  exact_mod_cast he x

end RokickiConstant
