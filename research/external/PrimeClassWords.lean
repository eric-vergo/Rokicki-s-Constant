/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassInput
import research.PrimeClassDecoding

/-! # Frequent words for all balanced reduced-class partitions -/

namespace RokickiConstant.PrimeClass

theorem partitionWordLaw_proof (q : ℕ) [NeZero q] : partitionWordLaw q :=
  partition_of_inputs (inputLaw_proof q)

theorem quadraticWordLaw_proof (q : ℕ) [NeZero q] : quadraticWordLaw q :=
  quadratic_of_partition (partitionWordLaw_proof q)

theorem legendreWordLaw_proof (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : legendreWordLaw ℓ :=
  legendre_of_quadratic hℓ (quadraticWordLaw_proof ℓ)

theorem legendreDigitLaw_proof (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : legendreDigitLaw ℓ :=
  decoded_legendre (legendreWordLaw_proof ℓ hℓ)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem legendre_five : legendreWordLaw 5 :=
  legendreWordLaw_proof 5 (by decide)

theorem legendre_five_digits : legendreDigitLaw 5 :=
  legendreDigitLaw_proof 5 (by decide)

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.partitionWordLaw_proof
#print axioms RokickiConstant.PrimeClass.quadraticWordLaw_proof
#print axioms RokickiConstant.PrimeClass.legendreWordLaw_proof
#print axioms RokickiConstant.PrimeClass.legendre_five
#print axioms RokickiConstant.PrimeClass.legendreDigitLaw_proof
#print axioms RokickiConstant.PrimeClass.legendre_five_digits
