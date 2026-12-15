/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassTargets
import research.PrimeBinaryWordTargets
import RokickiConstant.General.Irrational

/-! # Word counts for balanced residue partitions and quadratic character readings -/

open Finset
open scoped Classical
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Binary

variable {q : ℕ} [NeZero q]

/-- Arbitrary assignments at primes dividing q are allowed. -/
def partitionWordLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ w : (ZMod q)ˣ → Fin 2, balanced w → wordLaw (digits w) ∧
    ∀ z : ℕ → Fin 2, (∀ i (h : (Nat.nth Nat.Prime i).Coprime q),
      z i = w (ZMod.unitOfCoprime (Nat.nth Nat.Prime i) h)) → wordLaw z

noncomputable def rule (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) : Fin 2 :=
  if (χ u.val).re = 1 then 0 else 1

/-- Every binary reading separating the signs, including imprimitive characters.
The full sequence starts at prime 2 and retains the value of f at zero. -/
def quadraticWordLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.IsQuadratic →
    balanced (rule χ) ∧ wordLaw (digits (rule χ)) ∧
    ∀ f : ℂ → Fin 2, f 1 ≠ f (-1) →
      wordLaw (fun i ↦ f (χ (Nat.nth Nat.Prime i)))

/-- Coefficients of Real.legendreConstant in base two, including p = ℓ. -/
noncomputable def legendreBits (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Fin 2 :=
  if Real.legendreChar ℓ (Nat.nth Nat.Prime i) = -1 then 1 else 0

def legendreWordLaw (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  wordLaw (legendreBits ℓ) ∧
    Real.legendreConstant ℓ 2 = ∑' i, ((legendreBits ℓ i).val:ℝ) / 2 ^ (i+1)

end RokickiConstant.PrimeClass
