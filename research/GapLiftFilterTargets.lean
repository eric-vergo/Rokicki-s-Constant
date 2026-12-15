/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftReadTargets
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Coprime-filtered readings of a growing-wheel replacement -/

open Finset
namespace RokickiConstant.GapModel

/-- Number of letters retained strictly before index k. -/
def kept (x : ℕ → ℕ) (m k : ℕ) : ℕ := Nat.count (fun i ↦ (x i).Coprime m) k

/-- A common tail with no omitted letters. -/
def aligned (x : ℕ → ℕ) (m k : ℕ) : Prop :=
  ∀ i ≥ k, x i ≡ primes i [MOD m] ∧ (primes i).Coprime m

/-- The fallback is unreachable when infinitely many letters survive. -/
noncomputable def letter (x : ℕ → ℕ) (m : ℕ) [NeZero m] (n : ℕ) : (ZMod m)ˣ :=
  let a := x (Nat.nth (fun i ↦ (x i).Coprime m) n)
  if h : a.Coprime m then ZMod.unitOfCoprime a h else 1

noncomputable def filteredReading (x : ℕ → ℕ) (m : ℕ) [NeZero m] (b : ℕ)
    (w : (ZMod m)ˣ → ℚ) : ℝ :=
  ∑' i : ℕ, (w (letter x m i) : ℝ) / b^(i+1)

noncomputable def filteredPrefix (x : ℕ → ℕ) (m : ℕ) [NeZero m] (k b : ℕ)
    (w : (ZMod m)ˣ → ℚ) : ℚ :=
  ∑ i ∈ range (kept x m k), w (letter x m i) / (b:ℚ)^(i+1)

/-- Exponent = prime count minus replacement count, without natural subtraction. -/
noncomputable def shiftFactor (x : ℕ → ℕ) (m k b : ℕ) : ℚ :=
  (b:ℚ)^kept primes m k / (b:ℚ)^kept x m k

def filteredLaw : Prop :=
  ∀ {M N : ℕ} {x : ℕ → ℕ} {y : ℝ}, wheelOutput M N x y →
    ∀ (m : ℕ) [NeZero m], (∃ k, aligned x m k) ∧
    ∀ k, aligned x m k → ∀ b : ℕ, 2 ≤ b → ∀ w : (ZMod m)ˣ → ℚ,
      let X := filteredReading x m b w
      let Y := Real.weightedResidueConstant m b w
      X = (filteredPrefix x m k b w : ℝ) + shiftFactor x m k b *
        (Y - filteredPrefix primes m k b w) ∧
      (∀ K : IntermediateField ℚ ℝ, X ∈ K ↔ Y ∈ K) ∧
      (Irrational X ↔ Irrational Y) ∧ (Transcendental ℚ X ↔ Transcendental ℚ Y)

def keptLaw : Prop :=
  ∀ {M N : ℕ} {x : ℕ → ℕ} {y : ℝ}, wheelOutput M N x y →
    ∀ (m : ℕ) [NeZero m],
    ((∀ i, primes i ∣ m → i < N) → ∀ k, kept x m k ≤ kept primes m k) ∧
    (m ∣ M → (∀ k, kept x m k = kept primes m k) ∧
      ∀ b w, filteredReading x m b w = Real.weightedResidueConstant m b w)

/-- The same modified rational realization has both signs at different moduli. -/
def shiftExampleLaw : Prop :=
  ∃ (q : ℚ) (x : ℕ → ℕ), wheelOutput 4 8 x q ∧ x 8 = 27 ∧ x 9 = 29 ∧
    reading x = Real.rokickiConstant ∧ aligned x 3 9 ∧ aligned x 23 9 ∧
    ∀ b : ℕ, 2 ≤ b → shiftFactor x 3 9 b = b ∧ shiftFactor x 23 9 b = (b:ℚ)⁻¹

end RokickiConstant.GapModel
