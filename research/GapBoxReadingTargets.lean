/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxTargets
import research.GapLiftSourceTargets

/-! # Consequences that use only eventual residue agreement -/

open Filter
namespace RokickiConstant.GapModel
namespace Box

def stable (x : ℕ → ℕ) := ∀ m : ℕ, 0 < m → ∀ᶠ i in atTop, x i ≡ primes i [MOD m]

/-- Unit-filtered and unfiltered membership in every intermediate field,
without growth, monotonicity or edit-count hypotheses. -/
def membershipLaw : Prop :=
  ∀ x : ℕ → ℕ, stable x → ∀ (m : ℕ) [NeZero m] (b : ℕ), 2 ≤ b →
    ∀ K : IntermediateField ℚ ℝ,
      (∀ w, filteredReading x m b w ∈ K ↔ Real.weightedResidueConstant m b w ∈ K) ∧
      (∀ w, allReading x m b w ∈ K ↔ allReading primes m b w ∈ K)

def familyLaw : Prop :=
  ∀ x : ℕ → ℕ, stable x →
    ∀ (T : Set ℝ) (ι τ : Type) (m b : ι → ℕ) [∀ i, NeZero (m i)]
      (w : ∀ i, (ZMod (m i))ˣ → ℚ) (r c : τ → ℕ) (v : τ → ℕ → ℚ),
      (∀ i, 2 ≤ b i) → (∀ j, 0 < r j) → (∀ j, 2 ≤ c j) →
      IntermediateField.adjoin ℚ (T ∪ Set.range (fun i ↦ filteredReading x (m i) (b i) (w i)) ∪
        Set.range (fun j ↦ allReading x (r j) (c j) (v j))) =
      IntermediateField.adjoin ℚ (T ∪ Set.range
        (fun i ↦ Real.weightedResidueConstant (m i) (b i) (w i)) ∪
        Set.range (fun j ↦ allReading primes (r j) (c j) (v j)))

/-- The difference from the prime sum has no finite base-b expansion of either sign. -/
def offGrid (b : ℕ) (q : ℚ) : Prop :=
  ¬∃ (k : ℕ) (z : ℤ), (b:ℝ)^k * ((q:ℝ) - ∑' i, entry b primes i) = z

def rationalLaw : Prop :=
  ∀ b c M N : ℕ, 2 ≤ b → 2 ≤ c → b.Coprime c → 0 < M →
    ∃ (q r : ℚ) (x : ℕ → ℕ), output (b*c) M N x ∧
      HasSum (entry b x) q ∧ HasSum (entry c x) r ∧
      (∑' i, entry b primes i) < q ∧ (∑' i, entry c primes i) < r ∧
      offGrid b q ∧ offGrid c r ∧
      (∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime) ∧
      containsReadings (sourceField ∅) x

end Box

end RokickiConstant.GapModel
