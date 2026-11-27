/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.PredictionSpectrumTargets

/-!
# Statements for transferring the error spectrum to the prime counts

The targets `errorSpectrum` and `quarterExample` of `research.PredictionSpectrumTargets` concern
the actual counts of eligible primes. This file splits the transfer into independently checkable
statements, without proofs.

* `errorNecessity`: every limiting error of a congruence rule is admissible.
* `errorSufficiency`: every admissible value is the limiting error of some rule.
* `liftRealizes`: an explicit deterministic rule realizes each mixture `mixedError N (a/d) (b/d)`.
  It observes `P` modulo `d Q_K` with `K = N + d`, writes the residue as `γ + j Q_K` with
  `γ < Q_K` and `j < d`, flips the correct answer on the classes resolved by the first `N` signs
  when `j < a`, and answers yes on the unresolved classes when `j < b`.
* `canonicalRate` and `canonicalMultiplicity`: for the modulus `Q_N`, the limiting error of the
  rule answering yes exactly on a set `S` of eligible classes is `(j + k + (U - 2k)E) / H`, and
  exactly `binom(R, j) binom(U, k)` such sets have this error.
-/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

/-- Every limiting error of a deterministic congruence rule is admissible. -/
def errorNecessity : Prop := ∀ v : ℝ, attained v → admissibleError v

/-- Every admissible value is the limiting error of a deterministic congruence rule. -/
def errorSufficiency : Prop := ∀ v : ℝ, admissibleError v → attained v

/-- The index `K = N + d` of the canonical modulus used by the lift rule. Every prime factor of `d`
divides `Q_K`. -/
def liftLevel (N d : ℕ) : ℕ := N + d

/-- The deterministic lift rule on a residue `r` modulo `d Q_K`. The index of the lift is
`r / Q_K`. On classes where `2, r₁, …, r_N` are all predicted squares it answers yes when the
index is below `b`. Elsewhere it reverses the answer of `firstMissingRule N` when the index is
below `a`. -/
def liftRule (N d a b r : ℕ) : Prop :=
  ((∀ k < N, classSign r (k + 1)) ∧ r / predictionModulus (liftLevel N d) < b) ∨
    (¬(∀ k < N, classSign r (k + 1)) ∧
      (firstMissingRule N r ↔ ¬r / predictionModulus (liftLevel N d) < a))

/-- The lift rule realizes the mixture with resolved flip fraction `a / d` and unresolved yes
fraction `b / d`. -/
def liftRealizes : Prop :=
  ∀ N d a b : ℕ, 0 < d → a ≤ d → b ≤ d →
    Tendsto (disagreement (d * predictionModulus (liftLevel N d)) (liftRule N d a b)) atTop
      (𝓝 (mixedError N ((a : ℚ) / d) ((b : ℚ) / d)))

open Classical in
/-- The eligible reduced classes modulo `Q_N`: those on whose primes `2` is a square. -/
noncomputable def eligibleClasses (N : ℕ) : Finset ℕ :=
  {c ∈ Finset.range (predictionModulus N) | c.Coprime (predictionModulus N) ∧ classSign c 0}

open Classical in
/-- The eligible classes modulo `Q_N` on which `r₁, …, r_N` are also squares. -/
noncomputable def unresolvedClasses (N : ℕ) : Finset ℕ :=
  {c ∈ eligibleClasses N | ∀ k < N, classSign c (k + 1)}

open Classical in
/-- The eligible classes modulo `Q_N` on which one of `r₁, …, r_N` is a nonsquare. -/
noncomputable def resolvedClasses (N : ℕ) : Finset ℕ :=
  {c ∈ eligibleClasses N | ¬∀ k < N, classSign c (k + 1)}

open Classical in
/-- The number of resolved classes on which answering yes exactly on `S` is wrong. -/
noncomputable def resolvedWrong (N : ℕ) (S : Finset ℕ) : ℕ :=
  #{c ∈ resolvedClasses N | c ∈ S ↔ ¬firstMissingRule N c}

/-- The number of unresolved classes on which the rule answers yes. -/
noncomputable def unresolvedYes (N : ℕ) (S : Finset ℕ) : ℕ :=
  #(unresolvedClasses N ∩ S)

/-- The limiting error `(j + k + (U - 2k)E) / H` with `H` eligible and `U` unresolved classes. -/
noncomputable def canonicalError (N j k : ℕ) : ℝ :=
  (j + k + ((#(unresolvedClasses N) : ℝ) - 2 * k) * binaryTail rokickiDigit N) /
    #(eligibleClasses N)

/-- Class counts and the limiting error of every rule given by a set of eligible classes. -/
def canonicalRate : Prop :=
  ∀ N : ℕ, 2 * #(eligibleClasses N) = (predictionModulus N).totient ∧
    2 ^ N * #(unresolvedClasses N) = #(eligibleClasses N) ∧
    ∀ S ⊆ eligibleClasses N,
      Tendsto (disagreement (predictionModulus N) (· ∈ S)) atTop
        (𝓝 (canonicalError N (resolvedWrong N S) (unresolvedYes N S)))

open Classical in
/-- Each error is attained by exactly `binom(R, j) binom(U, k)` sets of eligible classes. In
particular distinct pairs `(j, k)` give distinct errors. -/
def canonicalMultiplicity : Prop :=
  ∀ N j k : ℕ, j ≤ #(resolvedClasses N) → k ≤ #(unresolvedClasses N) →
    #{S ∈ (eligibleClasses N).powerset |
        canonicalError N (resolvedWrong N S) (unresolvedYes N S) = canonicalError N j k} =
      (#(resolvedClasses N)).choose j * (#(unresolvedClasses N)).choose k

end RokickiConstant.PNT.ModulusTargets
