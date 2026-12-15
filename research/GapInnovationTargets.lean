/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRawStrideTargets

/-! # A conditional distribution test for the two-gap innovation -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- Probability of 2g+g' = n for independent even geometric gaps of mean x.
Write n = 6 + 4j + 2b with b in {0,1}. -/
noncomputable def geometricPair (x : ℝ) (n : ℕ) : ℝ :=
  let r := 1-2/x
  let j := (n-6)/4
  if 6 ≤ n ∧ Even n then
    (1-r)*r^((n-6)/2%2)*(r^j-r^(2*j+1))
  else 0

/-- One empirical observation, with the previous signature read before
the two gaps and the prefix taken from the retained word. -/
noncomputable def innovation (j i : ℕ) := blockNumerator (i+2*j-2) 2

noncomputable def prefixAt (L j i : ℕ) (k : Fin j) := pastLabel L (i+2*k.val)

noncomputable def predecessors (I : Finset ℕ) (L j i : ℕ) :=
  I.filter fun u ↦ prefixAt L j u = prefixAt L j i ∧
    pastLabel L (u+2*j-2) = pastLabel L (i+2*j-2)

/-- Empirical conditional probability divided by reference probability.
The reference is required positive on observed innovations. -/
noncomputable def pairRatio (I : Finset ℕ) (L j : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  let J := predecessors I L j i
  ((J.filter fun u ↦ innovation j u = innovation j i).card:ℝ) /
    (J.card * geometricPair x (innovation j i))

/-- At each position average the conditional second moment with weights
proportional to squared prefix counts. A common retained set may omit outliers. -/
def innovationBudget (I : Finset ℕ) (L h : ℕ) (x : ℝ) : Prop :=
  ∀ j ≤ h, (∀ i ∈ I, 0 < geometricPair x (innovation j i)) ∧
    let m i := ((I.filter fun u ↦ prefixAt L j u = prefixAt L j i).card:ℝ)
    ∑ i ∈ I, m i * pairRatio I L j x i ≤ 5/4 * ∑ i ∈ I, m i

/-- The folding assumption is a computable restriction on the packet depth. -/
def innovationInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ h : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    ∃ L, 2 ≤ L ∧ 2*L ≤ N ∧ (1-2/log N)^(2^(L-2):ℕ) ≤ 1/16 ∧
      ∃ I ⊆ Ico N (2*N-2*h), (N:ℝ) - I.card ≤ ε*N ∧ innovationBudget I L h (log N)

def innovationCriterion : Prop := innovationInput → Irrational primeSeries

end RokickiConstant.GapCarry
