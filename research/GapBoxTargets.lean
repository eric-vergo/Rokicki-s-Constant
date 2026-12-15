/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftWheelTargets
import research.GapLiftConverseTargets
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Measure.Prod

/-! # A full rectangle of sums for two coprime bases -/

open Filter Real MeasureTheory
namespace RokickiConstant.GapModel
namespace Box

/-- All indices participate, starting with the prime 2 at zero. -/
noncomputable def entry (b : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℝ := x i / (b:ℝ)^(i+1)

/-- The upper rate concerns one witness simultaneously at all tolerances. -/
def output (B M N : ℕ) (x : ℕ → ℕ) : Prop :=
  StrictMono x ∧ (∀ i ≤ N, x i = primes i) ∧ (∀ i, primes i ≤ x i) ∧
  (∀ i, x i ≡ primes i [MOD M]) ∧ (∀ i, x i ≡ primes i [MOD 4]) ∧
  reading x = Real.rokickiConstant ∧
  (∀ m : ℕ, 0 < m → ∀ᶠ i in atTop, x i ≡ primes i [MOD m]) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((x i:ℝ)-primes i)*log (log i) ≤ ε*log i) ∧
  primeEditsNegligible x ∧
  ∀ c : ℝ, log B < c → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n

def rectangleLaw : Prop :=
  ∀ b c M N : ℕ, 2 ≤ b → 2 ≤ c → b.Coprime c → 0 < M →
    ∃ l r s t : ℝ, l < r ∧ s < t ∧
      ∀ y ∈ Set.Icc l r, ∀ z ∈ Set.Icc s t, ∃ x : ℕ → ℕ,
        output (b*c) M N x ∧ HasSum (entry b x) y ∧ HasSum (entry c x) z

def attainable (b c : ℕ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x, HasSum (entry b x) p.1 ∧ HasSum (entry c x) p.2 ∧
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, |(x i:ℝ) - primes i| ≤ A*log i) ∧
    ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ r*n}

/-- Below the threshold only a null set of pairs can occur. No coprimality
or monotonicity requirement, and no exclusion for an individual target pair. -/
def volumeLaw : Prop :=
  ∀ b c : ℕ, 2 ≤ b → 2 ≤ c → ∀ r : ℝ,
    0 ≤ r → r < log ((b:ℝ)*c) → volume (attainable b c r) = 0

/-- The code adds one digit in the last position of each block.
The modulus chain need not be coprime to either base. -/
structure Plan (B : ℕ) where
  edge : ℕ → ℕ
  mono : StrictMono edge
  amp : ℕ → ℕ
  pos : ∀ j, 0 < amp j
  chain : ∀ j, amp j ∣ amp (j+1)
  budget : Summable fun j ↦
    ((amp j * B^(edge (j+1)-edge j) : ℕ):ℝ) / 2^edge (j+1)

namespace Plan

variable {B : ℕ} (P : Plan B)

def len (j : ℕ) := P.edge (j+1) - P.edge j

abbrev Digits := ∀ j, Fin (B ^ P.len j)

noncomputable def pulse (b : ℕ) (d : P.Digits) (j : ℕ) : ℝ :=
  ((P.amp j * (d j).val : ℕ):ℝ) / (b:ℝ)^P.edge (j+1)

noncomputable def value (b : ℕ) (d : P.Digits) : ℝ := ∑' j, P.pulse b d j

end Plan

def codingLaw : Prop :=
  ∀ b c : ℕ, 2 ≤ b → 2 ≤ c → b.Coprime c → ∀ P : Plan (b*c),
    ∃ l r s t : ℝ, l < r ∧ s < t ∧
      ∀ y ∈ Set.Icc l r, ∀ z ∈ Set.Icc s t, ∃ d : P.Digits,
        P.value b d = y ∧ P.value c d = z

end Box

end RokickiConstant.GapModel
