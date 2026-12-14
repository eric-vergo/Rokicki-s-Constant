/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionExchange
import RokickiConstant.General.Irrational

/-! # An algebraic input would force independence of all readings -/

open Filter Topology Real
namespace RokickiConstant.SparseDeletion

/-- A code unused by every member of a given finite projection, arbitrarily late. -/
def unusedLabels {ι : Type} (a : ι → ℕ → Prop) : Prop :=
  ∀ S : Set ι, S.Finite → ∃ᶠ k in atTop, ∀ i ∈ S, ¬ a i k

/-- A polynomial relation among the actual readings, including the baseline,
would imply transcendence of the original constant. -/
def dependenceCriterion : Prop :=
  ¬ AlgebraicIndependent ℚ (fun o : Option (ℕ → ℕ) ↦
    o.elim (primeReading baseline) pathReading) → Transcendental ℚ rokickiConstant

/-- A family with independent differences and unused labels is itself independent,
including the baseline, if the original constant is algebraic. -/
def fullSelectorLaw : Prop :=
  ∀ {ι : Type} (a : ι → ℕ → Prop), unusedLabels a →
    AlgebraicIndependent ℚ (fun i ↦ primeReading (selector (a i)) - primeReading baseline) →
    IsAlgebraic ℚ rokickiConstant →
    AlgebraicIndependent ℚ (fun o : Option ι ↦
      o.elim (primeReading baseline) (fun i ↦ primeReading (selector (a i))))

end RokickiConstant.SparseDeletion
