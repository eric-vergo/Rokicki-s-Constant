/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassWeighted

/-! # One zero weight and a genuine one-quarter binary reading -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass
namespace Checks

def singletonFive (u : (ZMod 5)ˣ) : Fin 2 := if u = 1 then 1 else 0

noncomputable def sparseFive (u : (ZMod 5)ˣ) : ℝ :=
  (if u = 1 then 1 else 0) - (if u = -1 then 1 else 0)

private theorem two : coprimePrime 5 0 = 2 := by
  have h : Nat.count (fun p ↦ p.Prime ∧ p.Coprime 5) 2 = 0 := by decide
  rw [coprimePrime,← h]
  exact Nat.nth_count (by decide)

private theorem eleven : coprimePrime 5 3 = 11 := by
  have h : Nat.count (fun p ↦ p.Prime ∧ p.Coprime 5) 11 = 3 := by decide
  rw [coprimePrime,← h]
  exact Nat.nth_count (by decide)

/-- The initial eligible prime is two. Omitting five places eleven at rank three. -/
theorem samples :
    slopeSign 1 4 (digits singletonFive) 0 = 1/4 ∧
    slopeSign 1 4 (digits singletonFive) 3 = -(3/4) ∧
    sparseFive (coprimePrimeUnit 5 0) = 0 ∧ sparseFive (coprimePrimeUnit 5 3) = 1 := by
  have h (k : ℕ) (t : ℕ) (hk : coprimePrime 5 k = t) (u : (ZMod 5)ˣ) :
      coprimePrimeUnit 5 k = u ↔ (t : ZMod 5) = u.val := by
    rw [← Units.val_inj,coe_coprimePrimeUnit,hk]
  have he := h 0 2 two
  have he' := h 3 11 eleven
  have h₁ := (he 1).not.mpr (by decide)
  have h₂ := (he (-1)).not.mpr (by decide)
  have h₃ := (he' 1).mpr (by decide)
  have h₄ := (he' (-1)).not.mpr (by decide)
  norm_num [slopeSign,MarkedMoments.Lag.Words.Loops.slopeWeight,digits,singletonFive,
    sparseFive,h₁,h₂,h₃,h₄,show (1:(ZMod 5)ˣ) ≠ -1 by decide]

theorem quarter : slopeLeadLaw 1 4 (digits singletonFive) ∧
    slopeBudgetLaw 1 4 (digits singletonFive) := by
  apply slopeInputLaw_proof 5 1 4 (by decide) (by decide)
  have he : (univ.filter fun u ↦ singletonFive u = 1) = {1} := by
    ext u
    simp [singletonFive]
  rw [he,card_singleton]
  decide

theorem sparse : (∑ u, sparseFive u) = 0 ∧
    ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ (log n)^A →
      ∀ f, weightedBudget (sparseFive ∘ coprimePrimeUnit 5) n P f →
        (n:ℝ) ≤ 120000 * (log n)^(2*A+6) * ∑ i ∈ Ico n (2*n), f i := by
  have hu (u) : |sparseFive u| ≤ 1 := by
    unfold sparseFive
    split_ifs <;> norm_num
  have hn : (1:ℝ) ≤ ↑(1:ℕ) * |sparseFive 1| := by
    norm_num [sparseFive,show (1:(ZMod 5)ˣ) ≠ -1 by decide]
  refine ⟨by simp [sparseFive,sum_sub_distrib],?_⟩
  intro A
  filter_upwards [weightedCostLaw_proof 5 1 (by decide) A] with n h P hp f hf
  simpa only [Nat.cast_ofNat,Nat.cast_one,one_pow,mul_one,
    show (1200:ℝ)*(2*5)^2=120000 by norm_num] using h P hp sparseFive hu ⟨1,hn⟩ f hf

end Checks
end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.Checks.samples
#print axioms RokickiConstant.PrimeClass.Checks.quarter
#print axioms RokickiConstant.PrimeClass.Checks.sparse
