/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.FactorComplexity
import RokickiConstant.General.ResidueRuns

/-!
# Blocks of binary digits of Rokicki's constant and their complexity under Shiu's theorem

The `k`-th binary digit of `ρ` is `1` when the `(k + 1)`-st prime `pₖ₊₁` (with `p₀ = 2`) is `3`
modulo `4`, and `0` when it is `1` modulo `4`. This file defines the blocks of consecutive
digits and the factor complexity `p(L)`, the number of distinct blocks of length `L`. Shiu's
theorem modulo `4` (`ShiuHypothesis 4`, a `Prop` hypothesis: it is not in Mathlib) gives runs of
every length of both digits, so the results of `RokickiConstant.General.FactorComplexity` apply.

## Main definitions

* `RokickiConstant.primeBlock L n`: the block of `L` digits of `ρ` beginning at position `n`.
* `RokickiConstant.primeBlockComplexity L`: the number of distinct blocks of length `L`.

## Main statements

* `RokickiConstant.ShiuHypothesis.primeBlockComplexity_add_two_le`:
  `p(L) + 2 ≤ p(L + 1)` for every `L ≥ 1`.
* `RokickiConstant.ShiuHypothesis.two_mul_le_primeBlockComplexity`: `2L ≤ p(L)` for `L ≥ 1`.
* `RokickiConstant.ShiuHypothesis.tendsto_primeBlockComplexity_sub_two_mul`: `p(L) - 2L → ∞`.
-/

open Filter

namespace RokickiConstant

/-- A block beginning at position `n` of the prime digit sequence. -/
noncomputable def primeBlock (L n : ℕ) (t : Fin L) : Fin 2 :=
  ⟨Real.rokickiDigit (n + t), Nat.lt_succ_of_le (Real.rokickiDigit_le_one _)⟩

/-- The number of distinct words of length `L` that occur among the odd prime residues. -/
noncomputable def primeBlockComplexity (L : ℕ) : ℕ := Nat.card (Set.range (primeBlock L))

/-- The blocks of `ρ` are the factors of its digit sequence `k ↦ primeBlock 1 k 0`. -/
theorem primeBlock_eq_factor (L : ℕ) :
    primeBlock L = BinarySeq.factor (fun k ↦ primeBlock 1 k 0) L :=
  rfl

/-- `primeBlockComplexity` is the factor complexity of the digit sequence of `ρ`. -/
theorem primeBlockComplexity_eq_complexity (L : ℕ) :
    primeBlockComplexity L = BinarySeq.complexity (fun k ↦ primeBlock 1 k 0) L :=
  rfl

namespace ShiuHypothesis

variable (h : ShiuHypothesis 4)
include h

/-- Shiu's theorem modulo `4` gives runs of every length of each binary digit of `ρ`. -/
theorem exists_forall_lt_primeBlock_eq (c : Fin 2) (L : ℕ) :
    ∃ s, ∀ i < L, primeBlock 1 (s + i) 0 = c := by
  have runs (a : ℕ) (ha : a.Coprime 4) (ha4 : a < 4) : ConsecutivePrimesRuns 4 a := fun L ↦ by
    obtain ⟨k, hk⟩ := h a ha L
    refine ⟨k, fun i hi ↦ ?_⟩
    have := hk i hi
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha4] at this
  rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
  · obtain ⟨s, hs⟩ := (runs 1 (by norm_num) (by norm_num)).exists_forall_lt_rokickiDigit_eq
      (fun _ ↦ Real.rokickiDigit_eq_zero_iff) L
    exact ⟨s, fun i hi ↦ Fin.ext (hs i hi)⟩
  · obtain ⟨s, hs⟩ := (runs 3 (by norm_num) (by norm_num)).exists_forall_lt_rokickiDigit_eq
      (fun _ ↦ Real.rokickiDigit_eq_one_iff) L
    exact ⟨s, fun i hi ↦ Fin.ext (hs i hi)⟩

/-- **`p(L + 1) ≥ p(L) + 2`** for the binary digits of `ρ` and every `L ≥ 1`, under Shiu's
theorem modulo `4`. -/
theorem primeBlockComplexity_add_two_le {L : ℕ} (hL : 1 ≤ L) :
    primeBlockComplexity L + 2 ≤ primeBlockComplexity (L + 1) :=
  BinarySeq.complexity_add_two_le (a := fun k ↦ primeBlock 1 k 0)
    h.exists_forall_lt_primeBlock_eq hL

/-- **`p(L) ≥ 2L`** for the binary digits of `ρ` and every `L ≥ 1`, under Shiu's theorem
modulo `4`. -/
theorem two_mul_le_primeBlockComplexity {L : ℕ} (hL : 1 ≤ L) :
    2 * L ≤ primeBlockComplexity L :=
  BinarySeq.two_mul_le_complexity (a := fun k ↦ primeBlock 1 k 0)
    h.exists_forall_lt_primeBlock_eq hL

/-- **`p(L) - 2L → ∞`** for the binary digits of `ρ`, under Shiu's theorem modulo `4`. -/
theorem tendsto_primeBlockComplexity_sub_two_mul :
    Tendsto (fun L ↦ (primeBlockComplexity L : ℤ) - 2 * L) atTop atTop :=
  BinarySeq.tendsto_complexity_sub_two_mul (a := fun k ↦ primeBlock 1 k 0)
    h.exists_forall_lt_primeBlock_eq

end ShiuHypothesis

end RokickiConstant
