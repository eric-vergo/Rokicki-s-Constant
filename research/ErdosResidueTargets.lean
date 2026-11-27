/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex, Claude (Anthropic)
-/
import RokickiConstant.General.ErdosResidueCountermodel

/-! # What congruence information alone can establish about the Erdős prime series -/

open Filter Set
open scoped Topology

namespace RokickiConstant.ErdosResidueTargets

noncomputable abbrev p (n : ℕ) := Nat.nth Nat.Prime n

/-- The actual weighted series converges to the given real. -/
def hasValue (x : ℕ → ℕ) (v : ℝ) := HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) v

/-- Preserve any prescribed initial segment and every residue modulo M. -/
def preserves (x : ℕ → ℕ) (M N : ℕ) : Prop :=
  StrictMono x ∧ (∀ n < N, x n = p n) ∧ ∀ n, x n ≡ p n [MOD M]

/-- Candidate with the original binary residue digits, target value four, and two possible
increments to each consecutive prime gap. -/
def valueFour : Prop := ∃ x : ℕ → ℕ, preserves x 4 1 ∧ hasValue x 4 ∧
  ∀ n, x (n + 1) - x n = p (n + 1) - p n ∨ x (n + 1) - x n = p (n + 1) - p n + 4

/-- The full closed interval of increases attainable by altering each gap by zero or M. -/
def intervalOfValues : Prop := ∀ M N : ℕ, 0 < M → ∀ y : ℝ, y ∈ Icc 0 1 →
  ∃ x : ℕ → ℕ, preserves x M N ∧
    hasValue x (ErdosPrimeSeries.primeSeries + 2 * M * y / 2 ^ N) ∧
    ∀ n, x (n + 1) - x n = p (n + 1) - p n ∨ x (n + 1) - x n = p (n + 1) - p n + M

/-- Every fixed congruence is eventually preserved while the upward displacement is
pointwise bounded by the prescribed function h. -/
def respects (x : ℕ → ℕ) (M N : ℕ) (h : ℕ → ℕ) : Prop :=
  preserves x M N ∧ (∀ n, p n ≤ x n ∧ x n ≤ p n + h n) ∧
    ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ p n [MOD m]

/-- With any diverging allowance the attainable values contain a nondegenerate real interval. -/
def intervalWithAllResidues : Prop := ∀ M N : ℕ, 0 < M → ∀ h : ℕ → ℕ,
  Tendsto h atTop atTop → ∃ a b : ℝ, a < b ∧
    ∀ v ∈ Icc a b, ∃ x : ℕ → ℕ, respects x M N h ∧ hasValue x v

/-- A bounded displacement that eventually vanishes modulo every fixed modulus is eventually zero. -/
def boundedRigidity : Prop := ∀ (x : ℕ → ℕ) (C : ℕ),
  (∀ n, p n ≤ x n ∧ x n ≤ p n + C) →
  (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ p n [MOD m]) → x =ᶠ[atTop] p

/-- Every value of the closed interval is attained with each gap raised by zero or `M`. -/
theorem intervalOfValues_proof : intervalOfValues := by
  intro M N _ y hy
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅⟩ := ErdosResidueCountermodel.exists_of_mem_Icc M N hy
  exact ⟨x, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩

/-- The value-four construction from the certified enclosure `3 < S < 4`. -/
theorem valueFour_of_mem_Ioo (h : ErdosPrimeSeries.primeSeries ∈ Ioo 3 4) : valueFour := by
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅⟩ := ErdosResidueCountermodel.exists_hasSum_four h.2.le
  exact ⟨x, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩

/-- One modulus larger than the displacement forces eventual equality. -/
theorem boundedRigidity_proof : boundedRigidity := by
  intro x C h hmod
  filter_upwards [hmod (C + 1) (by omega)] with n hn
  obtain ⟨hlo, hhi⟩ := h n
  apply hn.eq_of_abs_lt
  rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hlo))]
  omega

end RokickiConstant.ErdosResidueTargets
#print axioms RokickiConstant.ErdosResidueTargets.boundedRigidity_proof
#print axioms RokickiConstant.ErdosResidueTargets.intervalOfValues_proof
#print axioms RokickiConstant.ErdosResidueTargets.valueFour_of_mem_Ioo
