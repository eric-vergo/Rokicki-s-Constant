/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeCheckTargets
import research.CrossBaseEscapeOrbit
import Mathlib.Analysis.Real.OfDigits

/-! # Existence and prefix discrepancy in the family of periodic lifts -/

open Finset

namespace RokickiConstant.CrossBase.Escape

/-- Any sign, phase and sequence of branch labels determine a chain of lifts.
The fractional-part formula selects the specified label at each step. -/
theorem allBranchChains_proof : allBranchChains := by
  intro c a s k hc ha hs
  let T (j : ℕ) (w : ℕ → ℕ) : ℝ :=
    s j * (expansionTail 4 w 0 - expansionTail 4 (phase (a j)) 0)
  let x (j : ℕ) (w : ℕ → ℕ) := (Int.fract (T j w) + ((k j : ℕ) : ℝ)) / 3
  have hx (j : ℕ) (w : ℕ → ℕ) : x j w ∈ Set.Ico (0 : ℝ) 1 := by
    have hk : ((k j : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (show (k j : ℕ) ≤ 2 by omega)
    unfold x
    constructor
    · exact div_nonneg (add_nonneg (Int.fract_nonneg _) (by positivity)) (by norm_num)
    · linarith [Int.fract_lt_one (T j w)]
  let W : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ c)
    (fun j w i ↦ (Real.digits (x j w) 2 i).val)
  have hW (j : ℕ) : binaryTail (W (j + 1)) 0 = x j (W j) := by
    change binaryTail (fun i ↦ (Real.digits (x j (W j)) 2 i).val) 0 = _
    simpa [Real.ofDigits, Real.ofDigitsTerm, binaryTail, div_eq_mul_inv] using
      Real.ofDigits_digits (by decide : 1 < 2) (hx j (W j))
  refine ⟨W, ?_, fun _ ↦ rfl, ?_⟩
  · rintro (_ | j) i
    · exact hc
    · exact Nat.le_of_lt_succ (Real.digits (x j (W j)) 2 i).isLt
  · intro j
    have he : 3 * binaryTail (W (j + 1)) 0 = Int.fract (T j (W j)) + ((k j : ℕ) : ℝ) := by
      rw [hW]
      dsimp [x]
      ring
    refine ⟨⟨a j, s j, ha j, hs j, (k j : ℕ) - ⌊T j (W j)⌋, ?_⟩, he⟩
    change 3 * binaryTail (W (j + 1)) 0 - T j (W j) = _
    rw [he, Int.fract]
    push_cast
    ring

/-- The large prefixes are prefixes of the periodic lift at depth `j`. -/
theorem orbitPrefixDiscrepancy_proof : orbitPrefixDiscrepancy := by
  intro W hw hseed hstep j
  obtain ⟨hp, -, ⟨m, hm⟩, -⟩ := periodicEscapeOrbit_proof W hw hseed hstep j
  let P := 2 * 6 ^ j
  let r := m % P
  have hr : r < P := Nat.mod_lt m (by unfold P; positivity)
  have hmi (i : ℕ) : W j (r + i) = W j (m + i) := by
    have h := (hp.nat_mul (m / P)) (r + i)
    have he : r + i + m / P * P = m + i := by
      have := Nat.mod_add_div m P
      rw [Nat.mul_comm P (m / P)] at this
      unfold r
      omega
    change W j (r + i + m / P * P) = W j (r + i) at h
    rw [he] at h
    exact h.symm
  have hs : (∑ i ∈ range (r + 2 ^ j), (W j i : ℤ)) =
      (∑ i ∈ range r, (W j i : ℤ)) + 2 ^ j * W j m := by
    rw [sum_range_add]
    congr 1
    calc
      _ = ∑ _i ∈ range (2 ^ j), (W j m : ℤ) := sum_congr rfl fun i hi ↦ by
        rw [hmi, hm i (mem_range.mp hi)]
      _ = _ := by simp
  have hlen : 2 ^ j ≤ 6 ^ j := Nat.pow_le_pow_left (by decide) _
  unfold P at hr
  by_cases h : (2 : ℤ) ^ j ≤ 2 * |2 * (∑ i ∈ range r, (W j i : ℤ)) - r|
  · exact ⟨r, by omega, h⟩
  refine ⟨r + 2 ^ j, by omega, ?_⟩
  rw [hs]
  push_cast
  have := hw j m
  rw [abs_eq_max_neg] at h ⊢
  interval_cases he : W j m <;>
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] <;> omega

end RokickiConstant.CrossBase.Escape

#print axioms RokickiConstant.CrossBase.Escape.allBranchChains_proof
#print axioms RokickiConstant.CrossBase.Escape.orbitPrefixDiscrepancy_proof
