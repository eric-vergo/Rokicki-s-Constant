/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareProduct

/-! # Finite-dimensional distributions of the even-exponent sampler -/

open Filter Finset Topology MeasureTheory
namespace RokickiConstant.EvenSquares

private theorem initial_eq_iff (n a b : ℕ) :
    initial n (residues a) = initial n (residues b) ↔
      ∀ i ≤ n, a ≡ b [MOD base i] := by
  constructor
  · intro h i hi
    exact (ZMod.natCast_eq_natCast_iff a b (base i)).mp
      (congrFun h ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi)⟩)
  · intro h
    funext i
    exact (ZMod.natCast_eq_natCast_iff a b (base i)).mpr
      (h i (Nat.le_of_lt_succ (mem_range.mp i.property)))

theorem initial_modEq (n a b : ℕ) :
    initial n (residues a) = initial n (residues b) ↔ a ≡ b [MOD modulus n] := by
  rw [initial_eq_iff]
  induction n with
  | zero => simp [modulus, base]
  | succ n ih =>
    rw [modulus_succ, ← Nat.modEq_and_modEq_iff_modEq_mul (prime_coprime_modulus n).symm, ← ih]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (by omega), h (n + 1) le_rfl⟩, fun ⟨h, h'⟩ i hi ↦ by
      rcases hi.eq_or_lt with rfl | hlt
      · exact h'
      · exact h i (by omega)⟩

private theorem initial_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin (modulus n) ↦ initial n (residues (i.val + 1))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, initial_card]⟩
  intro i j h
  have hm := (initial_modEq n _ _).mp h
  have he := Nat.ModEq.add_right_cancel' 1 hm
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he

theorem initial_limit (n : ℕ) (a : Initial n) :
    Tendsto (proportion (fun m ↦ initial n (residues m) = a)) atTop
      (𝓝 (streamLaw.real {ω | initial n ω = a})) := by
  have hper (m : ℕ) (_ : 0 < m) :
      initial n (residues (m + modulus n)) = a ↔ initial n (residues m) = a := by
    rw [(initial_modEq n _ _).mpr (show m + modulus n ≡ m [MOD modulus n] by simp [Nat.ModEq])]
  convert periodic_limit (P := fun m ↦ initial n (residues m) = a) (modulus_pos n) hper using 2
  classical
  obtain ⟨i, hi⟩ := (initial_bijective n).surjective a
  have he : (range (modulus n)).filter (fun t ↦ initial n (residues (t + 1)) = a) = {i.val} := by
    ext t
    rw [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨ht, h⟩
      exact congrArg Fin.val ((initial_bijective n).injective
        (show initial n (residues (t + 1)) = initial n (residues (i.val + 1))
          from h.trans hi.symm) (a₁ := ⟨t, ht⟩) (a₂ := i))
    · rintro rfl
      exact ⟨i.isLt, hi⟩
  simp [Measure.real, initial_singleton, proportion, he, one_div]

end RokickiConstant.EvenSquares
