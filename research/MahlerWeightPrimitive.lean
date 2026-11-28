/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerWeightTargets
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Primitive integral normalization of a nonconstant rational alphabet -/

open Finset

namespace RokickiConstant

/-- A nonconstant rational alphabet is an affine rescaling of an integer alphabet
which contains zero and remains nonconstant modulo every prime. -/
theorem exists_primitive_weight {α : Type*} [Finite α] (w : α → ℚ)
    (hn : ∃ u v, w u ≠ w v) :
    ∃ (W : α → ℤ) (c a : ℚ), c ≠ 0 ∧ (∀ x, w x = c * W x + a) ∧
      ∀ p : ℕ, p.Prime → ∃ u v, (W u : ZMod p) ≠ (W v : ZMod p) := by
  classical
  obtain ⟨u, v, huv⟩ := hn
  let := Fintype.ofFinite α
  obtain ⟨D, hD, f, hf⟩ := exists_natCast_mul_eq_intCast w
  let F (x : α) := f x - f u
  let g := univ.gcd F
  obtain ⟨W, hW, hgcd⟩ := univ.extract_gcd F ⟨u, mem_univ _⟩
  have hmul (x : α) : F x = g * W x := hW x (mem_univ _)
  have hg : g ≠ 0 := by
    intro hz
    have hfv := hmul v
    simp only [hz, zero_mul, F, sub_eq_zero] at hfv
    apply huv
    apply mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0)
    rw [hf, hf, hfv]
  have hzero : W u = 0 := by
    have := hmul u
    simpa [F, hg] using this.symm
  refine ⟨W, (g : ℚ) / D, w u, div_ne_zero (Int.cast_ne_zero.mpr hg) (by positivity), ?_, ?_⟩
  · intro x
    have hh := congrArg (Int.castRingHom ℚ) (hmul x)
    simp only [F, map_sub, map_mul, eq_intCast, ← hf] at hh
    field_simp
    linarith
  · intro p hp
    by_contra! hall
    have hpdiv : (p : ℤ) ∣ univ.gcd W := Finset.dvd_gcd fun x _ ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [hzero] using hall x u)
    rw [hgcd] at hpdiv
    have hn : p ∣ 1 := by exact_mod_cast hpdiv
    exact hp.not_dvd_one hn

end RokickiConstant
