/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateralPhase
import research.CrossBaseRelations

/-! # Rational offsets on a fixed phase of the binary tail sequence -/

open Real

namespace RokickiConstant.CrossBase

/-- Integer translates represent the same point of the unit circle. -/
def IntCongr (x y : ℝ) : Prop := ∃ z : ℤ, x - y = z

/-- A rational offset has constant phase at the positive multiples of some period,
and that phase belongs to the binary grid with the same period. -/
def rationalPhase : Prop := ∀ r : ℚ, ∃ H > 0, ∃ c : ℝ,
  (∃ a : ℤ, (2 ^ H - 1) * c = a) ∧
  ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c

private theorem IntCongr.trans {x y z : ℝ} (h : IntCongr x y) (h' : IntCongr y z) :
    IntCongr x z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by push_cast; linarith⟩

private theorem IntCongr.nat_mul {x y : ℝ} (h : IntCongr x y) (k : ℕ) :
    IntCongr (k * x) (k * y) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨k * a, by push_cast; linear_combination (k : ℝ) * ha⟩

/-- Repetition of powers of two modulo the denominator supplies a phase, even when the
denominator is even. Taking the period beyond the first collision removes the transient. -/
theorem rationalPhase_proof : rationalPhase := by
  intro r
  let f (n : ℕ) : Fin r.den := ⟨2 ^ n % r.den, Nat.mod_lt _ r.den_pos⟩
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (t := Set.univ) (f := f) (fun _ ↦ Set.mem_univ _) Set.finite_univ
  let p := j - i
  have hp : 0 < p := by dsimp [p]; omega
  have heq : 2 ^ i ≡ 2 ^ (i + p) [MOD r.den] := by
    have hij' : i + p = j := by dsimp [p]; omega
    rw [hij']
    exact congrArg Fin.val he
  have hstep (n : ℕ) (hn : i ≤ n) : 2 ^ n ≡ 2 ^ (n + p) [MOD r.den] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [← pow_add, Nat.add_right_comm i p k] using heq.mul_right (2 ^ k)
  let H := p * (i + 1)
  have hH : 0 < H := Nat.mul_pos hp (by omega)
  have hiH : i ≤ H := by dsimp [H]; nlinarith
  have hspan (k : ℕ) : 2 ^ H ≡ 2 ^ (H + p * k) [MOD r.den] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (hstep _ (by omega))
  have hmod : 2 ^ H ≡ 2 ^ (H + H) [MOD r.den] := hspan (i + 1)
  have hden := (Nat.modEq_iff_dvd.mp hmod)
  obtain ⟨t, ht⟩ := hden
  let c : ℝ := 2 ^ H * r
  have hrc : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  have h₀ : (2 ^ H - 1) * c = (t * r.num : ℤ) := by
    have ht' : (2 : ℝ) ^ (H + H) - 2 ^ H = r.den * t := by exact_mod_cast ht
    rw [pow_add] at ht'
    dsimp [c]
    push_cast
    linear_combination (r : ℝ) * ht' + (t : ℝ) * hrc
  refine ⟨H, hH, c, ⟨_, h₀⟩, ?_⟩
  have hrep (k : ℕ) : IntCongr ((2 : ℝ) ^ (H * (k + 1)) * r) c := by
    induction k with
    | zero => exact ⟨0, by simp [c]⟩
    | succ k ih =>
      have hk := ih.nat_mul (2 ^ H)
      push_cast at hk
      have hh : IntCongr ((2 : ℝ) ^ H * c) c := ⟨_, by linarith [h₀]⟩
      convert hk.trans hh using 1
      rw [Nat.mul_succ, pow_add]
      ring
  rintro i ⟨k, rfl⟩ hk
  cases k with
  | zero => simp at hk; omega
  | succ k => exact hrep k

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.rationalPhase_proof
