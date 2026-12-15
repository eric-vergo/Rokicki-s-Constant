/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSpacingTargets

/-! # The signed multiplier after eliminating the common ternary component -/

namespace RokickiConstant.MixedPower

theorem offset_period {n a d e : ℕ} (h : closeOffsets n a d e)
    (hne : ¬ (a = 0 ∧ d = e)) :
    let q := ((2:ℤ)^a * 3^d - 3^e).natAbs
    0 < q ∧ (q^7 ≤ n ∨ ∃ P : ℕ, 0 < P ∧ P^7 ≤ n ∧ 2^P ≡ 1 [MOD q]) := by
  intro q
  have hq : 0 < q := by
    apply Int.natAbs_pos.mpr
    intro he
    have eq : (2:ℕ)^a * 3^d = 3^e := by exact_mod_cast sub_eq_zero.mp he
    by_cases ha : a = 0
    · simp [ha] at eq
      exact hne ⟨ha,eq⟩
    have hd : 2 ∣ (3:ℕ)^e := eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha) _
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
  refine ⟨hq,?_⟩
  rcases h.2.2.2 with ⟨h₁,h₂⟩|⟨rfl,rfl,ha⟩
  · left
    have he : q ≤ max (2^a * 3^d) (3^e) := by
      have h₀ : q = (((2^a*3^d:ℕ):ℤ) - ((3^e:ℕ):ℤ)).natAbs := by simp [q]
      rw [h₀]
      generalize 2^a*3^d = u
      generalize 3^e = v
      omega
    refine (Nat.pow_le_pow_left he 7).trans ?_
    rcases le_total (2^a * 3^d : ℕ) (3^e) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  · have hp : 0 < a := by omega
    have he : q = 2^a - 1 := by
      have h₀ : q = (((2^a:ℕ):ℤ) - 1).natAbs := by simp [q]
      have := Nat.one_le_two_pow (n := a)
      omega
    exact Or.inr ⟨a,hp,ha,((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (by rw [he])).symm⟩

end RokickiConstant.MixedPower
