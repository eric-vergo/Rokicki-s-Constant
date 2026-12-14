/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSparseModelTargets

/-! # Full preservation of Rokicki’s digits with rational entry sum -/

open Filter
namespace RokickiConstant.GapModel

theorem reading_eq {x : ℕ → ℕ} (hx : ∀ n, x n ≡ primes n [MOD 4]) :
    reading x = Real.rokickiConstant := by
  unfold reading Real.rokickiConstant
  refine tsum_congr fun k ↦ ?_
  have h : x (k+1) % 4 = Nat.nth Nat.Prime (k+1) % 4 := hx (k+1)
  simp [h, Real.rokickiDigit]

theorem rationalReadingLaw_proof : rationalReadingLaw := by
  intro M N h hM hh
  obtain ⟨a, b, hab, hs⟩ :=
    ErdosMultiscale.exists_interval (M := M*4) (N := N) (by positivity) hh
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hab
  obtain ⟨x, hx, hp, hm, he, hf, hy⟩ := hs q ⟨h₁.le, h₂.le⟩
  exact ⟨q, x, ⟨hx, hp, fun n ↦ (hm n).of_dvd (dvd_mul_right M 4), he, hf, hy⟩,
    reading_eq fun n ↦ (hm n).of_dvd (dvd_mul_left 4 M)⟩

end RokickiConstant.GapModel
