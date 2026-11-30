/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicPrimeRunsTargets

/-! # Absolute prime-index phases inside a localized constant run -/

open Filter

namespace RokickiConstant.Stammer

private theorem phase_offset {p : ℕ} (hp : 0 < p) (u : ℕ) {t : ℕ} (ht : t < p) :
    ∃ j < p, (u+j)%p = t := by
  have hu := Nat.mod_lt u hp
  by_cases h : u%p ≤ t
  · refine ⟨t-u%p,by omega,?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : t-u%p<p), Nat.add_sub_of_le h, Nat.mod_eq_of_lt ht]
  · refine ⟨p+t-u%p,by omega,?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p+t-u%p<p),
      Nat.add_sub_of_le (by omega : u%p ≤ p+t),Nat.add_mod_left,Nat.mod_eq_of_lt ht]

theorem dyadicPhaseLaw_of_runs (h : dyadicPrimeRunLaw) : dyadicPhaseLaw := by
  intro p hp
  obtain ⟨C,hC⟩ := h p hp
  filter_upwards [hC 4 (by decide) 1 (by decide), hC 4 (by decide) 3 (by decide),
    eventually_gt_atTop 2] with X h₁ h₃ hX
  intro t ht b hb
  have hb' : b = 0 ∨ b = 1 := by omega
  let a := if b = 0 then 1 else 3
  have ha : a = 1 ∨ a = 3 := by simp [a]; tauto
  have hr : ∃ r : ℕ, ∀ j < p, X ≤ Nat.nth Nat.Prime (r+j) ∧
      Nat.nth Nat.Prime (r+j) ≤ 2*X ∧ Nat.nth Nat.Prime (r+j) ≡ a [MOD 4] := by
    rcases ha with hₐ | hₐ
    · obtain ⟨r,hr⟩ := h₁
      exact ⟨r,fun j hj ↦ ⟨(hr j hj).1,(hr j hj).2.1,hₐ ▸ (hr j hj).2.2.2⟩⟩
    · obtain ⟨r,hr⟩ := h₃
      exact ⟨r,fun j hj ↦ ⟨(hr j hj).1,(hr j hj).2.1,hₐ ▸ (hr j hj).2.2.2⟩⟩
  obtain ⟨r,hr⟩ := hr
  cases r with
  | zero =>
    have := (hr 0 hp).1
    simp [Nat.nth_prime_zero_eq_two] at this
    omega
  | succ u =>
    obtain ⟨j,hj,he⟩ := phase_offset hp u ht
    obtain ⟨hlo,hhi,hmod⟩ := hr j hj
    rw [Nat.succ_add] at hlo hhi hmod
    refine ⟨u+j,hlo,hhi,he,?_⟩
    rcases hb' with rfl | rfl
    · exact Real.rokickiDigit_eq_zero_iff.mpr hmod
    · exact Real.rokickiDigit_eq_one_iff.mpr hmod

/-- No period word, including a balanced word, represents every prime digit in these intervals. -/
theorem eventually_not_periodic_in_dyadic_window (h : dyadicPhaseLaw) {p : ℕ} (hp : 0 < p) :
    ∀ᶠ X : ℕ in atTop, ∀ w : ℕ → ℕ, ¬ ∀ i, X ≤ oddPrime i → oddPrime i ≤ 2*X →
      Real.rokickiDigit i = w (i%p) := by
  filter_upwards [h p hp] with X hX
  intro w hw
  obtain ⟨i,hi,hi',hpi,h₀⟩ := hX 0 hp 0 (by decide)
  obtain ⟨j,hj,hj',hpj,h₁⟩ := hX 0 hp 1 (by decide)
  have hwi := hw i hi hi'
  have hwj := hw j hj hj'
  rw [hpi,h₀] at hwi
  rw [hpj,h₁] at hwj
  omega

end RokickiConstant.Stammer
