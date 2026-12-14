/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareSigns

/-! # Fresh square tests and the genuine least nonsquare -/

open Erdos980 Finset RokickiConstant.RelativePrimeDensity
namespace RokickiConstant.EvenSquares

theorem fresh_infinite {b : ℕ} (hb : 2 ≤ b) : (Set.ofPred (fresh b)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max b n + 1)
  exact ⟨q, ⟨hp, by omega, Or.inl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))⟩, by omega⟩

theorem fresh_mod_four {b q : ℕ} (hq : fresh b q) : q % 4 = 1 ∨ q % 4 = 3 := by
  have := Nat.odd_iff.mp (hq.1.odd_of_ne_two hq.2.1)
  omega

private theorem fresh_unique {b q r : ℕ} (hq : fresh b q) (hr : fresh b r)
    (hqb : q ∣ b) (hrb : r ∣ b) : q = r := by
  have hq' := hq.2.2.resolve_left (not_not.mpr hqb)
  have hr' := hr.2.2.resolve_left (not_not.mpr hrb)
  rcases lt_trichotomy q r with h | h | h
  · exact (hr'.2.2 q h hq.1 hqb hq'.2.1).elim
  · exact h
  · exact (hq'.2.2 r h hr.1 hrb hr'.2.1).elim

/-- Each finite collection of fresh tests has full positive product density. -/
theorem fresh_density {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (S : Finset ℕ)
    (hS : ∀ q ∈ S, fresh b q) :
    HasDensity (eligible b) (fun P ↦ ∀ q ∈ S, IsSquare (q : ZMod P)) ((1 / 2 : ℝ) ^ S.card) := by
  by_cases hd : ∃ q ∈ S, q ∣ b
  · obtain ⟨q, hq, hqb⟩ := hd
    have h := hS q hq
    obtain ⟨h4, h3, _⟩ := h.2.2.resolve_left (not_not.mpr hqb)
    have hT (r : ℕ) (hr : r ∈ S.erase q) : r.Prime ∧ ¬ r ∣ b := by
      obtain ⟨hne, hr⟩ := mem_erase.mp hr
      exact ⟨(hS r hr).1, fun e ↦ hne (fresh_unique (hS r hr) h e hqb)⟩
    have H := positive_density hb hev _ hT true (fun _ ↦ h4)
    rw [Bool.toNat_true, card_erase_add_one hq] at H
    refine density_transfer H ?_
    intro P hP
    have he := forced_sign hb hev hP h.1 h.2.1 hqb
    rw [h3] at he
    simp only [show (3 : ℕ) ≠ 1 by decide, false_or] at he
    constructor
    · rintro ⟨a, c⟩ r hr
      by_cases e : r = q
      · subst r; exact he.mpr (a rfl)
      exact c _ (mem_erase.mpr ⟨e, hr⟩)
    · exact fun g ↦ ⟨fun _ ↦ he.mp (g q hq), fun _ hr ↦ g _ (mem_of_mem_erase hr)⟩
  · push Not at hd
    simpa using positive_density hb hev S (fun q hq ↦ ⟨(hS q hq).1, hd q hq⟩)
      false (by simp)

theorem least_nonsquare {b P : ℕ} (hb : 2 ≤ b) (hev : Even b) (h : eligible b P) :
    ¬ IsSquare (leastKthPowerNonresidue 2 P : ZMod P) := by
  have he : Eligible 2 P := ⟨h.1, eligible_odd hb hev h⟩
  rintro ⟨a, ha⟩
  exact (leastKthPowerNonresidue_spec (by decide) he).2 ⟨a, (pow_two _).trans ha.symm⟩

theorem before_least {b P r : ℕ} (hb : 2 ≤ b) (hev : Even b) (h : eligible b P)
    (hr : r < leastKthPowerNonresidue 2 P) : IsSquare (r : ZMod P) := by
  let : Fact P.Prime := ⟨h.1⟩
  have he : Eligible 2 P := ⟨h.1, eligible_odd hb hev h⟩
  by_contra hn
  have hr₀ : (r : ZMod P) ≠ 0 := by intro e; exact hn (by simp [e])
  apply not_kthPowerNonresidue_of_lt_least (by decide) he hr
  exact ⟨isUnit_iff_ne_zero.mpr hr₀, fun ⟨x, hx⟩ ↦ hn ⟨x, hx.symm.trans (pow_two _)⟩⟩

/-- No forced or repeated test can be the first failure. -/
theorem least_fresh {b P : ℕ} (hb : 2 ≤ b) (hev : Even b) (h : eligible b P) :
    fresh b (leastKthPowerNonresidue 2 P) := by
  let q := leastKthPowerNonresidue 2 P
  have hp : q.Prime := leastKthPowerNonresidue_prime (by decide : 2 ≤ 2)
    ⟨h.1, eligible_odd hb hev h⟩
  have hn := least_nonsquare hb hev h
  have h₂ : q ≠ 2 := by
    intro e
    obtain ⟨x, hx⟩ := h.2.2
    obtain ⟨n, he⟩ := hev
    apply hn
    change IsSquare (q : ZMod P)
    rw [e, Nat.cast_ofNat, ← hx, he, pow_add]
    exact ⟨_, rfl⟩
  refine ⟨hp, h₂, or_iff_not_imp_left.mpr ?_⟩
  intro hd
  have hd' : q ∣ b := not_not.mp hd
  have hf := mt (forced_sign hb hev h hp h₂ hd').mpr hn
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h₂)
  have h4 : P % 4 ≠ 1 := fun e ↦ hf (Or.inr e)
  refine ⟨fun e ↦ h4 (eligible_mod hb h e (by decide)), ?_, ?_⟩
  · have h1 : q % 4 ≠ 1 := fun e ↦ hf (Or.inl e)
    change q % 4 = 3
    omega
  · intro r hr hrp hrd hr3
    have H := (forced_sign hb hev h hrp (by omega) hrd).mp (before_least hb hev h hr)
    omega

end RokickiConstant.EvenSquares
