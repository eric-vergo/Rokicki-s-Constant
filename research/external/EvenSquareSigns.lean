/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareDensity

/-! # The exact joint quadratic distribution for all even radices -/

open Finset RokickiConstant.RelativePrimeDensity
namespace RokickiConstant.EvenSquares

theorem eligible_mod {b P d : ℕ} (hb : 2 ≤ b) (h : eligible b P) (hd : d ∣ b) (hd' : 1 < d) :
    P % d = 1 := by
  have hm : P ≡ 1 [MOD b] := h.2.1.trans (Nat.mod_eq_of_lt hb).symm
  exact Eq.trans (hm.of_dvd hd) (Nat.mod_eq_of_lt hd')

theorem forced_sign {b P q : ℕ} (hb : 2 ≤ b) (hev : Even b) (h : eligible b P)
    (hq : q.Prime) (h₂ : q ≠ 2) (hd : q ∣ b) :
    IsSquare (q : ZMod P) ↔ q % 4 = 1 ∨ P % 4 = 1 := by
  let : Fact P.Prime := ⟨h.1⟩
  let : Fact q.Prime := ⟨hq⟩
  have he : (P : ZMod q) = 1 := by
    rw [← ZMod.natCast_mod P q, eligible_mod hb h hd hq.one_lt, Nat.cast_one]
  have ho := eligible_odd hb hev h
  have ho' := Nat.odd_iff.mp (hq.odd_of_ne_two h₂)
  have hn : P ≠ q := by
    intro e
    have := eligible_mod hb h hd hq.one_lt
    rw [e, Nat.mod_self] at this
    contradiction
  by_cases hP : P % 4 = 1
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hP h₂, he]
    simp [hP]
  by_cases hq1 : q % 4 = 1
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 (by omega : P ≠ 2), he]
    simp [hq1]
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : P % 4 = 3)
    (by omega : q % 4 = 3) hn, he]
  simp [hP, hq1]

private theorem given_sign {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ b) (ε : Bool) (he : 4 ∣ b → ε = true) :
    HasDensity (eligible b) (fun p ↦ (p % 4 = 1 ↔ ε = true) ∧ ∀ q ∈ S, IsSquare (q : ZMod p))
      ((1 / 2 : ℝ) ^ (S.card + if 4 ∣ b then 0 else 1)) := by
  have H := positive_density hb hev S hS false (by simp)
  by_cases h : 4 ∣ b
  · rw [if_pos h, he h]
    exact density_transfer H fun P hP ↦ by simp [eligible_mod hb hP h (by decide)]
  have G := positive_density hb hev S hS true (fun _ ↦ h)
  rw [if_neg h]
  cases ε with
  | true => exact density_transfer G fun _ _ ↦ by simp
  | false =>
    have D := density_diff (eligible b) (fun _ h ↦ ⟨by simp, h.2⟩) H G
    have hm : (1 / 2 : ℝ) ^ (S.card + false.toNat) - (1 / 2 : ℝ) ^ (S.card + true.toNat) =
        (1 / 2 : ℝ) ^ (S.card + 1) := by
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, pow_succ]
      ring
    rw [hm] at D
    exact density_transfer D fun _ _ ↦ by simp; tauto

private def mixed (ε : Bool) (S T : Finset ℕ) (p : ℕ) : Prop :=
  ((p % 4 = 1 ↔ ε = true) ∧ ∀ q ∈ S, IsSquare (q : ZMod p)) ∧
    ∀ q ∈ T, ¬ IsSquare (q : ZMod p)

private theorem mixed_density {b : ℕ} (hb : 2 ≤ b) (hev : Even b)
    (ε : Bool) (he : 4 ∣ b → ε = true) (S T : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ b)
    (hT : ∀ r ∈ T, r.Prime ∧ ¬ r ∣ b) (hd : Disjoint S T) :
    HasDensity (eligible b) (mixed ε S T)
      ((1 / 2 : ℝ) ^ (S.card + T.card + if 4 ∣ b then 0 else 1)) := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty, Nat.add_zero]
    exact density_transfer (given_sign hb hev S hS ε he) fun _ _ ↦ by simp [mixed]
  | @insert q T hq ih =>
    rw [disjoint_insert_right] at hd
    rw [forall_mem_insert] at hT
    have hA := ih S hS hT.2 hd.2
    have hB := ih (insert q S) (by rw [forall_mem_insert]; exact ⟨hT.1, hS⟩) hT.2
      (disjoint_insert_left.mpr ⟨hq, hd.2⟩)
    have H := density_diff (eligible b) (fun p h ↦
      ⟨⟨h.1.1, fun r hr ↦ h.1.2 r (mem_insert_of_mem hr)⟩, h.2⟩) hA hB
    let c := if 4 ∣ b then 0 else 1
    have hm : (1 / 2 : ℝ) ^ (S.card + T.card + c) -
        (1 / 2 : ℝ) ^ ((insert q S).card + T.card + c) =
        (1 / 2 : ℝ) ^ (S.card + (insert q T).card + c) := by
      rw [card_insert_of_notMem hd.1, card_insert_of_notMem hq, Nat.add_right_comm S.card 1,
        ← Nat.add_assoc S.card T.card 1, Nat.add_right_comm _ 1 c, pow_succ]
      ring
    rw [hm] at H
    exact density_transfer H fun _ _ ↦ by simp only [mixed, forall_mem_insert]; tauto

/-- The sign of minus one is free precisely when four does not divide the radix.
Every odd prime outside the radix supplies a further independent fair sign. -/
theorem signLaw_proof {b : ℕ} (hb : 2 ≤ b) (hev : Even b) : signLaw b := by
  classical
  refine ⟨fun _ h _ ↦ forced_sign hb hev h, ?_⟩
  intro S hS B ε he
  have h := mixed_density hb hev ε he (S.filter B) (S.filter (fun r ↦ ¬ B r))
    (fun r hr ↦ hS r (mem_filter.mp hr).1) (fun r hr ↦ hS r (mem_filter.mp hr).1)
    (disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_filter.mp h₂).2 (mem_filter.mp h₁).2)
  rw [card_filter_add_card_filter_not] at h
  refine density_transfer h ?_
  intro p _
  simp only [mixed, mem_filter]
  exact ⟨fun ⟨⟨e, a⟩, d⟩ ↦ ⟨e, fun q hq ↦
    ⟨fun hs ↦ Classical.byContradiction fun hn ↦ d q ⟨hq, hn⟩ hs, fun hb ↦ a q ⟨hq, hb⟩⟩⟩,
    fun ⟨e, a⟩ ↦ ⟨⟨e, fun q hq ↦ (a q hq.1).mpr hq.2⟩,
      fun q hq hs ↦ hq.2 ((a q hq.1).mp hs)⟩⟩

end RokickiConstant.EvenSquares
