/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquarePolynomial
import research.external.EvenSquareWitness

/-! # Relative densities of simultaneous positive quadratic tests for all even radices -/

open Filter Finset Erdos980 Erdos980.NaturalChebotarev
open RokickiConstant.IntegralSplitting RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.EvenSquares

private def coords (S : Finset ℕ) (δ : Bool) : Finset ℤ :=
  S.image (fun q : ℕ ↦ (q : ℤ)) ∪ if δ then {-1} else ∅

private theorem mem_coords {S : Finset ℕ} {δ : Bool} {d : ℤ} :
    d ∈ coords S δ ↔ (∃ q ∈ S, (q : ℤ) = d) ∨ (δ = true ∧ d = -1) := by
  cases δ <;> simp [coords, or_comm]

private theorem degree {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ b) (δ : Bool) (hδ : δ = true → ¬ 4 ∣ b) :
    Module.finrank ℚ (FieldOf (tests b (coords S δ))) =
      Module.finrank ℚ (FieldOf (tests b ∅)) * 2 ^ (S.card + δ.toNat) := by
  induction S using Finset.induction_on with
  | empty =>
    cases δ with
    | false =>
      rw [show coords ∅ false = ∅ by simp [coords]]
      simp
    | true =>
      obtain ⟨p, hp, h1, h8⟩ := negative_prime hb hev (hδ rfl)
      let : Fact p.Prime := ⟨hp⟩
      have ht : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr h8)
      rw [show coords ∅ true = insert (-1) (∅ : Finset ℤ) by simp [coords]]
      have ha : ¬ IsSquare ((-1 : ℤ) : ZMod p) := by
        rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
        omega
      rw [degree_step hb hev (by simp) hp h1 ht (by simp) ha]
      simp
  | @insert q S h ih =>
    rw [forall_mem_insert] at hS
    have h₂ (r : ℕ) (hr : ¬ r ∣ b) : r ≠ 2 := by
      rintro rfl
      exact hr (even_iff_two_dvd.mp hev)
    obtain ⟨p, hp, hp1, h8, hs, ha⟩ := separating_prime hb S
      (fun r hr ↦ ⟨(hS.2 r hr).1, h₂ r (hS.2 r hr).2⟩)
      hS.1.1 (h₂ q hS.1.2) hS.1.2 h
    let : Fact p.Prime := ⟨hp⟩
    have ht : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
    have hmem : (q : ℤ) ∉ coords S δ := by
      rw [mem_coords]
      simp [h, show (q : ℤ) ≠ -1 by omega]
    have hs' : ∀ d ∈ coords S δ, (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p) := by
      intro d hd
      rcases mem_coords.mp hd with ⟨r, hr, rfl⟩ | ⟨_, rfl⟩
      · simpa using hs r hr
      · rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
        exact ⟨neg_ne_zero.mpr one_ne_zero, by omega⟩
    have he : coords (insert q S) δ = insert (q : ℤ) (coords S δ) := by
      simp [coords, insert_union]
    rw [he, degree_step hb hev hmem hp hp1 ht hs' (by simpa using ha), ih hS.2,
      card_insert_of_notMem h, Nat.add_right_comm S.card 1, pow_succ, mul_assoc]

private theorem scaled {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (T : Finset ℤ) :
    Tendsto (fun X ↦ (count (eligible b) (fun P ↦ ∀ d ∈ T, IsSquare (d : ZMod P)) X : ℝ) /
      erdos980Scale X) atTop (𝓝 ((Module.finrank ℚ (FieldOf (tests b T)) : ℝ)⁻¹)) := by
  classical
  have H := prime_ratio_of_reduction (tests_monic hb T)
    (fun p ↦ eligible b p ∧ ∀ d ∈ T, IsSquare (d : ZMod p)) (fun _ he ↦ he.1.1)
    (Set.Iic b) (Set.finite_Iic _) (fun p hp he ↦ tests_split hb hev T hp
      (fun hd ↦ he (Nat.le_of_dvd (by omega) hd)))
  simpa [primeCount, count, eligible, and_assoc] using H

theorem density_transfer {b : ℕ} {A B : ℕ → Prop} {d : ℝ}
    (h : HasDensity (eligible b) A d) (he : ∀ P, eligible b P → (A P ↔ B P)) :
    HasDensity (eligible b) B d := by
  apply h.congr'
  filter_upwards with X
  have hc : count (eligible b) A X = count (eligible b) B X := by
    unfold count
    congr 1
    ext P
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ and_congr_right (he P)
  rw [hc]

theorem eligible_odd {b P : ℕ} (hb : 2 ≤ b) (hev : Even b) (h : eligible b P) :
    P % 2 = 1 := by
  have hmod : P ≡ 1 [MOD b] := h.2.1.trans (Nat.mod_eq_of_lt hb).symm
  exact hmod.of_dvd (even_iff_two_dvd.mp hev)

/-- Test all signs in S positively, optionally also requiring that minus one be square. -/
theorem positive_density {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ b) (δ : Bool) (hδ : δ = true → ¬ 4 ∣ b) :
    HasDensity (eligible b) (fun p ↦ (δ = true → p % 4 = 1) ∧ ∀ q ∈ S, IsSquare (q : ZMod p))
      ((1 / 2 : ℝ) ^ (S.card + δ.toNat)) := by
  have H := scaled hb hev ∅
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true] at H
  have G := scaled hb hev (coords S δ)
  rw [degree hb hev S hS δ hδ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at G
  have hd : (Module.finrank ℚ (FieldOf (tests b ∅)) : ℝ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  have T := G.div H (inv_ne_zero hd)
  rw [mul_inv_rev, mul_div_cancel_right₀ _ (inv_ne_zero hd), ← one_div, ← one_pow
    (n := S.card + δ.toNat) (M := ℝ), ← div_pow] at T
  refine density_transfer (b := b) (A := fun p ↦ ∀ d ∈ coords S δ, IsSquare (d : ZMod p)) ?_ ?_
  · apply T.congr'
    filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
    exact div_div_div_cancel_right₀ hX _ _
  · intro p hp
    let : Fact p.Prime := ⟨hp.1⟩
    have ho := eligible_odd hb hev hp
    have hneg : IsSquare ((-1 : ℤ) : ZMod p) ↔ p % 4 = 1 := by
      rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
      omega
    constructor
    · intro h
      exact ⟨fun e ↦ hneg.mp (h _ (mem_coords.mpr (Or.inr ⟨e, rfl⟩))),
        fun q hq ↦ by simpa using h _ (mem_coords.mpr (Or.inl ⟨q, hq, rfl⟩))⟩
    · rintro ⟨h, hs⟩ d hd
      rcases mem_coords.mp hd with ⟨q, hq, rfl⟩ | ⟨e, rfl⟩
      · simpa using hs q hq
      · exact hneg.mpr (h e)

end RokickiConstant.EvenSquares
