/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerDenominatorTargets
import RokickiConstantPNT.CharacterSums

/-! # Centering by one rational period on a matched shell -/

open Finset Real
namespace RokickiConstant.Stammer
open MarkedMoments

private theorem centered_prefix {P : ℕ} {s : ℕ → ℝ} {m : ℝ}
    (hp : 0 < P) (hs : ∀ i, |s i| ≤ 1) (hr : ∀ i, s (i+P) = s i)
    (hm : |m| ≤ 1) (hz : ∑ i ∈ range P, (s i - m) = 0) (k : ℕ) :
    |∑ i ∈ range k, (s i - m)| ≤ 2 * P := by
  refine Nat.strong_induction_on k ?_
  intro k ih
  by_cases hk : P ≤ k
  · have he : k = P + (k-P) := by omega
    conv_lhs => rw [he, sum_range_add, hz, zero_add]
    simp_rw [Nat.add_comm P, hr]
    exact ih _ (by omega)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun i _ ↦ (abs_sub _ _).trans (add_le_add (hs i) hm))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    linarith [show (k : ℝ) ≤ P by exact_mod_cast (by omega : k ≤ P)]

private theorem initial_range (n t k : ℕ) :
    ∃ j, {i ∈ range k | oddPrime (n+i) < t} = range j := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    by_cases hk : oddPrime (n+k) < t
    · refine ⟨_, filter_true_of_mem ?_⟩
      intro i hi
      have hi' := mem_range.mp hi
      exact (oddPrime_strictMono.monotone (by omega : n+i ≤ n+k)).trans_lt hk
    · obtain ⟨j,hj⟩ := ih
      exact ⟨j, by rw [range_add_one, filter_insert]; simp [hk, hj]⟩

theorem prime_index_shell_sum (n k : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Ico (oddPrime n) (oddPrime (n+k)) with p.Prime, f p =
      ∑ i ∈ range k, f (oddPrime (n+i)) := by
  rw [sum_filter, sum_Ico_eq_sub _ (oddPrime_strictMono.monotone (by omega : n ≤ n+k)),
    ← sum_filter, ← sum_filter, PNT.sum_range_oddPrime, PNT.sum_range_oddPrime,
    sum_range_add]
  ring

private theorem segment_eq {n k Z : ℕ} (hc : Z ≤ oddPrime (n+k))
    {s : ℕ → ℝ} (hs : ∀ i < k, (ZMod.χ₄ (oddPrime (n+i)) : ℝ) = s i)
    (H x : ℕ) (m : ℝ) :
    ∃ a b, primeSegment (oddPrime n) Z H x m =
      (∑ i ∈ range a, (s i - m)) - ∑ i ∈ range b, (s i - m) := by
  obtain ⟨a,ha⟩ := initial_range n (min Z (x+H)) k
  obtain ⟨b,hb⟩ := initial_range n (min Z x) k
  let f (p : ℕ) := if p < Z ∧ x ≤ p ∧ p < x+H then (ZMod.χ₄ p : ℝ) - m else 0
  have he : primeSegment (oddPrime n) Z H x m =
      ∑ p ∈ Ico (oddPrime n) (oddPrime (n+k)) with p.Prime, f p := by
    unfold primeSegment
    rw [← sum_subset (filter_subset_filter (fun p ↦ p.Prime)
      (Ico_subset_Ico_right hc)) (f := f) ?_]
    · apply sum_congr rfl
      intro p hp
      simp only [f, (mem_Ico.mp (mem_filter.mp hp).1).2, true_and]
    · intro p hp hn
      have hp' := mem_filter.mp hp
      have hz : ¬p < Z := fun h ↦ hn (mem_filter.mpr ⟨mem_Ico.mpr
        ⟨(mem_Ico.mp hp'.1).1,h⟩,hp'.2⟩)
      simp [f,hz]
  refine ⟨a,b,?_⟩
  rw [he, prime_index_shell_sum, ← ha, ← hb, sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  unfold f
  rw [hs i (mem_range.mp hi)]
  split_ifs <;> first | omega | ring

theorem centeredPeriod_at {n k Z P : ℕ} {s : ℕ → ℝ} (hp : 0 < P)
    (hc : Z ≤ oddPrime (n+k)) (hs : ∀ i, |s i| ≤ 1) (hr : ∀ i, s (i+P) = s i)
    (he : ∀ i < k, (ZMod.χ₄ (oddPrime (n+i)) : ℝ) = s i) :
    let m := (∑ i ∈ range P, s i) / (P : ℝ)
    |m| ≤ 1 ∧ ∀ H x : ℕ, |primeSegment (oddPrime n) Z H x m| ≤ 4 * P := by
  let m := (∑ i ∈ range P, s i) / (P : ℝ)
  have hp' : 0 < (P : ℝ) := by exact_mod_cast hp
  have hm : |m| ≤ 1 := by
    rw [abs_div, abs_of_pos hp', div_le_iff₀ hp', one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_card_nsmul (range P) (fun i ↦ |s i|) 1 (fun i _ ↦ hs i)
  have hz : ∑ i ∈ range P, (s i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    unfold m
    field_simp
    ring
  refine ⟨hm, ?_⟩
  intro H x
  obtain ⟨a,b,h⟩ := segment_eq hc he H x m
  change |primeSegment _ _ _ _ m| ≤ _
  rw [h]
  exact (abs_sub _ _).trans ((add_le_add (centered_prefix hp hs hr hm hz a)
    (centered_prefix hp hs hr hm hz b)).trans_eq (by ring))

theorem centeredPeriodLaw_proof : centeredPeriodLaw := by
  intro n P s hp hc hs hr he
  rw [two_mul n] at hc
  exact centeredPeriod_at hp hc hs hr he

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.centeredPeriodLaw_proof
