/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagFinite

/-! # Summing local contributions over all physical windows -/

open Real Finset
namespace RokickiConstant.MarkedMoments.Lag

theorem pulse_sum (n H i : ℕ) (hi : i ∈ Ico n (2*n)) (z : ℝ) :
    (∑ x ∈ range (oddPrime (2*n) + H), if i ∈ window n H x then z else 0) = H*z := by
  simp only [window, mem_filter, hi, true_and]
  have hp := oddPrime_strictMono (mem_Ico.mp hi).2
  rw [← sum_filter, show (range (oddPrime (2*n) + H)).filter
      (fun x ↦ x ∈ Ico (oddPrime i) (oddPrime i + H)) = Ico (oddPrime i) (oddPrime i + H) by
    ext x
    simp only [mem_filter,mem_Ico,mem_range]
    omega, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]

theorem charge_sum (n H d : ℕ) :
    (∑ x ∈ range (oddPrime (2*n) + H), charge n H d x) = H * (lagMatches n d : ℝ) := by
  rw [lagMatches, ← sum_boole, mul_sum]
  unfold charge
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h : i ∈ Ico n (2*n) :=
    Ico_subset_Ico le_rfl (Nat.sub_le (2*n) d) hi
  by_cases he : rokickiDigit i = rokickiDigit (i+d)
  · simpa only [he, and_true, if_true] using pulse_sum n H i h 1
  · simp [he]

/-- Each later prime of a given window is within H of the least remaining one. -/
noncomputable def ahead (i H : ℕ) :=
  #{e ∈ Icc 1 H | (oddPrime i + e).Prime}

theorem ahead_card {n H x i : ℕ} {s : Finset ℕ} (hs : s ⊆ window n H x)
    (hi : i ∈ s) (hm : ∀ j ∈ s, i ≤ j) : (s.erase i).card ≤ ahead i H := by
  have hp := (mem_Ico.mp (mem_filter.mp (hs hi)).2)
  refine card_le_card_of_injOn (fun j ↦ oddPrime j - oddPrime i) ?_ ?_
  · intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hq := mem_Ico.mp (mem_filter.mp (hs hj)).2
    have hlt := oddPrime_strictMono (lt_of_le_of_ne (hm j hj) (Ne.symm hne))
    change oddPrime j - oddPrime i ∈ (Icc 1 H).filter fun e ↦ (oddPrime i + e).Prime
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [Nat.add_sub_of_le hlt.le]
    exact prime_oddPrime _
  · intro j hj k hk he
    have hj' := oddPrime_strictMono.monotone (hm _ (mem_erase.mp hj).2)
    have hk' := oddPrime_strictMono.monotone (hm _ (mem_erase.mp hk).2)
    dsimp only at he
    exact oddPrime_strictMono.injective (by omega)

theorem cube_le {n H x : ℕ} (s : Finset ℕ) (hs : s ⊆ window n H x) :
    (s.card : ℝ)^3 ≤ ∑ i ∈ s, 3 * (1 + (ahead i H : ℝ))^2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let i := s.min' he
      have hi : i ∈ s := min'_mem _ _
      have h := ih (s.erase i) (erase_ssubset hi) ((erase_subset i s).trans hs)
      have ht : ((s.erase i).card : ℝ) ≤ ahead i H := by
        exact_mod_cast ahead_card hs hi (fun j hj ↦ min'_le _ j hj)
      have hc : (s.card : ℝ) = (s.erase i).card + (1:ℝ) := by
        exact_mod_cast (card_erase_add_one hi).symm
      rw [hc, ← add_sum_erase _ _ hi]
      have hp := pow_le_pow_left₀ (by positivity) (add_le_add_right ht 1) 2
      nlinarith only [h,hp,Nat.cast_nonneg (α := ℝ) (s.erase i).card]
    · simp [not_nonempty_iff_eq_empty.mp he]

theorem cube_sum (n H : ℕ) :
    ∑ x ∈ range (oddPrime (2*n) + H), ((window n H x).card : ℝ)^3 ≤
      H * ∑ i ∈ Ico n (2*n), 3 * (1 + (ahead i H : ℝ))^2 := by
  refine (sum_le_sum fun x _ ↦ cube_le (window n H x) (Subset.refl _)).trans_eq ?_
  have he (x : ℕ) : ∑ i ∈ window n H x, 3 * (1 + (ahead i H : ℝ))^2 =
      ∑ i ∈ Ico n (2*n), if i ∈ window n H x then 3 * (1 + (ahead i H : ℝ))^2 else 0 := by
    rw [← sum_filter]
    have hf : (Ico n (2*n)).filter (fun i ↦ i ∈ window n H x) = window n H x := by
      ext i
      simp only [window, mem_filter, and_self_left]
    rw [hf]
  simp_rw [he]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i hi ↦ pulse_sum n H i hi _

theorem finite_bound (n H d : ℕ) {T : ℝ} (ht : 0 < T) :
    T * shellEnergy n H ≤ T * ((oddPrime (2*n) : ℝ) + H) * (d : ℝ)^2 +
      2 * T^2 * (H * (lagMatches n d : ℝ)) +
      H * ∑ i ∈ Ico n (2*n), 3 * (1 + (ahead i H : ℝ))^2 := by
  have h := lagCapLaw_proof (range (oddPrime (2*n) + H)) (shellLead n H)
    (fun x ↦ (window n H x).card) (charge n H d) d T (Nat.cast_nonneg _) ht
    (fun x _ ↦ ⟨by unfold charge; positivity, by rw [lead_eq]; exact abs_race_sum _,
      lead_bound n H d x⟩)
  rw [card_range, Nat.cast_add, charge_sum] at h
  exact h.trans (add_le_add le_rfl (cube_sum n H))

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.finite_bound
