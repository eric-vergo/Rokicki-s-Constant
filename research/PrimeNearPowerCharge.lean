/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerTargets

/-! # A signed power can cover at most two adjacent changes -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower
open Template

/-- At a change the two-bit cell is 01 or 10, including for negative arguments. -/
theorem change_clear {y : ℝ} {i : ℕ} (h : fractionalBit y i ≠ fractionalBit y (i+1))
    (K : ℤ) : 1/4 ≤ |(2:ℝ)^i*y - K| := by
  by_contra! he
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  unfold fractionalBit at h
  simp only [pow_succ] at h
  rcases le_or_gt (K:ℝ) (2^i*y) with hh | hh
  · have h₁ : ⌊(2:ℝ)^i*2*y⌋ = 2*K := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h₂ : ⌊(2:ℝ)^i*2*2*y⌋ = 4*K := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    omega
  · have h₁ : ⌊(2:ℝ)^i*2*y⌋ = 2*K-1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h₂ : ⌊(2:ℝ)^i*2*2*y⌋ = 4*K-1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    omega

private theorem low_sum (w : Finset ℕ) (k : ℕ) (σ : ℕ → ℤ) (hσ : ∀ j ∈ w, |σ j| = 1)
    (hw : w ⊆ range k) : |∑ j ∈ w, σ j * 2^j| < (2:ℤ)^k := by
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have he : ∑ j ∈ w, |σ j * 2^j| = ∑ j ∈ w, (2:ℤ)^j := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [abs_mul,hσ j hj,one_mul,abs_of_pos (by positivity)]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hw (by intros; positivity)).trans_lt ?_
  have hh := geom_sum_mul (2:ℤ) k
  norm_num at hh
  omega

private theorem charge {B : ℤ} {s : Finset ℕ} {σ : ℕ → ℤ} {i J : ℕ}
    (hσ : ∀ j ∈ s, |σ j| = 1) (hb : B = ∑ j ∈ s, σ j * (2:ℤ)^j) (hi : i+2 ≤ J)
    (h : fractionalBit (B/(2:ℝ)^J) i ≠ fractionalBit (B/(2:ℝ)^J) (i+1)) :
    ∃ j ∈ s, J-(i+2) ≤ j ∧ j < J-i := by
  by_contra! hn
  let w := s.filter fun j ↦ j < J-i
  have hw : w ⊆ range (J-(i+2)) := by
    intro j hj
    obtain ⟨hs,hj'⟩ := mem_filter.mp hj
    exact mem_range.mpr (by have := hn j hs; omega)
  have hl := low_sum w _ σ (fun j hj ↦ hσ j (mem_filter.mp hj).1) hw
  have hd : (2:ℤ)^(J-i) ∣ B - ∑ j ∈ w, σ j * 2^j := by
    rw [hb,← sum_filter_add_sum_filter_not s (fun j ↦ j < J-i)]
    unfold w
    rw [add_sub_cancel_left]
    exact dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
      (pow_dvd_pow _ (le_of_not_gt (mem_filter.mp hj).2)) _
  obtain ⟨K,hK⟩ := hd
  have hs : |(B:ℝ) - 2^(J-i)*K| < (2:ℝ)^(J-(i+2)) := by
    exact_mod_cast (show |B - 2^(J-i)*K| < (2:ℤ)^(J-(i+2)) by rw [← hK, sub_sub_cancel]; exact hl)
  apply not_lt_of_ge (change_clear h K)
  have he : (2:ℝ)^i * (B/(2:ℝ)^J) - K = (B - 2^(J-i)*(K:ℝ))/2^(J-i) := by
    rw [show (2:ℝ)^J = 2^i * 2^(J-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    field_simp
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(J-i)),div_lt_iff₀ (by positivity)]
  refine hs.trans_eq ?_
  conv_rhs => rw [show J-i = J-(i+2)+2 by omega,pow_add]
  ring

theorem change_cost {B : ℤ} {s : Finset ℕ} {σ : ℕ → ℤ} {n J : ℕ}
    (hσ : ∀ j ∈ s, |σ j| = 1) (hb : B = ∑ j ∈ s, σ j * (2:ℤ)^j) (hj : 2*n ≤ J) :
    changes (B/(2:ℝ)^J) n (2*n-1) ≤ 2 * (s ∩ Ico (J-2*n) (J-n)).card := by
  let w := s ∩ Ico (J-2*n) (J-n)
  let y := B/(2:ℝ)^J
  let W := fun j ↦ Ico (J-(j+2)) (J-j)
  have hs : {i ∈ Ico n (2*n-1) | fractionalBit y i ≠ fractionalBit y (i+1)} ⊆
      w.biUnion W := by
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    rw [mem_Ico] at hh
    obtain ⟨j,hj,h₁,h₂⟩ := charge hσ hb (by omega) he
    exact mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨hj,mem_Ico.mpr (by omega)⟩,mem_Ico.mpr (by omega)⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [mul_comm 2]
  refine (sum_le_card_nsmul _ _ 2 (fun j _ ↦ ?_)).trans_eq (smul_eq_mul ..)
  simp only [W,Nat.card_Ico]
  omega

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.change_cost
