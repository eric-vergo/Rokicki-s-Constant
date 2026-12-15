/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBlockEntropyTargets

/-! # Finite information costs and reference distributions on a recorded sample -/

open Finset Real
namespace RokickiConstant.GapCarry

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Empirical mass of the indicated label, including zero off the sample. -/
noncomputable def observedMass (I : Finset ℕ) (Y : ℕ → α) (j : α) : ℝ :=
  ((I.filter fun i ↦ Y i = j).card:ℝ) / I.card

theorem observedMass_nonneg (I : Finset ℕ) (Y : ℕ → α) (j : α) :
    0 ≤ observedMass I Y j := by unfold observedMass; positivity

theorem observedMass_pos {I : Finset ℕ} {Y : ℕ → α} {j : α} (hj : j ∈ I.image Y) :
    0 < observedMass I Y j := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))

theorem observedMass_sum (I : Finset ℕ) (Y : ℕ → α) :
    ∑ j ∈ I.image Y, observedMass I Y j ≤ 1 := by
  unfold observedMass
  rw [← sum_div,← Nat.cast_sum,← card_eq_sum_card_image]
  exact div_self_le_one _

theorem antiLog_nonneg {I : Finset ℕ} {Y : ℕ → α} {i : ℕ} (hi : i ∈ I) :
    0 ≤ -log (observedMass I Y (Y i)) := by
  have hp := observedMass_pos (mem_image_of_mem Y hi)
  refine neg_nonneg.mpr (log_nonpos hp.le ?_)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)

theorem sampleCost_eq (I : Finset ℕ) (Y : ℕ → α) :
    sampleCost I Y = ∑ i ∈ I, -log (observedMass I Y (Y i)) := by
  unfold sampleCost observedMass
  exact sum_congr rfl fun _ _ ↦ by rw [← log_inv, inv_div]

theorem sampleCost_cross {I : Finset ℕ} (Y : ℕ → α) (Z : ℕ → β) (q : β → ℝ)
    (hz : ∀ i ∈ I, ∀ j ∈ I, Z i = Z j → Y i = Y j)
    (hq : ∀ j ∈ I.image Z, 0 < q j) (hs : ∑ j ∈ I.image Z, q j ≤ 1) :
    sampleCost I Y ≤ ∑ i ∈ I, -log (q (Z i)) := by
  let m (j : β) := ((I.filter fun i ↦ Z i = j).card:ℝ)
  have hp (j : β) (hj : j ∈ I.image Z) : 0 < m j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  have hb (i : ℕ) (hi : i ∈ I) :
      log ((I.card:ℝ) / (I.filter fun j ↦ Y j = Y i).card) ≤
        -log (q (Z i)) + (I.card*q (Z i)/m (Z i) - 1) := by
    have hf := hp _ (mem_image_of_mem Z hi)
    have hq' := hq _ (mem_image_of_mem Z hi)
    have hi' := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr ⟨i,hi⟩)
    have hu : m (Z i) ≤ ((I.filter fun j ↦ Y j = Y i).card:ℝ) := by
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,hz j hj i hi he⟩
    refine (log_le_log (div_pos hi' (hf.trans_le hu)) (div_le_div_of_nonneg_left hi'.le hf hu)).trans ?_
    have hm := log_le_sub_one_of_pos (show 0 < I.card/m (Z i)*q (Z i) by positivity)
    rw [log_mul (by positivity) hq'.ne',div_mul_eq_mul_div] at hm
    linarith
  have he : ∑ i ∈ I, I.card*q (Z i)/m (Z i) ≤ I.card := by
    rw [← sum_fiberwise_of_maps_to (g := Z) (t := I.image Z) (fun _ hi ↦ mem_image_of_mem _ hi)]
    refine le_trans ?_ (mul_le_of_le_one_right (Nat.cast_nonneg I.card) hs)
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ le_of_eq ?_
    have hx : ∀ i ∈ I.filter (fun i ↦ Z i = j),
        I.card*q (Z i)/m (Z i) = I.card*q j/m j := fun i hi ↦ by rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl hx,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hp j hj).ne'
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_of_nonpos_right (sub_nonpos.mpr he)

end RokickiConstant.GapCarry
