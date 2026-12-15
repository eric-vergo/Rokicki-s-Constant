/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareDilation

/-! # The triangular transformation from valuation bins to dyadic counts -/

open Finset
namespace RokickiConstant.TwoSquare
noncomputable section

def total (h : ℕ) (g : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ support N, g (min h (padicValNat 2 s))

private theorem sum_count (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (Nat.count Nat.IsSumTwoSq n), g (Nat.sumTwoSq k) =
      ∑ s ∈ range n, if Nat.IsSumTwoSq s then g s else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,Finset.sum_range_succ _ n]
    by_cases h : Nat.IsSumTwoSq n
    · rw [ite_eq_left h,ite_eq_left h,Finset.sum_range_succ,ih,Nat.sumTwoSq,Nat.nth_count h]
    · rw [ite_eq_right h,ite_eq_right h,add_zero,add_zero,ih]

theorem total_prefix (h : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    total h g n = ∑ k ∈ range (Nat.sumTwoSqCount n), g (bin h k) := by
  unfold total support
  rw [sum_filter]
  exact (sum_count (fun s ↦ g (min h (padicValNat 2 s))) (n+1)).symm

private theorem even_support (n : ℕ) :
    (support (2*n)).filter (fun s ↦ 2 ∣ s) = (support n).image (2*·) := by
  ext s
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨h,⟨a,rfl⟩⟩
    rw [mem_support,Nat.isSumTwoSq_two_mul_iff] at h
    exact ⟨a,mem_support.mpr ⟨by omega,h.2⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    rw [mem_support,Nat.isSumTwoSq_two_mul_iff]
    rw [mem_support] at ha
    exact ⟨⟨by omega,ha.2⟩,dvd_mul_right _ _⟩

theorem valuation_step {s : ℕ} (hs : 0 < s) :
    padicValNat 2 (2*s) = padicValNat 2 s + 1 := by
  rw [Nat.padicValNat_def,Nat.multiplicity_mul (by decide : (2:ℕ) ≠ 0) hs.ne',
    Nat.Prime.multiplicity_self,Nat.padicValNat_def,add_comm]

theorem valuation_odd {s : ℕ} (hs : ¬ 2 ∣ s) : padicValNat 2 s = 0 := by
  rw [Nat.padicValNat_def,multiplicity_eq_zero_of_not_dvd hs]

theorem total_step (h : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    total (h+1) g (2*n) = total h (fun i ↦ g (i+1) - g 0) n + g 0*B (2*n) := by
  let f (s : ℕ) := g (min (h+1) (padicValNat 2 s)) - g 0
  have he : (∑ s ∈ support (2*n), f s) =
      ∑ s ∈ (support (2*n)).filter (fun s ↦ 2 ∣ s), f s := by
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    split
    · rfl
    · rename_i hs
      simp [f,valuation_odd hs]
  rw [even_support,sum_image (by intro a _ b _ he; exact Nat.eq_of_mul_eq_mul_left (by decide) he)] at he
  have ht : ∑ s ∈ support (2*n), f s = total h (fun i ↦ g (i+1) - g 0) n := by
    rw [he]
    apply sum_congr rfl
    intro s hs
    unfold f
    rw [valuation_step (mem_support.mp hs).2.1,min_add_add_right]
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_support] at ht
  unfold total B at *
  linarith

end
end RokickiConstant.TwoSquare
