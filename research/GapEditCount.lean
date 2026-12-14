/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSparseModelTargets

/-! # Counting edits covered by sparse neighborhoods and separated chunk ends -/

open Finset
namespace RokickiConstant.GapModel

def near (A : Finset ℕ) (J : ℕ) : Finset ℕ := A.biUnion fun k ↦ Icc (k-J) (k+J)

theorem near_card (A : Finset ℕ) (J : ℕ) : (near A J).card ≤ A.card * (2*J+1) := by
  refine (card_biUnion_le ..).trans ?_
  have hh : ∑ _k ∈ A, (2*J+1) = A.card * (2*J+1) := by simp
  rw [← hh]
  exact sum_le_sum fun k _ ↦ by rw [Nat.card_Icc]; omega

theorem near_bound {A : Finset ℕ} {J n : ℕ} (hj : 4 ≤ J) (hn : J^2 ≤ n)
    (ha : J^2 * A.card ≤ 4*n + 2*J^2) : J * (near A J).card ≤ 18*n := by
  have he := Nat.mul_le_mul_left A.card (show 2*J+1 ≤ 3*J by omega)
  refine (Nat.mul_le_mul_left _ ((near_card A J).trans he)).trans ?_
  rw [show J * (A.card * (3*J)) = 3*(J^2*A.card) by ring]
  omega

theorem separated_bound {A : Finset ℕ} {J n : ℕ} (hj : 4 ≤ J) (hn : J^2 ≤ n)
    (ha : ∀ i ∈ A, i ≤ 2*n)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i < j → i + J/2 ≤ j) : J * A.card ≤ 9*n := by
  let k := J/2
  have hk : 0 < k := by unfold k; omega
  have hm {i j} (hi : i ∈ A) (hj : j ∈ A) (hlt : i < j) : i/k < j/k := by
    have hu : (i+k)/k ≤ j/k := Nat.div_le_div_right (hs i hi j hj hlt)
    rwa [Nat.add_div_right _ hk] at hu
  have hc : A.card ≤ (range (2*n/k+1)).card := by
    refine card_le_card_of_injOn (· / k) ?_ ?_
    · exact fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha i hi)))
    · intro i hi j hj he
      exact le_antisymm (le_of_not_gt (fun h ↦ (hm hj hi h).ne he.symm))
        (le_of_not_gt (fun h ↦ (hm hi hj h).ne he))
  rw [card_range] at hc
  have ht := Nat.mul_le_mul_right k hc
  rw [Nat.succ_mul] at ht
  have hu := Nat.div_mul_le_self (2*n) k
  have hv : J ≤ 3*k := by unfold k; omega
  have hw : k ≤ n := by
    have h : J ≤ J^2 := by nlinarith
    unfold k
    omega
  refine (Nat.mul_le_mul_right _ hv).trans ?_
  rw [show 3*k*A.card = 3*(A.card*k) by ring]
  omega

noncomputable def extended (x : ℕ → ℕ) (n : ℕ) :=
  (Icc n (2*n)).filter fun i ↦ x i ≠ primes i

theorem edit_cover (x : ℕ → ℕ) (n : ℕ) :
    edits x primes n + edits (step x) (step primes) n ≤ 3 * (extended x n).card := by
  have ha : edits x primes n ≤ (extended x n).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Ico_subset_Icc_self hi,hne⟩
  let A := extended x n
  have hb : edits (step x) (step primes) n ≤ (A ∪ A.image Nat.pred).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hne⟩ := mem_filter.mp hi
    by_cases he : x i = primes i
    · have hh : x (i+1) ≠ primes (i+1) := by
        intro he'
        exact hne (by rw [step,step,he,he'])
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨i+1,mem_filter.mpr ⟨mem_Icc.mpr (by have := mem_Ico.mp hi; omega),hh⟩,rfl⟩))
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨Ico_subset_Icc_self hi,he⟩))
  have ht := (card_union_le A (A.image Nat.pred)).trans (Nat.add_le_add_left card_image_le _)
  unfold A at hb ht
  omega

end RokickiConstant.GapModel
