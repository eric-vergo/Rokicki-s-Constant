/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSparseSwitch

/-! # Deterministic spacing of visits to a thin binary switch boundary -/

open Finset
namespace RokickiConstant.GapCarry

def band (b k n : ℕ) : Prop := |distAt b n - 1/4| ≤ 1 / 2^(k+3)

theorem band_separated {b k n m : ℕ} (hk : 0 < k) (hn : band b k n)
    (hm : band b k m) (h : n < m) : n + k < m := by
  let η := (1 : ℝ) / 2^(k+3)
  have hη : η ≤ 1/16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) (by omega))
  have ha : -η ≤ distAt b n - 1/4 ∧ distAt b n - 1/4 ≤ η := abs_le.mp hn
  have hb : -η ≤ distAt b m - 1/4 ∧ distAt b m - 1/4 ≤ η := abs_le.mp hm
  have hs : 1/2 - 2*η ≤ distAt b (n+1) := by
    rw [distAt_step]
    exact le_min (by linarith) (by linarith)
  have hd (j : ℕ) : distAt b (n+2+j) ≤ 2^(2+j) * η := by
    induction j with
    | zero =>
      rw [Nat.add_zero, Nat.add_zero, distAt_step]
      exact min_le_of_right_le (by norm_num; linarith)
    | succ j ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, distAt_step, pow_succ]
      exact min_le_of_left_le (by linarith)
  by_contra! hm'
  by_cases he : m = n+1
  · subst m
    linarith
  let j := m-(n+2)
  have hj : n+2+j=m := by unfold j; omega
  have ht := hd j
  rw [hj] at ht
  have hl : (2 : ℝ)^(2+j)*η ≤ 1/8 := by
    unfold η
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    rw [pow_add (2:ℝ) k 3, show (8:ℝ) = 2^3 by norm_num]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  linarith

theorem spaced_count {S : Finset ℕ} {N k : ℕ} (hk : 0 < k)
    (hs : S ⊆ Ico N (2*N)) (hd : ∀ n ∈ S, ∀ m ∈ S, n < m → n+k < m) :
    (S.card : ℝ) ≤ 1 + N / (k : ℝ) := by
  let f := fun n : ℕ ↦ (n-N)/k
  have hf {n m} (hn : n ∈ S) (hm : m ∈ S) (h : n < m) : f n < f m := by
    have h₁ := mem_Ico.mp (hs hn)
    have h₂ := hd _ hn _ hm h
    have h₃ : (n-N+k)/k ≤ (m-N)/k := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hk] at h₃
    exact h₃
  have hc : S.card ≤ (range (N/k+1)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro n hn
      have := mem_Ico.mp (hs hn)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro n hn m hm he
      exact le_antisymm (le_of_not_gt (fun h ↦ (hf hm hn h).ne he.symm))
        (le_of_not_gt (fun h ↦ (hf hn hm h).ne he))
  rw [card_range] at hc
  have hu : ((N/k : ℕ) : ℝ) ≤ N / (k : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N k)
  have hv : (S.card : ℝ) ≤ ((N/k : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  linarith

end RokickiConstant.GapCarry
