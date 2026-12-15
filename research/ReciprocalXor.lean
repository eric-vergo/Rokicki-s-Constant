/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ReciprocalXorBins

/-! # Superposing physical partitions forces a positive reciprocal score -/

open Finset
namespace RokickiConstant.ReciprocalXor

private theorem geometric (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Ico a b, 1/(2:ℝ)^i) ≤ 2/(2:ℝ)^a := by
  have e : (∑ i ∈ Ico a b, 1/(2:ℝ)^i) = 2/(2:ℝ)^a - 2/(2:ℝ)^b := by
    induction b,h using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [sum_Ico_succ_top h,ih,pow_succ]
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

private theorem gap_le {p : ℕ → ℕ} {L M m n : ℕ} (hl : 0 < L) (hm : 0 < M)
    (he : bin p L M m = bin p L M n) : L + (p n - p m) ≤ 33 * L * M := by
  have hn := Nat.lt_div_mul_add (a := p n) (show 0 < 32*M*L by positivity)
  unfold bin at he
  rw [← he] at hn
  have hw := Nat.div_mul_le_self (p m) (32*M*L)
  have ht : L ≤ M*L := Nat.le_mul_of_pos_left L hm
  have hx : 33*L*M = 32*M*L + M*L := by ring
  omega

private theorem per_pair (p : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (L m n : ℕ) (hl : 0 < L) :
    (∑ j ∈ Ico (L/2) L, together v L (bin p L (2^j)) m n / ((2^j:ℕ):ℝ)) ≤
      66 * (gram v L m n * L / (L + (p n - p m : ℕ) : ℝ)) := by
  let T := (Ico (L/2) L).filter (fun j ↦ bin p L (2^j) m = bin p L (2^j) n)
  have hg : 0 ≤ gram v L m n := sq_nonneg _
  have he : (∑ j ∈ Ico (L/2) L, together v L (bin p L (2^j)) m n / ((2^j:ℕ):ℝ)) =
      gram v L m n * ∑ j ∈ T, 1/(2:ℝ)^j := by
    rw [mul_sum]
    simp [T,sum_filter,together,div_eq_mul_inv,ite_mul]
  rw [he]
  by_cases ht : T.Nonempty
  · let a := T.min' ht
    have ha : a ∈ T := min'_mem T ht
    have hx := gap_le hl (Nat.two_pow_pos a) (mem_filter.mp ha).2
    have hx' : (L:ℝ) + ((p n - p m : ℕ):ℝ) ≤ 33 * L * (2:ℝ)^a := by exact_mod_cast hx
    have hu : T ⊆ Ico a L := fun j hj ↦
      mem_Ico.mpr ⟨min'_le T j hj,(mem_Ico.mp (mem_filter.mp hj).1).2⟩
    have hv := (sum_le_sum_of_subset_of_nonneg (f := fun j ↦ 1/(2:ℝ)^j)
      hu (fun _ _ _ ↦ by positivity)).trans (geometric a L (mem_Ico.mp (hu ha)).2.le)
    refine (mul_le_mul_of_nonneg_left hv hg).trans ?_
    have hb : 2/(2:ℝ)^a ≤ 66*L / (L + (p n - p m : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left hb hg).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp ht,sum_empty,mul_zero]
    positivity

private theorem power_lower (j : ℕ) (hj : 8 ≤ j) : 8*j+4 ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem reciprocalFloor_proof : reciprocalFloor := by
  intro p v N hN L hp hv
  have hn : 0 < N := (Nat.two_pow_pos 15).trans_le hN
  have hL : 16 ≤ L := Nat.succ_le_succ ((Nat.le_log_iff_pow_le (by decide) hn.ne').mpr hN)
  have hl : 0 < L := by omega
  have hs (j : ℕ) (hj : j ∈ Ico (L/2) L) : (N:ℝ)*L/8 ≤
      (∑ n ∈ range N, ∑ m ∈ range n, together v L (bin p L (2^j)) m n) / ((2^j:ℕ):ℝ) := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    have hm := power_lower j (by omega)
    exact scale_lower p v hl (by omega)
      ((Nat.le_log_iff_pow_le (by decide) hn.ne').mp (Nat.le_of_lt_succ h₂)) hp hv
  let A := ∑ n ∈ range N, ∑ m ∈ range n, gram v L m n * L / (L + (p n - p m : ℕ) : ℝ)
  have he : ((Ico (L/2) L).card:ℝ) * ((N:ℝ)*L/8) ≤ 66*A := by
    have ht := sum_le_sum hs
    rw [sum_const,nsmul_eq_mul] at ht
    simp_rw [sum_div] at ht
    rw [sum_comm (s := Ico (L/2) L)] at ht
    refine ht.trans ?_
    unfold A
    simp only [mul_sum]
    apply sum_le_sum
    intro n _
    rw [sum_comm]
    exact sum_le_sum fun m _ ↦ per_pair p v L m n hl
  have hc : (L:ℝ) ≤ 2*((Ico (L/2) L).card:ℝ) := by
    exact_mod_cast (show L ≤ 2*(Ico (L/2) L).card by rw [Nat.card_Ico]; omega)
  change 1/4224 ≤ A / (4 * N * (L:ℝ)^2)
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hc (show 0 ≤ (N:ℝ)*L by positivity)]

end RokickiConstant.ReciprocalXor

#print axioms RokickiConstant.ReciprocalXor.reciprocalFloor_proof
