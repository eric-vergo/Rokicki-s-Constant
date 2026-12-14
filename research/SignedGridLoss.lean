/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SignedGridTargets

/-! # Removing the signed term with the least binary shift -/

open Filter Real Finset
namespace RokickiConstant.Stammer

private theorem common_shift {n N : ℕ} {y r : ℝ} (hn : N ≤ n)
    (h : ∀ k, N ≤ k → k ≤ n → ∀ a : ℤ, r ≤ |(2:ℝ)^k * y - a|)
    {s : Finset ℕ} (u : ℕ → ℤ) (v : ℕ → ℕ) (b : ℕ) (hb : b ≤ n-N)
    (hv : ∀ i ∈ s, b ≤ v i) :
    (2:ℝ)^b * r ≤ |(2:ℝ)^n * y - ∑ i ∈ s, (u i:ℝ) * 2^(v i)| := by
  let a := ∑ i ∈ s, u i * (2:ℤ)^(v i-b)
  have he : (2:ℝ)^b * a = ∑ i ∈ s, (u i:ℝ) * 2^(v i) := by
    unfold a
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (hv i hi)]
  have ht := mul_le_mul_of_nonneg_left (h (n-b) (by omega) (by omega) a)
    (show 0 ≤ (2:ℝ)^b by positivity)
  rwa [← abs_of_pos (show 0 < (2:ℝ)^b by positivity), ← abs_mul,
    mul_sub, he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : b ≤ n),
    abs_of_pos (show 0 < (2:ℝ)^b by positivity)] at ht

private theorem peel_bound {E U r T : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hu : 1 ≤ U) (ht : 0 ≤ T) (he : T * r ≤ E) :
    E + U*T ≤ E * U * (2/r) := by
  have hp := (mul_nonneg ht hr.le).trans he
  rw [← mul_div_assoc, le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans hu),
    mul_le_mul_of_nonneg_left hr' hp, mul_le_mul_of_nonneg_left hu hp]

theorem signedGridLoss_proof : signedGridLoss := by
  intro n N y r hn hr hr' h s u v
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hu
    by_cases hs : ∀ j ∈ s, n-N ≤ v j
    · have h₁ := common_shift hn h u v (n-N) le_rfl hs
      have hp : 1 ≤ ∏ i ∈ s, |(u i:ℝ)| := by
        have hz : 0 < ∏ i ∈ s, |u i| := prod_pos fun i hi ↦ abs_pos.mpr (hu i hi)
        exact_mod_cast (show (1:ℤ) ≤ ∏ i ∈ s, |u i| by omega)
      have ht : 1 ≤ 2/r := by rw [le_div_iff₀ hr]; linarith
      exact h₁.trans ((le_mul_of_one_le_right (abs_nonneg _) hp).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)))
    push Not at hs
    obtain ⟨j,hj,hj'⟩ := hs
    obtain ⟨i,hi,hv⟩ := exists_min_image s v ⟨j,hj⟩
    have ht := common_shift hn h u v (v i) ((hv j hj).trans hj'.le) hv
    have hp : 1 ≤ |(u i:ℝ)| := by exact_mod_cast Int.one_le_abs (hu i hi)
    have hb := peel_bound hr hr' hp (by positivity) ht
    let f (j : ℕ) := (u j:ℝ) * 2^(v j)
    have he : |(2:ℝ)^n*y - ∑ j ∈ s.erase i, f j| ≤
        |(2:ℝ)^n*y - ∑ j ∈ s, f j| * |(u i:ℝ)| * (2/r) := by
      have ha := abs_add_le ((2:ℝ)^n*y - ∑ j ∈ s, f j) (f i)
      rw [show (2:ℝ)^n*y - ∑ j ∈ s, f j + f i =
          (2:ℝ)^n*y - ∑ j ∈ s.erase i, f j by rw [← sum_erase_add _ _ hi]; ring] at ha
      refine ha.trans ?_
      unfold f
      rw [abs_mul (u i:ℝ), abs_of_pos (by positivity : 0 < (2:ℝ)^(v i))]
      exact hb
    refine (ih _ (erase_ssubset hi) (fun j hj ↦ hu j (mem_erase.mp hj).2)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (show 0 ≤ ∏ j ∈ s.erase i, |(u j:ℝ)| by positivity)) (by positivity)).trans_eq ?_
    rw [← prod_erase_mul _ _ hi, ← card_erase_add_one hi, pow_succ]
    unfold f
    ring

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.signedGridLoss_proof
