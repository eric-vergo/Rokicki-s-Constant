/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceLag

/-! # Bounding all higher lags by a common bound on each fixed gap product -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords

private theorem geometric (n : ℕ) :
    (∑ k ∈ range n, (1/3:ℝ)^k) ≤ 3/2 := by
  linarith [geom_sum_mul (1/3:ℝ) n, show 0 ≤ (1/3:ℝ)^n by positivity]

theorem diagonal_le (H N : ℕ) : offDiag (fun _ ↦ 1) H N (1/3) ≤ 1/2 := by
  refine (sum_le_sum (s := range N) fun k _ ↦
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (lag_bound (fun _ ↦ 1)
      (by intro; exact abs_one) H N k)) (show 0 ≤ (1/3:ℝ)^(k+1) by positivity)).trans ?_
  simp only [mul_one, pow_succ, ← sum_mul]
  linarith [geometric N]

private theorem tail_piece (a : ℕ → ℝ) (n k : ℕ) {t A : ℝ}
    (ht : |t| = 1/3) (ha : 0 ≤ A) (h : ∀ i ∈ range n, |a (k+i)| ≤ A) :
    |∑ i ∈ range n, t ^ (k+i+2) * a (k+i)| ≤ (1/3:ℝ)^k * A / 6 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_pow, ht]
  refine (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi)
    (show 0 ≤ (1/3:ℝ)^(k+i+2) by positivity)).trans ?_
  simp only [pow_add, ← sum_mul, ← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric n) (by positivity)) (by positivity)) ha).trans_eq ?_
  ring

/-- The threshold in N can depend on the marking and on the tolerance. -/
def bound (A : ℝ) : Prop :=
  ∀ J : Finset ℕ, J.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in atTop, |bias (delta digits) J N| ≤ A + ε

theorem race_bound {J : Finset ℕ} (hj : J.Nonempty) {t A ε : ℝ}
    (ht : |t| = 1/3) (ha : 0 ≤ A) (h : bound A) (he : 0 < ε) :
    ∀ᶠ N in atTop,
      |race J t N - t * bias (delta digits) J N| ≤ A/6 + ε := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)
  obtain ⟨K,hk⟩ := (hp.eventually (gt_mem_nhds he)).exists
  have hc : ∀ᶠ N in atTop, ∀ i ∈ range K, |lag J N (i+1)| ≤ A + ε := by
    refine (Finset.eventually_all _).mpr fun i _ ↦ ?_
    obtain ⟨I,hi,hu⟩ := lag_product hj (i+1)
    filter_upwards [lag_close _ hu (show 0 < ε/2 by positivity),h I hi (ε/2) (by positivity)]
      with N hN hI
    have he' := abs_sub (bias (delta digits) I N) (bias (delta digits) I N - lag J N (i+1))
    rw [sub_sub_cancel] at he'
    linarith
  filter_upwards [hc, eventually_ge_atTop (K+1),
    lag_close (J:=J) (I:=J) 0 (adjacent J) he] with N hc hn hzero
  let a (i : ℕ) := lag J N (i+1)
  have he₁ := tail_piece a K 0 ht (show 0 ≤ A + ε by positivity) (by simpa [a] using hc)
  have he₂ := tail_piece a (N-1-K) K ht zero_le_one
    (fun i _ ↦ lag_bound _ (abs_marked J) _ _ _)
  simp only [zero_add, pow_zero, one_mul] at he₁
  have hs : race J t N = t * lag J N 0 +
      ((∑ i ∈ range K, t ^ (i+2) * a i) +
        ∑ i ∈ range (N-1-K), t ^ (K+i+2) * a (K+i)) := by
    unfold race
    conv_lhs => arg 1; rw [show N = 1 + (K+(N-1-K)) by omega]
    rw [sum_range_add, sum_range_one, sum_range_add]
    simp only [a, zero_add, pow_one, Nat.add_comm 1]
  rw [hs, add_sub_right_comm, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, ht, abs_sub_comm]
  refine (add_le_add (mul_le_mul_of_nonneg_left hzero.le (by norm_num : (0:ℝ) ≤ 1/3))
    ((abs_add_le _ _).trans (add_le_add he₁ he₂))).trans ?_
  linarith

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.race_bound
