/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyFinite

/-! # Geometric comparison for the empirical entropy of a nonnegative integer -/

open Finset Real
namespace RokickiConstant.GapCarry

private theorem geometric_mass (S : Finset ℕ) {M : ℝ} (hM : 0 < M) :
    ∑ j ∈ S, (M/(M+1))^j/(M+1) ≤ 1 := by
  let q := M/(M+1)
  have hq : 0 < q := by unfold q; positivity
  let n := S.sup id + 1
  have hs : S ⊆ range n := fun j hj ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans ?_
  have he (j : ℕ) : (M/(M+1))^j/(M+1) = q^j - q^(j+1) := by
    change q^j/(M+1) = _
    rw [pow_succ, ← mul_one_sub]
    have hu : 1-q = 1/(M+1) := by unfold q; field_simp; ring
    rw [hu, mul_one_div]
  simp_rw [he]
  rw [sum_range_sub',pow_zero]
  exact sub_le_self _ (by positivity)

theorem entropy_geometric {N : ℕ} (hn : 0 < N) (Y : ℕ → ℕ) {M : ℝ} (hM : 0 < M) :
    shellEntropy N Y ≤ log M + ((∑ i ∈ Ico N (2*N), (Y i:ℝ))/N+1)/M := by
  let q (j : ℕ) := (M/(M+1))^j/(M+1)
  have hq (j : ℕ) : 0 < q j := by unfold q; positivity
  have hb (j : ℕ) : - log (q j) ≤ log M + ((j:ℝ)+1)/M := by
    have ht := log_le_sub_one_of_pos (show 0 < (M+1)/M by positivity)
    rw [log_div (by positivity) hM.ne',add_div,div_self hM.ne'] at ht
    unfold q
    rw [log_div (by positivity) (by positivity),log_pow,log_div hM.ne' (by positivity)]
    rw [add_div,← mul_one_div (j:ℝ) M]
    linarith only [ht,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) j)]
  refine (entropy_le_cross hn Y q hq (geometric_mass _ hM)).trans ?_
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ hb (Y i))
    (Nat.cast_nonneg N)).trans_eq ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Ico,show 2*N-N=N by omega]
  field_simp

end RokickiConstant.GapCarry
