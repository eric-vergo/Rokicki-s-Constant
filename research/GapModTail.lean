/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModClusterTargets
import research.GapLiftCover

/-! # A logarithmic tail and a dyadic cover for unrestricted prefixes -/

open Filter Finset Real Topology
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount ErdosPrimeSeries

theorem local_tail {A : ℝ} {x : ℕ → ℕ} {n : ℕ} {y : ℝ} (ha : 0 ≤ A) (hn : 1 ≤ n)
    (h : ∀ i ≥ n, near A x i) (hx : HasSum (term x) y) :
    |y - primeSeries - partialRead x n| ≤ A * (log n+1)/2^n := by
  have hp : HasSum (term primes) primeSeries := summable_primeSeries.hasSum
  have ht : Tendsto (partialRead x) atTop (𝓝 (y-primeSeries)) :=
    (hx.sub hp).tendsto_sum_nat
  apply le_of_tendsto ((ht.sub_const (partialRead x n)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  change |partialRead x m - partialRead x n| ≤ _
  unfold partialRead
  rw [← sum_Ico_eq_sub _ hm]
  apply (abs_sum_le_sum_abs ..).trans
  let f (i : ℕ) := A * (log i+1)/2^i
  have hb : ∑ i ∈ Ico n m, |delta x i| ≤ ∑ i ∈ Ico n m, (f i - f (i+1)) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hi' := hn.trans (mem_Ico.mp hi).1
    have ht : log ((i:ℝ)+1) ≤ log i+1 := by
      have hh : (1:ℝ) ≤ i := by exact_mod_cast hi'
      have hlog := log_le_log (by positivity : (0:ℝ) < i+1) (show (i:ℝ)+1 ≤ 2*i by linarith)
      rw [log_mul (by norm_num) (by positivity)] at hlog
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [delta,term,term,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(i+1))]
    apply (div_le_div_of_nonneg_right (h i (mem_Ico.mp hi).1) (by positivity)).trans
    unfold f
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    nlinarith
  rw [sum_Ico_eq_sub (fun i ↦ f i - f (i+1)) hm, sum_range_sub' f, sum_range_sub' f, sub_sub_sub_cancel_left] at hb
  exact hb.trans (sub_le_self _ (by
    have := log_nonneg (by exact_mod_cast (hn.trans hm) : (1:ℝ) ≤ m)
    unfold f; positivity))


theorem free_prefix {D n : ℕ} {x : ℕ → ℕ} {y : ℝ} (hx : HasSum (term x) y)
    (hy : y ≤ D) : ∃ j ∈ range (D*2^n+1), (∑ i ∈ range n, term x i) = (j:ℝ)/2^n := by
  have hs : ∃ j : ℕ, (∑ i ∈ range n, term x i) = (j:ℝ)/2^n := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨2*j+x n,?_⟩
      rw [Finset.sum_range_succ,hj,term,pow_succ]
      push_cast
      field_simp
  obtain ⟨j,hj⟩ := hs
  refine ⟨j,mem_range.mpr (Nat.lt_succ_iff.mpr ?_),hj⟩
  have hh := hx.summable.sum_le_tsum (range n) (fun i _ ↦ by unfold term; positivity)
  rw [hx.tsum_eq,hj] at hh
  exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp (hh.trans hy)

end MovingMod

end RokickiConstant.GapModel
