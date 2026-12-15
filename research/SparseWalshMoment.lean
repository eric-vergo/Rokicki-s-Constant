/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SparseWalshTargets
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fintype.CardEmbedding

/-! # A fixed even moment of averages over separated translates -/

open Finset Filter Topology
namespace RokickiConstant.DampedRace.Sparse

noncomputable def mean (f : ℕ → ℝ) (N : ℕ) : ℝ := (∑ m ∈ range N, f m) / N

noncomputable def spread (f : ℕ → ℝ) (D M m : ℕ) : ℝ :=
  (∑ i : Fin M, f (m+D*i.val)) / M

noncomputable def joint (f : ℕ → ℝ) (D : ℕ) {k M : ℕ} (g : Fin k → Fin M) (m : ℕ) : ℝ :=
  ∏ i, f (m+D*(g i).val)

private theorem moment_le (f : ℕ → ℝ) {N k : ℕ} (hn : 0 < N) (he : Even k) :
    (mean f N)^k ≤ mean (fun m ↦ (f m)^k) N := by
  have hw : ∑ _i ∈ range N, (N:ℝ)⁻¹ = 1 := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have hj := he.convexOn_pow.map_sum_le (fun _ _ ↦ by positivity) hw
    (fun i _ ↦ Set.mem_univ (f i))
  simpa only [mean,smul_eq_mul,← mul_sum,div_eq_inv_mul] using hj

private theorem moment_eq (f : ℕ → ℝ) (D M N k : ℕ) :
    mean (fun m ↦ (spread f D M m)^k) N =
      (∑ g : Fin k → Fin M, mean (joint f D g) N) / (M:ℝ)^k := by
  simp only [mean,spread,joint,div_pow,Fintype.sum_pow,← sum_div,div_div]
  rw [sum_comm,mul_comm]

private theorem joint_le {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    {k M : ℕ} (g : Fin k → Fin M) (D N : ℕ) : mean (joint f D g) N ≤ 1 := by
  have h (m) : joint f D g m ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [joint,abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hf _)
  have hu : ∑ m ∈ range N, joint f D g m ≤ N :=
    (sum_le_sum fun m _ ↦ h m).trans_eq (by simp)
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans (div_self_le_one _)

/-- Control the mean by the contributions of tuples without repetitions and
the probability of a repeated index when sampling with replacement. -/
theorem mean_le {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    {N M k : ℕ} (hn : 0 < N) (hm : 0 < M) (he : Even k) (D : ℕ) :
    (mean (spread f D M) N)^k ≤
      (∑ g : Fin k → Fin M with Function.Injective g, mean (joint f D g) N) / (M:ℝ)^k +
        (1 - M.descFactorial k / (M:ℝ)^k) := by
  refine (moment_le _ hn he).trans ?_
  rw [moment_eq]
  let T := univ.filter (fun g : Fin k → Fin M ↦ Function.Injective g)
  have hc : T.card = M.descFactorial k := by
    have hv := Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin M))
    simpa [T,Fintype.card_subtype] using hv
  have hb : (∑ g ∈ univ \ T, mean (joint f D g) N) ≤ (M:ℝ)^k - M.descFactorial k := by
    refine (sum_le_sum fun g _ ↦ joint_le hf g D N).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),
      hc,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_sub (Nat.descFactorial_le_pow _ _),Nat.cast_pow]
  rw [← sum_sdiff (subset_univ T),add_div,add_comm]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_)
  rw [sub_div,div_self (by positivity)]

theorem repeat_limit (k : ℕ) :
    Tendsto (fun M : ℕ ↦ 1 - M.descFactorial k / (M:ℝ)^k) atTop (𝓝 0) := by
  have hz : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    positivity
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)
  simpa only [sub_self,Pi.div_apply] using ht.const_sub 1

end RokickiConstant.DampedRace.Sparse

#print axioms RokickiConstant.DampedRace.Sparse.mean_le
