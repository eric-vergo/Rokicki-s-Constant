/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SmoothedMomentTargets

/-! # Removing triangular weights on consecutive words -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

private theorem smooth_zero {r : ℕ} (F : Word (r + 2) → ℝ) (H N : ℕ) :
    smoothCoeff F H N 0 = (∑ m ∈ range (N - (r + 1)),
      (overlap H m (m + (r + 1)) : ℝ) *
        F (block (fun i ↦ (rokickiDigit i : Bit)) (r + 2) m)) / (H * (N : ℝ)) := by
  let g := (OrderIso.refl (Fin r)).toOrderEmbedding
  have he : (univ : Finset (Fin r ↪o Fin r)) = {g} := by
    have h (f : Fin r ↪o Fin r) : f = univ.orderEmbOfFin (by simp : (univ : Finset (Fin r)).card = r) :=
      orderEmbOfFin_unique' _ (fun _ ↦ mem_univ _)
    ext f
    exact iff_of_true (mem_univ _) (mem_singleton.mpr ((h f).trans (h g).symm))
  have hs (m : ℕ) : selection (d := 0) m g = block (fun i ↦ (rokickiDigit i : Bit)) (r + 2) m := by
    funext i
    unfold selection block g
    split_ifs <;> simp only [OrderIso.coe_toOrderEmbedding, OrderIso.refl_apply] <;> congr 2 <;> omega
  simp only [smoothCoeff, Nat.add_zero, he, sum_singleton, hs]

private theorem span_total (K N : ℕ) (hk : K ≤ N) :
    ∑ m ∈ range (N - K), ((oddPrime (m + K) : ℝ) - oddPrime m) ≤ K * (oddPrime N : ℝ) := by
  let f := fun i ↦ (oddPrime i : ℝ)
  have he := (sum_range_add f K (N - K)).symm.trans
    (by rw [Nat.add_comm K (N - K), sum_range_add f (N - K) K])
  have hu : ∑ i ∈ range K, f (N - K + i) ≤ K * (oddPrime N : ℝ) := by
    simpa using sum_le_card_nsmul (range K) (fun i ↦ f (N - K + i)) (oddPrime N : ℝ)
      (fun i hi ↦ Nat.cast_le.mpr (oddPrime_strictMono.monotone
        (by have := mem_range.mp hi; omega : N - K + i ≤ N)))
  have hl : 0 ≤ ∑ i ∈ range K, f i := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  simp_rw [Nat.add_comm K] at he
  rw [sum_sub_distrib]
  unfold f at *
  linarith

/-- Removing all overlap weights costs at most the sum of spans and the final K starts. -/
theorem weighted_error (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ 1) (K H N : ℕ) (hk : K ≤ N) :
    |(H : ℝ) * ∑ m ∈ range N, f m -
      ∑ m ∈ range (N - K), (overlap H m (m + K) : ℝ) * f m| ≤
      K * (oddPrime N : ℝ) + K * (H : ℝ) := by
  have he : ∑ m ∈ range N, f m = ∑ m ∈ range (N - K), f m +
      ∑ i ∈ range K, f (N - K + i) := by
    simpa [Nat.sub_add_cancel hk] using sum_range_add f (N-K) K
  rw [he, mul_add, add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (span_total K N hk))
    intro m _
    have hs : oddPrime m ≤ oddPrime (m + K) := oddPrime_strictMono.monotone (by omega)
    have hu : (overlap H m (m + K) : ℝ) ≤ H := Nat.cast_le.mpr (Nat.sub_le _ _)
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
    refine (mul_le_of_le_one_right (sub_nonneg.mpr hu) (hf m)).trans ?_
    rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
    exact_mod_cast (show H + oddPrime m ≤ oddPrime (m + K) + overlap H m (m + K) by
      unfold overlap; omega)
  · rw [abs_mul, Nat.abs_cast, mul_comm _ (H : ℝ)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ ↦ hf (N - K + i)).trans_eq (by simp))) (by positivity)

/-- An eventual upper bound on the next prime outside the support. -/
theorem guard_le : ∀ᶠ N : ℕ in atTop, oddPrime N ≤ 32 * N * (Nat.log 2 N + 1) := by
  filter_upwards [eventually_ge_atTop 4] with N hN
  let j := Nat.log 2 N + 1
  have hj : 2 ≤ j := Nat.le_succ_of_le
    ((Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).2 hN)
  have hn : N < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hm : 2 ^ j ≤ 2 * N := by
    rw [show j = Nat.log 2 N + 1 from rfl, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
    exact Nat.pow_log_le_self _ (by omega)
  refine (oddPrime_strictMono.monotone (by omega : N ≤ 2 ^ j + 2 * j)).trans
    ((oddPrime_guard_le j hj).trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

theorem smoothTransfer_proof : smoothTransfer := by
  intro r F hF h
  let K := r + 1
  let f (m : ℕ) := F (block (fun i ↦ (rokickiDigit i : Bit)) (r + 2) m)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hm⟩ := exists_nat_gt (32 * (K : ℝ) / (ε / 3))
  obtain ⟨B, hB, hs, C, A, hc, ha, hu⟩ := h M
  have hbp : 0 < (B : ℝ) :=
    lt_of_lt_of_le (lt_trans (by unfold K; positivity) hm) (Nat.cast_le.mpr hB)
  have hsmall : 32 * (K : ℝ) / B < ε / 3 := by
    rw [div_lt_iff₀ hbp, mul_comm (ε / 3)]
    exact (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp (hm.trans_le (Nat.cast_le.mpr hB))
  have hz := geometricInversion_proof (fun N ↦ N + 1)
    (fun N ↦ smoothCoeff F (width B N) N) (fun _ ↦ Nat.succ_pos _) hs ⟨C,A,hc,ha,hu⟩
  have ht := tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)
  filter_upwards [eventually_ge_atTop K, guard_le,
    ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    (Metric.tendsto_nhds.mp hz) (ε / 3) (by positivity)] with N hk hn ht' hz'
  let H := width B N
  have hp : 0 < N := (Nat.succ_pos r).trans_le hk
  have hh : 0 < (H : ℝ) := by
    have : 0 < B := by exact_mod_cast hbp
    unfold H width
    positivity
  have hw := weighted_error f (fun m ↦ hF _) K H N hk
  have hguard : (oddPrime N : ℝ) * B ≤ 32 * N * H := by
    have : (oddPrime N : ℝ) ≤ 32 * N * (Nat.log 2 N + 1 : ℝ) := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right this hbp.le).trans_eq ?_
    unfold H width
    push_cast
    ring
  have he : |(∑ m ∈ range N, f m) / N - smoothCoeff F H N 0| ≤ 32 * K / (B : ℝ) + K / (N : ℝ) := by
    rw [smooth_zero, show (∑ m ∈ range N, f m) / N =
      H * (∑ m ∈ range N, f m) / (H * (N : ℝ)) by field_simp,
      ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (H : ℝ) * N), div_le_iff₀ (by positivity)]
    refine hw.trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left hguard (Nat.cast_nonneg K)]
  rw [Real.dist_eq, sub_zero] at hz' ⊢
  change |(∑ m ∈ range N, f m) / N| < ε
  change |smoothCoeff F H N 0| < ε / 3 at hz'
  have := abs_sub_abs_le_abs_sub ((∑ m ∈ range N, f m) / N) (smoothCoeff F H N 0)
  linarith

theorem smoothWordLaw_proof : smoothWordLaw := by
  intro h
  apply subexponentialCollision_iff_rokickiConstant.mp
  apply (subexponentialCollision_iff_normal _).mpr
  apply normal_of_eventual_domination (by norm_num : (0 : ℝ) < 3)
  intro L hL
  rw [Filter.eventually_all]
  intro w
  match L with
  | 0 => omega
  | 1 =>
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hc : count (fun i ↦ (rokickiDigit i : Bit)) w N ≤ N :=
      (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    rw [div_le_iff₀ (by positivity)]
    linarith [show (count (fun i ↦ (rokickiDigit i : Bit)) w N : ℝ) ≤ N by exact_mod_cast hc]
  | r + 2 =>
    have hq : (0 : ℝ) < 1 / 2 ^ (r + 2) := by positivity
    have hb : (1 : ℝ) / 2 ^ (r + 2) ≤ 1 := one_div_le_one_div_of_le (by norm_num)
      (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num)
    have ht := smoothTransfer_proof r _ (by
      intro v
      rw [abs_le]
      split <;> constructor <;> linarith) (h r w)
    filter_upwards [ht.eventually (ge_mem_nhds hq), eventually_gt_atTop 0] with N he hn
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ (by positivity)] at he
    unfold count
    rw [div_le_iff₀ (by positivity), show (3 : ℝ) / 2 ^ (r + 2) = 3 * (1 / 2 ^ (r + 2)) by ring]
    linarith

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.smoothTransfer_proof
#print axioms RokickiConstant.MarkedMoments.smoothWordLaw_proof
