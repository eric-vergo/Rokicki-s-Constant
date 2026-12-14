/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeMomentBridge

/-! # Normality from fixed-order marked selections in a single window per length -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

private theorem restore_missed {K B L N : ℕ} (w : Word L) (hK : 0 < K)
    (hB : 32 * K * 2 ^ L ≤ B) (hN : 0 < N)
    (hm : (N - (covered K B N).card) * B ≤ 32 * K * N)
    (hc : (keptCount (fun i ↦ (rokickiDigit i : Bit)) w (covered K B N) : ℝ) / N ≤ 2 / 2 ^ L) :
    (count (fun i ↦ (rokickiDigit i : Bit)) w N : ℝ) / N ≤ 3 / 2 ^ L := by
  let d := fun i ↦ (rokickiDigit i : Bit)
  let S := covered K B N
  have he : count d w N ≤ keptCount d w S + (N - S.card) := by
    have hs : (range N).filter (fun m ↦ block d L m = w) ⊆
        (S.filter fun m ↦ block d L m = w) ∪ (range N \ S) := by
      intro m h
      obtain ⟨hm, hw⟩ := mem_filter.mp h
      by_cases h : m ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hw⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hm, h⟩)
    have hn := (card_le_card hs).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show S ⊆ range N from filter_subset _ _), card_range] at hn
    exact hn
  have hmiss : (N - S.card) * 2 ^ L ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32 * K)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hB).trans hm
  have hm' : ((N - S.card : ℕ) : ℝ) / N ≤ 1 / 2 ^ L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hmiss
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_add, add_div]
  exact (add_le_add hc hm').trans_eq (by ring)

private theorem prefix_bound (d : ℕ → Bit) (S : Finset ℕ) (N : ℕ)
    {L M : ℕ} (hl : L ≤ M)
    (hu : ∀ w : Word M, (keptCount d w S : ℝ) / N ≤ 2 / 2 ^ M) :
    ∀ w : Word L, (keptCount d w S : ℝ) / N ≤ 2 / 2 ^ L := by
  induction M, hl using Nat.le_induction with
  | base => exact hu
  | succ M _ ih =>
    apply ih
    intro w
    let e := Fin.snocEquiv (fun _ : Fin (M + 1) ↦ Bit)
    have he : keptCount d w S = ∑ b : Bit, keptCount d (e (b, w)) S := by
      simp only [keptCount, card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      have h (b : Bit) : block d (M + 1) m = e (b, w) ↔
          d (m + M) = b ∧ block d M m = w := by
        rw [← Equiv.symm_apply_eq e]
        change (d (m + M), block d M m) = (b, w) ↔ _
        simp
      by_cases hm : block d M m = w <;> simp [h, hm]
    rw [he, Nat.cast_sum, sum_div]
    refine (sum_le_sum fun b _ ↦ hu (e (b, w))).trans_eq ?_
    simp [ZMod.card, pow_succ]
    ring

private theorem normal_of_domination
    (h : ∀ L : ℕ, 0 < L → ∀ᶠ N in atTop, ∀ w : Word L,
      (count (fun i ↦ (rokickiDigit i : Bit)) w N : ℝ) / N ≤ 3 / 2 ^ L) :
    rokickiConstant.IsNormal 2 :=
  subexponentialCollision_iff_rokickiConstant.mp
    ((subexponentialCollision_iff_normal _).mpr (normal_of_eventual_domination (by norm_num) h))

theorem primeMomentLaw_proof : primeMomentLaw := by
  intro h
  apply normal_of_domination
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
    obtain ⟨B, hB, hb, hg⟩ := h r w
    filter_upwards [eventually_gt_atTop 0, covered_bound hb hg, missed_bound (r + 1) B]
      with N hn hc hm
    exact restore_missed w (Nat.succ_pos _) hB hn hm hc

theorem sparsePrimeMomentLaw_proof : sparsePrimeMomentLaw := by
  intro h
  apply normal_of_domination
  intro L _
  obtain ⟨r, B, hr, hb, hw⟩ := h (max L (32 * 2 ^ L))
  have hB : 32 * (r + 1) * 2 ^ L ≤ B := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hb
  have hu : ∀ᶠ N in atTop, ∀ w : Word (r + 2),
      (keptCount (fun i ↦ (rokickiDigit i : Bit)) w (covered (r + 1) B N) : ℝ) / N ≤
        2 / 2 ^ (r + 2) :=
    Filter.eventually_all.mpr fun w ↦ covered_bound (hw w).1 (hw w).2
  filter_upwards [eventually_gt_atTop 0, hu, missed_bound (r + 1) B] with N hn hc hm w
  exact restore_missed w (Nat.succ_pos _) hB hn hm (prefix_bound _ _ _ (by omega) hc w)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeMomentLaw_proof
#print axioms RokickiConstant.MarkedMoments.sparsePrimeMomentLaw_proof
