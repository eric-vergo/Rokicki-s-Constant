/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapIntensity

/-! # Anti-concentration gives positive mass to small preceding prices -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

private theorem lower_shift (N L : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∑ i ∈ Ico N (2*N), f i ≤ (∑ i ∈ Ico N (2*N), f (i+L)) + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    let g i := f (i+L)
    have ht : ∑ i ∈ Ico N (2*N), (g (i+1)-g i) = g (2*N) - g N := by
      rw [sum_Ico_eq_sub _ (by omega), sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right]
    rw [sum_sub_distrib] at ht
    unfold g at ht
    simp_rw [Nat.add_right_comm _ 1 L, Nat.add_assoc _ L 1] at ht
    rw [Nat.cast_succ]
    linarith [(hf (2*N+L)).1, (hf (N+L)).2]

private theorem tail_deviation {q : ℚ} (hq : (q : ℝ) = primeSeries) (i L k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    |gapTail (i+L) / x - 1| ≤ gapTail (i+L) / x - 1 + 4 * (2 / 2^k) +
      2 * intensityWeight q.den i L k x / (2 / 2^k)^k := by
  let d := 2 / (2:ℝ)^k
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have hu : (carryResidue q.den i L:ℝ) / q.den / x ≤ gapTail (i+L) / x :=
    div_le_div_of_nonneg_right
    ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact residue_le_terminal hq i L)) hx.le
  have h := intensityWeight_nonneg q.den i L k x
  have ht : 0 ≤ 2 * intensityWeight q.den i L k x / d^k := by positivity
  change _ ≤ _ + 4 * d + 2 * intensityWeight q.den i L k x / d^k
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  rcases le_or_gt (1 - 2*d) (gapTail (i+L) / x) with h₁|h₁
  · linarith
  have hh : d^k ≤ intensityWeight q.den i L k x := by
    apply pow_le_pow_left₀ hd.le
    refine le_max_of_le_left ?_
    change d ≤ 1 - d - _
    linarith
  have hw : 2 ≤ 2 * intensityWeight q.den i L k x / d^k :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith [div_pos (gapTail_positive (i+L)) hx]

theorem deviation_weight_bound {q : ℚ} (hq : (q : ℝ) = primeSeries)
    (N L k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ i ∈ Ico N (2*N), min 1 |(blockNumerator i 1 : ℝ) / x - 1| ≤
      3 * ((primeTail (2*N+L) - primeTail (N+L)) / x - N + N * (4 * (2 / 2^k)) +
        2 * weightMass q.den N L k x / (2 / 2^k)^k) + 1 + L := by
  let f i := min 1 |(blockNumerator i 1 : ℝ) / x - 1|
  let g i := |gapTail (i+L) / x - 1|
  let v i := min 1 (g i)
  have hv (i) : 0 ≤ v i ∧ v i ≤ 1 := ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have ht : ∑ i ∈ Ico N (2*N), (v (i+1)-v i) = v (2*N) - v N := by
    rw [sum_Ico_eq_sub _ (by omega), sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right]
  rw [sum_sub_distrib] at ht
  have hpoint (i : ℕ) : f (i+L) ≤ 2 * g i + v (i+1) := by
    have hg : 0 ≤ g i := abs_nonneg _
    rcases le_or_gt 1 (g (i+1)) with hi|hi
    · unfold v
      rw [min_eq_left hi]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
    unfold v
    rw [min_eq_right hi.le]
    refine (min_le_right _ _).trans ?_
    have h := blockNumerator_add_gapTail (i+L) 1
    rw [pow_one, ← Nat.add_right_comm i 1 L] at h
    have he : (blockNumerator (i+L) 1:ℝ) / x - 1 =
        2 * (gapTail (i+L) / x - 1) - (gapTail (i+1+L) / x - 1) := by
      field_simp
      linarith
    rw [he]
    refine (abs_sub _ _).trans ?_
    unfold g
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hsum := sum_le_sum (s := Ico N (2*N)) (fun i _ ↦ hpoint i)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hvg : ∑ i ∈ Ico N (2*N), v i ≤ ∑ i ∈ Ico N (2*N), g i :=
    sum_le_sum fun i _ ↦ min_le_right _ _
  have hg := sum_le_sum (s := Ico N (2*N)) (fun i _ ↦ tail_deviation hq i L k hx)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_terminal,
    sum_const, sum_const, Nat.card_Ico, show 2*N-N=N by omega, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum] at hg
  refine (lower_shift N L f fun i ↦ ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩).trans ?_
  unfold weightMass
  change ∑ i ∈ Ico N (2*N), g i ≤ _ at hg
  linarith only [ht, (hv (2*N)).2, (hv N).1, hsum, hvg, hg]

end RokickiConstant.GapCarry
