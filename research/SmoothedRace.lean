/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SmoothedMomentTransfer
import RokickiConstantPNT.DigitDensity

/-! # The signed two-bit moment and the four pair frequencies -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

private theorem sum_diagonals (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ d ∈ range (N + 1), ∑ m ∈ range (N - (1 + d)), g m (m + (1 + d)) =
      ∑ n ∈ range N, ∑ m ∈ range n, g m n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n ↦ ∑ m ∈ range n, g m n), ← ih]
    simp only [Nat.sub_eq_zero_of_le (by omega : N + 1 ≤ 1 + (N + 1)), range_zero, sum_empty, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun d ↦ ∑ m ∈ range (N - (1 + d)), g m (m + (1 + d)))]
    simp only [Nat.sub_eq_zero_of_le (by omega : N + 1 ≤ 1 + N), Nat.sub_eq_zero_of_le (by omega : N ≤ 1 + N), range_zero,
      sum_empty, add_zero]
    rw [← sum_range_reflect (fun m ↦ g m N), ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have := mem_range.mp hd
    rw [show N + 1 - (1 + d) = N - (1 + d) + 1 by omega, Finset.sum_range_succ]
    congr 2 <;> omega

private def bitSign (b : Bit) : ℝ := if b = 0 then 1 else -1

private theorem bit_sign_prod (a b : Bit) :
    (if a = b then (1 : ℝ) else -1) = bitSign a * bitSign b := by
  have h : ∀ x y : Bit, x ≠ 0 → y ≠ 0 → x = y := by decide
  unfold bitSign
  split_ifs <;> norm_num
  all_goals have := h a b; grind

private theorem bit_sign_digit (m : ℕ) : bitSign (rokickiDigit m : Bit) = raceSign m := by
  unfold bitSign raceSign rokickiDigit oddPrime
  split <;> norm_num

private theorem pair_prod {m n : ℕ} {w : Word 2}
    (hm : w 0 = (rokickiDigit m : Bit)) (hn : w 1 = (rokickiDigit n : Bit)) :
    pairSign w = raceSign m * raceSign n := by
  unfold pairSign
  rw [hm, hn, bit_sign_prod, bit_sign_digit, bit_sign_digit]

theorem smooth_pair_zero (H N : ℕ) :
    moment (N + 1) (smoothCoeff pairSign H N) 1 0 =
      (raceEnergy N H - H * (N : ℝ)) / (2 * H * (N : ℝ)) := by
  let g (m n : ℕ) := raceSign m * raceSign n * overlap H m n
  have he (d m : ℕ) (f : Fin 0 ↪o Fin (0 + d)) :
      pairSign (selection m f) = raceSign m * raceSign (m + (1 + d)) := by
    apply pair_prod <;> simp [selection]
  have hu (d : ℕ) : (univ : Finset (Fin 0 ↪o Fin (0 + d))).card = 1 := by
    let f : Fin 0 ↪o Fin (0 + d) := OrderEmbedding.ofStrictMono Fin.elim0
      (fun i ↦ Fin.elim0 i)
    rw [show (univ : Finset (Fin 0 ↪o Fin (0 + d))) = {f} by
      ext e; exact iff_of_true (mem_univ _) (mem_singleton.mpr (RelEmbedding.ext fun i ↦ Fin.elim0 i))]
    exact card_singleton _
  have hs (d : ℕ) : smoothCoeff pairSign H N d =
      (∑ m ∈ range (N - (1 + d)), g m (m + (1 + d))) / (H * (N : ℝ)) := by
    unfold smoothCoeff
    simp only [he, sum_const, hu, one_smul, g, mul_comm (↑(overlap _ _ _) : ℝ)]
  unfold moment
  simp only [one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, hs]
  rw [← sum_div, sum_diagonals, raceEnergy_eq, add_sub_cancel_left, mul_assoc]
  exact (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm

private noncomputable def digits (m : ℕ) : Bit := rokickiDigit m

private theorem sign_mean :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, raceSign m) / N) atTop (𝓝 0) := by
  have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (PNT.tendsto_rokickiDigit_mean.const_mul 2)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  have he (m : ℕ) : raceSign m = 1 - 2 * (rokickiDigit m : ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  simp_rw [he, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

private theorem shifted_mean :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, raceSign (m + 1)) / N) atTop (𝓝 0) := by
  have ht := sign_mean.comp (tendsto_add_atTop_nat 1)
  have h1 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (raceSign 0)
  have he := (ht.mul (h1.const_add 1)).sub h0
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [Finset.sum_range_succ' raceSign N]
  field_simp
  ring

private theorem signed_bit (a b : Bit) :
    (if a = b then (1 : ℝ) else 0) = (1 + bitSign b * bitSign a) / 2 := by
  rw [← bit_sign_prod]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

private theorem pair_indicator (w : Word 2) (m : ℕ) :
    (if block digits 2 m = w then (1 : ℝ) else 0) =
      (1 + bitSign (w 0) * raceSign m + bitSign (w 1) * raceSign (m + 1) +
        pairSign w * (raceSign m * raceSign (m + 1))) / 4 := by
  have h : block digits 2 m = w ↔ digits m = w 0 ∧ digits (m + 1) = w 1 := by
    refine ⟨fun he ↦ ⟨congrFun he 0, congrFun he 1⟩, fun he ↦ ?_⟩
    funext i
    fin_cases i
    · exact he.1
    · exact he.2
  have he : (if block digits 2 m = w then (1 : ℝ) else 0) =
      (if digits m = w 0 then (1 : ℝ) else 0) * (if digits (m+1) = w 1 then 1 else 0) := by
    by_cases ha : digits m = w 0 <;> by_cases hb : digits (m+1) = w 1 <;> simp [h, ha, hb]
  rw [he, signed_bit, signed_bit]
  unfold digits pairSign
  rw [bit_sign_digit, bit_sign_digit, bit_sign_prod]
  ring

/-- The mean product at consecutive starts includes the successor
just beyond the sample cutoff. -/
noncomputable def adjacentMean (N : ℕ) : ℝ :=
  (∑ m ∈ range N, raceSign m * raceSign (m + 1)) / N

private theorem frequency_formula (w : Word 2) (N : ℕ) (hn : 0 < N) :
    (count digits w N : ℝ) / N =
      (1 + bitSign (w 0) * ((∑ m ∈ range N, raceSign m) / N) +
        bitSign (w 1) * ((∑ m ∈ range N, raceSign (m + 1)) / N) +
        pairSign w * adjacentMean N) / 4 := by
  have he : (count digits w N : ℝ) =
      ∑ m ∈ range N, if block digits 2 m = w then (1 : ℝ) else 0 := by simp [count]
  rw [he, adjacentMean]
  simp_rw [pair_indicator, ← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  field_simp

theorem pairUniform_iff_adjacentMean : pairUniform ↔ Tendsto adjacentMean atTop (𝓝 0) := by
  constructor
  · intro hp
    let w : Word 2 := fun _ ↦ 0
    have ht := ((((hp w).const_mul 4).sub_const 1).sub sign_mean).sub shifted_mean
    norm_num at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    change 4 * ((count digits w N : ℝ) / N) - 1 - _ - _ = _
    rw [frequency_formula w N hn]
    simp [w, bitSign, pairSign]
    ring
  intro ht w
  have h := ((((sign_mean.const_mul (bitSign (w 0))).const_add 1).add
    (shifted_mean.const_mul (bitSign (w 1)))).add (ht.const_mul (pairSign w))).div_const 4
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (frequency_formula w N hn).symm

theorem smoothRaceLaw_proof : smoothRaceLaw := by
  refine ⟨smooth_pair_zero, fun h ↦ pairUniform_iff_adjacentMean.mpr ?_⟩
  have ht := smoothTransfer_proof 0 pairSign (by intro w; unfold pairSign; split <;> norm_num) h
  have he (m : ℕ) : pairSign (block (fun i ↦ (rokickiDigit i : Bit)) 2 m) =
      raceSign m * raceSign (m + 1) := pair_prod rfl rfl
  simp only [he] at ht
  exact ht

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.pairUniform_iff_adjacentMean
#print axioms RokickiConstant.MarkedMoments.smoothRaceLaw_proof
