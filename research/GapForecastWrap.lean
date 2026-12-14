/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapForecastWrapTargets

/-! # Assignments of bounded multiplicity are paid for by whole residue wraps -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem extendedCost_gt (b i L k : ℕ) :
    b * ((blockNumerator (i+L) k : ℝ) / 2^k) < extendedCost b i L k := by
  unfold extendedCost
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (lt_add_of_pos_left _ (residue_bounds _ _ _).1) (by positivity)

theorem extendedCost_cases (b i L k : ℕ) :
    extendedCost b i L k = carryResidue b i L ∨
      (2:ℝ)^L ≤ extendedCost b i L k - carryResidue b i L := by
  let z : ℤ := (↑(b * blockNumerator i (L+k) / 2^(L+k) : ℕ)) -
    ↑(b * blockNumerator i L / 2^L : ℕ)
  have he : extendedCost b i L k - carryResidue b i L = (2:ℝ)^L * z := by
    unfold extendedCost z
    rw [sub_eq_iff_eq_add, div_eq_iff (by positivity), Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
    have h := residue_identity b i (L+k)
    rw [pow_add, ← Nat.add_assoc] at h
    linear_combination (2:ℝ)^k * residue_identity b i L - h +
      (b:ℝ) * blockNumerator_add_gapTail (i+L) k
  rcases lt_trichotomy z 0 with h|h|h
  · have hn : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have hp := extendedCost_gt b i L k
    linarith [(residue_bounds b i L).2,
      mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2:ℝ)^L),
      show 0 ≤ b * ((blockNumerator (i+L) k : ℝ) / 2^k) by positivity]
  · left
    rw [h, Int.cast_zero, mul_zero] at he
    exact sub_eq_zero.mp he
  · right
    rw [he]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ z by omega))

theorem forecastWrapLaw_proof : forecastWrapLaw := by
  intro b N L K k hK c hc f hf
  obtain ⟨hm,hs,hf⟩ := hf
  let w (i : ℕ) := extendedCost b i L k - carryResidue b i L
  have hw (i) : 0 ≤ w i := by
    unfold w
    rcases extendedCost_cases b i L k with h|h
    · exact sub_nonneg.mpr h.ge
    · exact (by positivity : 0 ≤ (2:ℝ)^L).trans h
  have hsum : ∑ i ∈ Ico N (2*N), w (f i) ≤ K * ∑ i ∈ Ico N (2*N), w i := by
    rw [← sum_fiberwise_of_maps_to hm, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    calc
      _ = ∑ _i ∈ (Ico N (2*N)).filter (f · = j), w j := by
        exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf j hj)) (hw _)
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ) by positivity)
  let v (i : ℕ) := min ((blockNumerator (i+L) k : ℝ) / 2^k) c
  have hpoint (i) (hi : i ∈ Ico N (2*N)) :
      K * (b * v (f i) - (carryResidue b i L : ℝ)) ≤ w (f i) := by
    have hr : carryResidue b i L = carryResidue b (f i) L := by
      unfold carryResidue
      rw [← Nat.mul_mod_mod, show blockNumerator i L % 2^L = _ from hs i hi,
        signature, Nat.mul_mod_mod]
    rw [hr]
    rcases extendedCost_cases b (f i) L k with h|h
    · have ht := extendedCost_gt b (f i) L k
      rw [h] at ht
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity : 0 ≤ (b:ℝ))).trans
          ht.le))).trans (hw _)
    · have ht := mul_le_mul_of_nonneg_left (show v (f i) ≤ c from min_le_right _ _)
        (by positivity : 0 ≤ K * (b:ℝ))
      unfold w
      linarith [mul_pos (show 0 < (K:ℝ) by positivity) (residue_bounds b (f i) L).1]
  have h := (sum_le_sum hpoint).trans hsum
  unfold w at h
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_sub_distrib] at h
  change (K:ℝ) * (b * ∑ i ∈ Ico N (2*N), v (f i)) ≤ _
  linarith

theorem extendedCost_le_terminal {q : ℚ} (hq : (q : ℝ) = primeSeries) (i L k : ℕ) :
    extendedCost q.den i L k ≤ q.den * gapTail (i+L) := by
  unfold extendedCost
  rw [div_le_iff₀ (by positivity)]
  have h := residue_le_terminal hq i (L+k)
  rw [← Nat.add_assoc] at h
  linarith [congrArg (fun x ↦ (q.den:ℝ)*x) (blockNumerator_add_gapTail (i+L) k)]

theorem forecastCutoffLaw_proof : forecastCutoffLaw := by
  intro q hq N L K k hK c f hf hs
  by_contra! hc
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have hu := forecastWrapLaw_proof q.den N L K k hK c hc f hf
  apply (not_lt_of_ge hu)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hs hp)
  rw [← sum_terminal, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  exact extendedCost_le_terminal hq i L k

end RokickiConstant.GapCarry
