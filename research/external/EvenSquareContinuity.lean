/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareStream

/-! # Almost sure continuity with respect to the finite residue observations -/

open MeasureTheory Filter Topology Finset
namespace RokickiConstant.EvenSquares

theorem keep_infinite : ∀ᵐ ω ∂streamLaw, (Set.ofPred (keep ω)).Infinite := by
  have h (N : ℕ) : ∀ᵐ ω ∂streamLaw, ∃ i > N, ω (i + 1) ≠ 0 := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    have ht : Tendsto (fun i ↦ (oddPrime i : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp oddPrime_strictMono.tendsto_atTop).inv_tendsto_atTop
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop N] with i hi
    have he : streamLaw.real {ω | ω (i + 1) = 0} = (oddPrime i : ℝ)⁻¹ := by
      rw [Measure.real, coord_zero, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rfl
    rw [← he]
    exact measureReal_mono fun ω hw ↦ by
      by_contra hn
      exact hw ⟨i, hi, hn⟩
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨i, hi, he⟩ := hω N
  exact ⟨i, Or.inl he, hi⟩

theorem nth_keep_eq {ω τ : Stream} (h : (Set.ofPred (keep ω)).Infinite) {n i : ℕ}
    (he : initial n ω = initial n τ) (hi : Nat.nth (keep ω) i < n) :
    Nat.nth (keep τ) i = Nat.nth (keep ω) i := by
  classical
  let q := Nat.nth (keep ω) i
  have hc : Nat.count (keep τ) q = Nat.count (keep ω) q := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact filter_congr fun r hr ↦ keep_congr he.symm ((mem_range.mp hr).trans hi)
  have hs := Nat.nth_count ((keep_congr he hi).mp (Nat.nth_mem_of_infinite h i))
  rw [hc, Nat.count_nth_of_infinite h] at hs
  exact hs

theorem readStream_close {ω : Stream} (h : (Set.ofPred (keep ω)).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : Stream, initial n ω = initial n τ →
      dist (readStream τ) (readStream ω) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  filter_upwards [eventually_gt_atTop (Nat.nth (keep ω) k)] with n hn τ he
  let d (σ : Stream) := Real.rokickiDigit ∘ Nat.nth (keep σ)
  have hd (σ : Stream) (i : ℕ) : d σ i ≤ 1 := Real.rokickiDigit_le_one _
  have hp (σ : Stream) := two_pow_mul_tsum_sub_binaryTail (hd σ) k
  have hs : (2 : ℝ) ^ k * readStream τ - binaryTail (d τ) k =
      2 ^ k * readStream ω - binaryTail (d ω) k := by
    unfold readStream
    rw [binaryTail_zero, binaryTail_zero, hp τ, hp ω]
    refine sum_congr rfl fun i hi ↦ ?_
    have hu := (Nat.nth_strictMono h (mem_range.mp hi)).trans hn
    simp [d, nth_keep_eq h he hu]
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hk
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (by positivity : (0 : ℝ) < 2 ^ k), ← abs_mul, abs_le]
  obtain ⟨ht₁, ht₂⟩ := binaryTail_mem_Icc (hd τ) k
  obtain ⟨hw₁, hw₂⟩ := binaryTail_mem_Icc (hd ω) k
  constructor <;> linarith

end RokickiConstant.EvenSquares
