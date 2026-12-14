/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCarrier

/-! # Covering the sparse carrier by its deletion patterns -/

open MeasureTheory Finset Metric
namespace RokickiConstant.EvenSquares

/-- List at most {lit}`2Km` omitted indices from the first {lit}`4m²` positions,
using the first position outside the block as padding. -/
abbrev Pattern (K m : ℕ) := Fin (2 * K * m) → Fin ((2 * m) ^ 2 + 1)

def patch (K m : ℕ) (c : Pattern K m) : Set ℝ :=
  readStream '' {ω | ω ∈ boundedCharge K ∧
    ∀ i < (2 * m) ^ 2, (¬ keep ω i ↔ ∃ j, (c j).val = i)}

open Classical in
private theorem deleted_sq {K : ℕ} {ω : Stream} (h : ω ∈ boundedCharge K) (m : ℕ) :
    #{i ∈ range ((2 * m) ^ 2) | ¬ keep ω i} ≤ 2 * K * m := by
  have he := deleted_le h ((2 * m) ^ 2)
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity)] at he
  have ht : #{i ∈ range ((2 * m) ^ 2) | ¬ keep ω i} ≤ K * (2 * m) := by exact_mod_cast he
  convert ht using 1
  ring

theorem patch_cover (K m : ℕ) : readStream '' boundedCharge K ⊆ ⋃ c, patch K m c := by
  classical
  rintro _ ⟨ω, h, rfl⟩
  let n := (2 * m) ^ 2
  let D := (range n).filter fun i ↦ ¬ keep ω i
  let e : D ≃ Fin D.card := Fintype.equivFinOfCardEq (by simp)
  let c : Pattern K m := fun j ↦ if hj : j.val < D.card then
    ⟨(e.symm ⟨j.val, hj⟩).val,
      Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp (e.symm ⟨j.val, hj⟩).property).1)⟩
    else ⟨n, Nat.lt_succ_self _⟩
  refine Set.mem_iUnion.mpr ⟨c, ω, ⟨h, ?_⟩, rfl⟩
  intro i hi
  constructor
  · intro hd
    let u : D := ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hd⟩⟩
    refine ⟨⟨(e u).val, (e u).isLt.trans_le (deleted_sq h m)⟩, ?_⟩
    simp only [c, dif_pos (e u).isLt, Fin.eta, Equiv.symm_apply_apply, u]
  · rintro ⟨j, rfl⟩
    by_cases hj : j.val < D.card
    · simp only [c, dif_pos hj]
      exact (mem_filter.mp (e.symm ⟨j.val, hj⟩).property).2
    · simp only [c, dif_neg hj] at hi
      exact (lt_irrefl n hi).elim

private theorem keep_index {ω τ : Stream} (h : (Set.ofPred (keep ω)).Infinite)
    {n i : ℕ} (he : ∀ j < n, keep ω j ↔ keep τ j) (hi : Nat.nth (keep ω) i < n) :
    Nat.nth (keep τ) i = Nat.nth (keep ω) i := by
  classical
  let q := Nat.nth (keep ω) i
  have hc : Nat.count (keep τ) q = Nat.count (keep ω) q := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact filter_congr fun r hr ↦ (he r ((mem_range.mp hr).trans hi)).symm
  have hs := Nat.nth_count ((he _ hi).mp (Nat.nth_mem_of_infinite h i))
  rw [hc, Nat.count_nth_of_infinite h] at hs
  exact hs

theorem patch_diam {K m : ℕ} (hm : K ≤ m) (c : Pattern K m) :
    ediam (patch K m c) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m ^ 2)) := by
  classical
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨τ, ⟨_, ht⟩, rfl⟩ _ ⟨ω, ⟨hw, he⟩, rfl⟩
  have hg : ∀ j < (2 * m) ^ 2, keep ω j ↔ keep τ j :=
    fun j hj ↦ not_iff_not.mp ((he j hj).trans (ht j hj).symm)
  have hn : m ^ 2 ≤ Nat.count (keep ω) ((2 * m) ^ 2) := by
    rw [Nat.count_eq_card_filter_range]
    have hc := card_filter_add_card_filter_not (s := range ((2 * m) ^ 2)) (p := keep ω)
    rw [card_range] at hc
    nlinarith [deleted_sq hw m, Nat.mul_le_mul_right m hm]
  let k := m ^ 2
  let d (σ : Stream) := Real.rokickiDigit ∘ Nat.nth (keep σ)
  have hd (σ : Stream) (i : ℕ) : d σ i ≤ 1 := Real.rokickiDigit_le_one _
  have hp (σ : Stream) := two_pow_mul_tsum_sub_binaryTail (hd σ) k
  have hs : (2 : ℝ) ^ k * readStream τ - binaryTail (d τ) k =
      2 ^ k * readStream ω - binaryTail (d ω) k := by
    unfold readStream
    rw [binaryTail_zero, binaryTail_zero, hp τ, hp ω]
    refine sum_congr rfl fun i hi ↦ ?_
    have hu := Nat.nth_lt_of_lt_count ((mem_range.mp hi).trans_le hn)
    simp [d, keep_index (bounded_infinite hw) hg hu]
  rw [Real.dist_eq, inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), ← abs_mul, abs_le]
  obtain ⟨ht₁, ht₂⟩ := binaryTail_mem_Icc (hd τ) k
  obtain ⟨hw₁, hw₂⟩ := binaryTail_mem_Icc (hd ω) k
  constructor <;> linarith

end RokickiConstant.EvenSquares
