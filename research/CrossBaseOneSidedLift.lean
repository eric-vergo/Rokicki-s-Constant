/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib

/-! # A common one-sided lift for integer translates of nested bounded sets -/

namespace RokickiConstant.CrossBase

/-- Arbitrarily close distinct points of a set on the designated side of a real number. -/
def OneSided (above : Bool) (S : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ y ∈ S, |y - x| < ε ∧ (if above then x < y else y < x)

/-- Boundedness alone suffices to choose a single integer lift at all depths for a
specified side. More than one such lift may exist. -/
def commonOneSidedLift : Prop := ∀ (above : Bool) (T : ℕ → Set ℝ) (a b x : ℝ),
  Antitone T → T 0 ⊆ Set.Icc a b →
  (∀ j, OneSided above {z | ∃ n : ℤ, z - n ∈ T j} x) →
    ∃ n : ℤ, ∀ j, OneSided above (T j) (x - n)

theorem commonOneSidedLift_proof : commonOneSidedLift := by
  classical
  intro above T a b x hnested hbound h
  have H (j : ℕ) := h j (1 / ((j : ℝ) + 1)) (by positivity)
  choose y hy hdist hside using H
  choose f hf using hy
  let K := Set.Icc ⌊x - 1 - b⌋ ⌈x + 1 - a⌉
  have hK (j : ℕ) : f j ∈ K := by
    have hh := hbound (hnested (Nat.zero_le j) (hf j))
    obtain ⟨hl, hu⟩ := abs_lt.mp (hdist j)
    have hunit : 1 / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      linarith [Int.floor_le (x - 1 - b), hh.2]
    · apply (Int.cast_le (R := ℝ)).mp
      linarith [Int.le_ceil (x + 1 - a), hh.1]
  let _ : Finite K := (Set.finite_Icc _ _).to_subtype
  let g (j : ℕ) : K := ⟨f j, hK j⟩
  obtain ⟨n, hfreq⟩ := Finite.exists_infinite_fiber g
  refine ⟨n, fun j ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hset : (g ⁻¹' {n}).Infinite := Set.infinite_coe_iff.mp hfreq
  obtain ⟨i, hi, hi'⟩ := hset.exists_gt (max j N)
  have hij : j ≤ i := le_trans (le_max_left _ _) hi'.le
  have hiN : N ≤ i := le_trans (le_max_right _ _) hi'.le
  have he : f i = n := congrArg Subtype.val (show g i = n from hi)
  have hsmall : 1 / ((i : ℝ) + 1) < ε :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hiN 1)) hN
  refine ⟨y i - n, he ▸ hnested hij (hf i), ?_, ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using (hdist i).trans hsmall
  · cases above <;> simpa using hside i

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.commonOneSidedLift_proof

namespace RokickiConstant.CrossBase

theorem OneSided.mono {p : Bool} {S T : Set ℝ} {x : ℝ} (h : OneSided p S x) (hST : S ⊆ T) :
    OneSided p T x := by
  intro e he
  obtain ⟨y, hy, hdist, hside⟩ := h e he
  exact ⟨y, hST hy, hdist, hside⟩

theorem OneSided.mem_closure {p : Bool} {S : Set ℝ} {x : ℝ} (h : OneSided p S x) :
    x ∈ closure S := by
  apply Metric.mem_closure_iff.mpr
  intro e he
  obtain ⟨y, hy, hd, -⟩ := h e he
  exact ⟨y, hy, by simpa [Real.dist_eq, abs_sub_comm x y] using hd⟩

/-- An affine preimage preserves the approach side for positive slope and reverses it
for negative slope. -/
theorem OneSided.affine_inverse {p : Bool} {T : Set ℝ} {c s x : ℝ} (hs : s ≠ 0)
    (h : OneSided p ((fun y : ℝ ↦ c + s * y) '' T) (c + s * x)) :
    OneSided (if 0 < s then p else !p) T x := by
  intro e he
  obtain ⟨_, ⟨y, hy, rfl⟩, hd, hh⟩ := h (|s| * e) (mul_pos (abs_pos.mpr hs) he)
  refine ⟨y, hy, ?_, ?_⟩
  · rw [show c + s*y - (c + s*x) = s * (y-x) by ring, abs_mul] at hd
    exact lt_of_mul_lt_mul_left hd (abs_nonneg s)
  · rcases lt_or_gt_of_ne hs with hneg | hpos
    · cases p <;> simp_all [hneg.not_gt]
    · cases p <;> simp_all

end RokickiConstant.CrossBase
