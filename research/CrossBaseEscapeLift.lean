/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeOrbitTargets
import research.CrossBaseEscape

/-! # From real sparse differences to the integer division recurrences -/

namespace RokickiConstant.CrossBase.Escape

/-- The signed difference from the sparse phase. -/
noncomputable def diff (w : ℕ → ℕ) (a : ℕ) (s : ℤ) (i : ℕ) : ℝ :=
  s * (expansionTail 4 w i - expansionTail 4 (phase a) i)

/-- Signed digit at a shift. -/
def delta (w : ℕ → ℕ) (a : ℕ) (s : ℤ) (i : ℕ) : ℤ :=
  s * ((w i : ℤ) - phase a i)

/-- A borrow records a negative signed tail. -/
noncomputable def borrow (w : ℕ → ℕ) (a : ℕ) (s : ℤ) (i : ℕ) : ℤ :=
  if diff w a s i < 0 then 1 else 0

theorem phase_bit (a i : ℕ) : phase a i ≤ 1 := by unfold phase; omega

theorem diff_step {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) (a : ℕ) (s : ℤ) (i : ℕ) :
    diff w a s (i + 1) = 4 * diff w a s i - delta w a s i := by
  unfold diff delta
  rw [expansionTail_succ (by decide)
    (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)),
    expansionTail_succ (by decide) (fun j ↦ (phase_bit a j).trans_lt (by decide : 1 < 4))]
  push_cast
  ring

private theorem diff_bounds {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) (a : ℕ) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (i : ℕ) (hn : diff w a s i ≠ 0) :
    0 < diff w a s i + borrow w a s i ∧ diff w a s i + borrow w a s i < 1 ∧
    0 < 2 * diff w a s i + borrow w a s i ∧ 2 * diff w a s i + borrow w a s i < 1 := by
  have h₁ := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw i
  have h₂ := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) (phase_bit a) i
  norm_num at h₁ h₂
  have hb : diff w a s i ∈ Set.Icc (-(1 / 3)) (1 / 3) := by
    rcases hs with rfl | rfl <;> norm_num [diff] <;> constructor <;>
      linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  unfold borrow
  rcases lt_or_gt_of_ne hn with h | h <;> split <;> push_cast <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hb.1, hb.2]

/-- A strict integer bracket for three times each of the two binary tails.
These brackets detect comparison with either alternating word. -/
def Brackets (u : ℕ → ℕ) (K L : ℕ → ℤ) : Prop :=
  ∀ i, 3 * binaryTail u (2 * i) ∈ Set.Ioo (K i : ℝ) (K i + 1) ∧
    3 * binaryTail u (2 * i + 1) ∈ Set.Ioo (L i : ℝ) (L i + 1)

private theorem in_range {u : ℕ → ℕ} (hu : ∀ i, u i ≤ 1) (n : ℕ) {k : ℤ}
    (h : 3 * binaryTail u n ∈ Set.Ioo (k : ℝ) (k + 1)) : k ∈ Set.Icc (0 : ℤ) 2 := by
  have hz := binaryTail_mem_Icc hu n
  have h₀ : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [h.2, hz.1])
  have h₁ : k < 3 := by exact_mod_cast (show (k : ℝ) < 3 by linarith [h.1, hz.2])
  constructor <;> omega

/-- Every actual lift of a nonvanishing signed sparse difference satisfies the
division recurrences and has strict brackets for all its binary tails. -/
theorem division_of_lift {w u : ℕ → ℕ} {a : ℕ} {s : ℤ}
    (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hn : ∀ i, diff w a s i ≠ 0)
    (he : IntCongr (3 * binaryTail u 0) (diff w a s 0)) :
    ∃ K L, Division (delta w a s) (borrow w a s) K L (fun i ↦ u i) ∧ Brackets u K L := by
  have hx (i : ℕ) : IntCongr (3 * binaryTail u (2 * i)) (diff w a s i) := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨4 * k - 6 * (u (2 * i) : ℤ) - 3 * u (2 * i + 1) + delta w a s i, ?_⟩
      rw [Nat.mul_succ, show 2 * i + 2 = 2 * i + 1 + 1 by omega,
        binaryTail_succ hu, binaryTail_succ hu, diff_step hw]
      push_cast
      linarith
  have hj (i : ℕ) : ∃ k : ℤ, 3 * binaryTail u (2 * i) = k +
      (diff w a s i + borrow w a s i) := by
    obtain ⟨n, h⟩ := hx i
    exact ⟨n - borrow w a s i, by push_cast; linarith⟩
  choose K hK using hj
  let L (i : ℕ) : ℤ := 2 * K i + borrow w a s i - 3 * u (2 * i)
  have hL (i : ℕ) : 3 * binaryTail u (2 * i + 1) =
      L i + (2 * diff w a s i + borrow w a s i) := by
    rw [binaryTail_succ hu]
    dsimp [L]
    push_cast
    linarith [hK i]
  have hb : Brackets u K L := by
    intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := diff_bounds hw a hs i (hn i)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hK i, hL i]
  refine ⟨K, L, ⟨fun i ↦ in_range hu _ (hb i).1, fun i ↦ in_range hu _ (hb i).2,
    fun i ↦ ?_, fun i ↦ ?_⟩, hb⟩
  · dsimp [L]
    ring
  · have hk := hK (i + 1)
    rw [Nat.mul_succ, show 2 * i + 2 = 2 * i + 1 + 1 by omega, binaryTail_succ hu,
      diff_step hw] at hk
    apply Int.cast_inj (α := ℝ) |>.mp
    push_cast
    linarith [hL i]

end RokickiConstant.CrossBase.Escape

#print axioms RokickiConstant.CrossBase.Escape.division_of_lift
