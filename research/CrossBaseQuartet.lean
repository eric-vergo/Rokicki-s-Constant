/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseQuartetTargets
import research.CrossBaseOppositeGrid

/-! # Sparse readings at four rotations -/

namespace RokickiConstant.CrossBase.Quartet

variable {w : ℕ → ℕ} {P N M : ℕ}

/-- An interior periodic binary stream has each sparse rotation strictly
between the endpoint readings. -/
theorem proper (hw : ∀ i, w i ≤ 1) (hP : 0 < P) (hp : Function.Periodic w P)
    (hz : ¬ ∀ i, w i = 0) (ho : ¬ ∀ i, w i = 1) (j : ℕ) :
    expansionTail 4 w j ∈ Set.Ioo 0 (1 / 3) := by
  have bound (i : ℕ) : expansionTail 4 w i ∈ Set.Icc 0 (1 / 3) := by
    have h := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw i
    norm_num at h
    exact h
  have hit (i : ℕ) : w (j + (i + j * P - j)) = w i := by
    rw [Nat.add_sub_of_le (by have := Nat.le_mul_of_pos_right j hP; omega)]
    simpa using (hp.nat_mul j) i
  have hd (i : ℕ) := (hw i).trans_lt (by decide : 1 < 4)
  constructor
  · refine lt_of_le_of_ne (bound j).1 ?_
    intro h
    exact hz fun i ↦ (hit i).symm.trans
      ((expansionTail_eq_zero_iff (by decide) hd).mp h.symm _)
  · refine lt_of_le_of_ne (bound j).2 ?_
    intro h
    have full (k : ℕ) : expansionTail 4 w (j + k) = 1 / 3 := by
      induction k with
      | zero => exact h
      | succ k ih =>
        have he := expansionTail_succ (by decide) hd (j + k)
        push_cast at he
        have hh : (w (j + k) : ℝ) ≤ 1 := by exact_mod_cast hw _
        rw [← Nat.add_assoc]
        linarith [(bound (j + k + 1)).2]
    apply ho
    intro i
    rw [← hit i]
    generalize i + j * P - j = k
    have h' := full (k + 1)
    rw [← Nat.add_assoc, expansionTail_succ (by decide) hd, full k] at h'
    push_cast at h'
    exact_mod_cast (show (w (j + k) : ℝ) = 1 by linarith)

theorem digit_three {z : ℕ → ℝ} {d : ℕ → ℕ}
    (hz : ∀ i, z i ∈ Set.Ioo 0 2) (h₀ : ∃ a : ℤ, z 0 = a)
    (hs : ∀ i, z (i + 1) = 4 * z i - d i) (j : ℕ) : d j = 3 := by
  have hint (i : ℕ) : ∃ a : ℤ, z i = a := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨4 * a - d i, by rw [hs, ha]; push_cast; rfl⟩
  have hone (i : ℕ) : z i = 1 := by
    obtain ⟨a, ha⟩ := hint i
    have hi := hz i
    rw [ha] at hi
    have h₁ : 0 < a := by exact_mod_cast hi.1
    have h₂ : a < 2 := by exact_mod_cast hi.2
    rw [ha, show a = 1 by omega, Int.cast_one]
  exact_mod_cast (show (d j : ℝ) = 3 by linarith [hs j, hone j, hone (j + 1)])

theorem four_digits (hw : ∀ i, w i ≤ 1) (hP : 0 < P) (hp : Function.Periodic w P)
    (hi : binaryTail w 0 ∈ Set.Ioo 0 1)
    (hg : ∃ a : ℤ, (4 ^ N + 1) * (4 ^ M + 1) * expansionTail 4 w 0 = a) (j : ℕ) :
    w j + w (j + N) + w (j + M) + w (j + M + N) = 3 := by
  have hz := proper hw hP hp (fun h ↦ hi.1.ne' ((binaryTail_eq_zero_iff hw).mpr (fun _ ↦ h _)))
    (fun h ↦ hi.2.ne ((binaryTail_eq_one_iff hw).mpr (fun _ ↦ h _)))
  let y := expansionTail 4 w
  have hd (i : ℕ) := (hw i).trans_lt (by decide : 1 < 4)
  refine digit_three (z := fun i ↦ y i + y (i + N) + y (i + M) + y (i + M + N))
    (d := fun i ↦ w i + w (i + N) + w (i + M) + w (i + M + N)) ?_ ?_ ?_ j
  · intro i
    dsimp [y]
    constructor <;> linarith [(hz i).1, (hz i).2, (hz (i + N)).1, (hz (i + N)).2,
      (hz (i + M)).1, (hz (i + M)).2, (hz (i + M + N)).1, (hz (i + M + N)).2]
  · let f (k : ℕ) := ∑ i ∈ Finset.range k, (w i : ℤ) * 4 ^ (k - 1 - i)
    have shift (k : ℕ) : (4 : ℝ) ^ k * y 0 - y k = f k := by
      have h := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4) hd k
      rw [← expansionTail_zero] at h
      simpa [y, f] using h
    obtain ⟨a, ha⟩ := hg
    refine ⟨a - f N - f M - f (M + N), ?_⟩
    have h := shift (M + N)
    rw [pow_add] at h
    simp only [zero_add, Int.cast_sub]
    change (4 ^ N + 1) * (4 ^ M + 1) * y 0 = a at ha
    linear_combination ha - shift N - shift M - h
  · intro i
    dsimp [y]
    rw [add_right_comm i 1 N, add_right_comm i 1 M, add_right_comm (i + M) 1 N]
    simp only [expansionTail_succ (by decide) hd]
    push_cast
    ring

/-- The same four binary readings sum to three. -/
theorem binary_sum (hw : ∀ i, w i ≤ 1)
    (h : ∀ j, w j + w (j + N) + w (j + M) + w (j + M + N) = 3) :
    binaryTail w 0 + binaryTail w N + binaryTail w M + binaryTail w (M + N) = 3 := by
  have h₁ : binaryTail (fun _ ↦ 1) 0 = 1 :=
    (binaryTail_eq_one_iff (fun _ ↦ le_rfl)).mpr fun _ ↦ rfl
  rw [← mul_one (3 : ℝ), ← h₁]
  unfold binaryTail
  have hs := summable_binaryTail hw
  rw [← (hs 0).tsum_add (hs N), ← ((hs 0).add (hs N)).tsum_add (hs M),
    ← (((hs 0).add (hs N)).add (hs M)).tsum_add (hs (M + N)), ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [zero_add, add_comm N i, add_comm M i, add_comm (M + N) i, ← add_assoc i M N,
    ← add_div, ← add_div, ← add_div]
  rw [show (w i : ℝ) + w (i + N) + w (i + M) + w (i + M + N) = 3 by exact_mod_cast h i]
  push_cast
  ring

end RokickiConstant.CrossBase.Quartet

#print axioms RokickiConstant.CrossBase.Quartet.four_digits
