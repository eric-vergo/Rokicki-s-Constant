/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnTransfer

/-! # A mixed odd column forces the first merger -/

namespace RokickiConstant.CrossBase.Column

open CoprimeGrid

variable {x : ℕ → ℕ → ℕ} {s : ℤ} {c : ℝ} {L H j : ℕ}

private theorem merge_one {P : ℕ} (h : Path H s c x) (hL : Odd L) (i : ℕ)
    (hp : Function.Periodic (fun k ↦ (x (i + 1) k : ℤ) - x (i + 2) k) P)
    (hsp : Split L P (x (i + 1))) (hm : Mixed L P (x (i + 1)) j)
    (hy : expansionTail 4 (x (i + 2)) 0 = expansionTail 4 (x (i + 3)) 0) :
    binaryTail (x (i + 1)) 0 = binaryTail (x (i + 2)) 0 := by
  have h₀ := mixed_eq (h.digit _) (h.digit _) hp hm 0
  have h₁ := mixed_eq (h.digit _) (h.digit _) hp hm 1
  simp only [zero_mul, add_zero, one_mul] at h₀ h₁
  have hc := compatible (h.digit _) (h.digit _) hp hsp (j + 1)
  rw [add_right_comm j 1 L] at hc
  refine lastColumnCollision_proof _ _ j L hL (h.digit _) (h.digit _)
    (h.interior _) (h.interior _) ?_ h₀ h₁ hc
  obtain ⟨m, hm'⟩ := h.edge (i + 1)
  obtain ⟨n, hn⟩ := h.edge (i + 2)
  refine ⟨m - n, ?_⟩
  change 3 * binaryTail (x (i + 1)) 0 - (c + s * expansionTail 4 (x (i + 2)) 0) = m at hm'
  change 3 * binaryTail (x (i + 2)) 0 - (c + s * expansionTail 4 (x (i + 3)) 0) = n at hn
  rw [hy] at hm'
  push_cast
  linarith

set_option maxHeartbeats 550000 in
/-- Mixed classes persist through the remaining halvings. At the last
possible split a mixed class is incompatible with a nonzero third. -/
theorem merge (h : Path H s c x) (hH : 0 < H) (hs : s = 1 ∨ s = -1) (hL : Odd L)
    (a i : ℕ) (hP : H = 2 ^ (i + 1) * (2 ^ a * L))
    (hsp : Split L (2 ^ a * L) (x (i + 1))) (hm : Mixed L (2 ^ a * L) (x (i + 1)) j)
    (ht : Function.Periodic (pair (x i) (x (i + 1)) (2 ^ a * L)) L) :
    binaryTail (x (i + 1)) 0 = binaryTail (x (i + 2)) 0 := by
  have g : Path H s c (fun i ↦ x (i + 1)) :=
    ⟨fun i ↦ h.digit _, fun i ↦ h.period _, fun i ↦ h.grid _, fun i ↦ h.unit _,
      fun i ↦ h.interior _, fun i ↦ h.edge _⟩
  induction a generalizing i with
  | zero =>
    obtain ⟨hp, hg⟩ := h.compress_pair g hs (i + 1) _ hP
    apply merge_one h hL i hp hsp hm
    rw [pow_zero, one_mul] at hg
    exact sparse_difference_zero (h.digit _) (h.digit _) hL
      (transfer hs hg (h.edge (i + 1)) (h.edge (i + 2)))
  | succ a ih =>
    have hp := (h.compress_pair g hs (i + 1) _ hP).1
    apply merge_one h hL i hp hsp hm
    obtain ⟨m, hm'⟩ := h.edge (i + 1)
    have he : 2 ^ (a + 1) * L = 2 * (2 ^ a * L) := by rw [pow_succ', mul_assoc]
    rw [he] at hp hsp hm ht hP
    have hd := dvd_mul_left L (2 ^ a)
    have ht' := pair_next (h.digit i) (h.digit _) (h.digit _) hs hp hsp ht (by
      obtain ⟨b, hb⟩ := h.edge i
      exact ⟨b - m, by push_cast; linarith⟩)
    have hP' : H = 2 ^ (i + 1 + 1) * (2 ^ a * L) := by rw [hP, pow_succ _ (i + 1), mul_assoc]
    have heq := ih (i + 1) hP' (split_next (h.digit _) (h.digit _) hd hp hsp ht')
      (mixed_next (h.digit _) (h.digit _) hd hp hm) ht'
    exact sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
      hH (h.digit _) (h.digit _) (h.period _) (h.interior _) heq

end RokickiConstant.CrossBase.Column

#print axioms RokickiConstant.CrossBase.Column.merge
