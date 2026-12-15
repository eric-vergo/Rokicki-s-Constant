/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnPeriod

/-! # Transferring a paired period across a signed edge -/

namespace RokickiConstant.CrossBase.Column

variable {w u v : ℕ → ℕ} {L P : ℕ} {s : ℤ}

/-- Paired difference digits. -/
def pair (w u : ℕ → ℕ) (P i : ℕ) : ℤ :=
  (w i : ℤ) - u i + (w (i + P) - (u (i + P) : ℤ))

private theorem binary_grid (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (ht : Function.Periodic (pair w u P) L) :
    ∃ z : ℤ, (2 ^ P + 1) * (2 ^ L - 1) * (binaryTail w 0 - binaryTail u 0) = z := by
  let x i := binaryTail w i - binaryTail u i
  have he : x L + x (L + P) = x 0 + x P := by
    dsimp [x, binaryTail]
    have hs (i : ℕ) := (summable_binaryTail hw i).sub (summable_binaryTail hu i)
    rw [← (summable_binaryTail hw L).tsum_sub (summable_binaryTail hu L),
      ← (summable_binaryTail hw (L + P)).tsum_sub (summable_binaryTail hu (L + P)),
      ← (summable_binaryTail hw 0).tsum_sub (summable_binaryTail hu 0),
      ← (summable_binaryTail hw P).tsum_sub (summable_binaryTail hu P),
      ← (hs L).tsum_add (hs (L + P)), ← (hs 0).tsum_add (hs P)]
    apply tsum_congr
    intro i
    rw [add_comm L i, add_comm (L + P) i, ← add_assoc i L P, zero_add, add_comm P i,
      ← sub_div, ← sub_div, ← sub_div, ← sub_div, ← add_div, ← add_div]
    congr 1
    have := ht i
    unfold pair at this
    exact_mod_cast this
  have sh (k : ℕ) : ∃ z : ℤ, (2 : ℝ) ^ k * x 0 - x k = z := by
    have h₁ := two_pow_mul_tsum_sub_binaryTail hw k
    have h₂ := two_pow_mul_tsum_sub_binaryTail hu k
    rw [← binaryTail_zero] at h₁ h₂
    refine ⟨(∑ i ∈ Finset.range k, (w i : ℤ) * 2 ^ (k - 1 - i)) -
      ∑ i ∈ Finset.range k, (u i : ℤ) * 2 ^ (k - 1 - i), ?_⟩
    dsimp [x]
    push_cast at h₁ h₂ ⊢
    linarith
  obtain ⟨a, ha⟩ := sh P
  obtain ⟨b, hb⟩ := sh L
  obtain ⟨c, hc⟩ := sh (L + P)
  rw [pow_add] at hc
  refine ⟨b + c - a, ?_⟩
  change (2 ^ P + 1) * (2 ^ L - 1) * x 0 = _
  push_cast
  linear_combination hb + hc - ha + he

theorem pair_next (hv : ∀ i, v i ≤ 1) (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (hs : s = 1 ∨ s = -1) (hp : Function.Periodic (fun i ↦ (w i : ℤ) - u i) (2 * P))
    (h : Split L (2 * P) w) (ht : Function.Periodic (pair v w (2 * P)) L)
    (he : ∃ a : ℤ, 3 * (binaryTail v 0 - binaryTail w 0) -
      s * (expansionTail 4 w 0 - expansionTail 4 u 0) = a) :
    Function.Periodic (pair w u P) L := by
  apply sparse_period hw hu (compatible hw hu hp h)
  obtain ⟨a, ha⟩ := he
  obtain ⟨z, hz⟩ := binary_grid hv hw ht
  rw [pow_mul] at hz
  norm_num at hz
  refine ⟨s * (2 ^ L + 1) * (3 * z - (4 ^ P + 1) * (2 ^ L - 1) * a), ?_⟩
  have hp : (4 : ℝ) ^ L = (2 ^ L) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hp]
  rcases hs with rfl | rfl
  · push_cast at ha ⊢
    linear_combination (2 ^ L + 1) * (3 * hz - (4 ^ P + 1) * (2 ^ L - 1) * ha)
  · push_cast at ha ⊢
    linear_combination -(2 ^ L + 1) * (3 * hz - (4 ^ P + 1) * (2 ^ L - 1) * ha)

end RokickiConstant.CrossBase.Column

#print axioms RokickiConstant.CrossBase.Column.pair_next
