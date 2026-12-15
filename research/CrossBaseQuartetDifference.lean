/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseQuartetWeights

/-! # Applying the weighted quartet to two predecessors -/

namespace RokickiConstant.CrossBase.Quartet

variable {w u : ℕ → ℕ} {N M : ℕ} {s : ℤ}

private theorem binary_grid (hw : ∀ i, w i ≤ 1)
    (h : ∀ j, w j + w (j + N) + w (j + M) + w (j + M + N) = 3) :
    ∃ a : ℤ, (2 ^ N + 1) * (2 ^ M + 1) * binaryTail w 0 = a := by
  let f (k : ℕ) := ∑ i ∈ Finset.range k, (w i : ℤ) * 2 ^ (k - 1 - i)
  have shift (k : ℕ) : (2 : ℝ) ^ k * binaryTail w 0 - binaryTail w k = f k := by
    have h := two_pow_mul_tsum_sub_binaryTail hw k
    rw [← binaryTail_zero] at h
    simpa [f] using h
  have hmn := shift (M + N)
  rw [pow_add] at hmn
  refine ⟨3 + f N + f M + f (M + N), ?_⟩
  push_cast
  linear_combination binary_sum hw h + shift N + shift M + hmn

private theorem difference_grid (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (hs : s = 1 ∨ s = -1) (he : ∃ a : ℤ, 3 * binaryTail w 0 +
      s * (expansionTail 4 w 0 - expansionTail 4 u 0) = a)
    (hu' : ∀ i, u i ≤ w i)
    (h : ∀ j, w j + w (j + N) + w (j + M) + w (j + M + N) = 3) :
    ∃ a : ℤ, (2 ^ N + 1) * (2 ^ M + 1) * expansionTail 4 (fun i ↦ w i - u i) 0 = a := by
  have hd : expansionTail 4 (fun i ↦ w i - u i) 0 = expansionTail 4 w 0 -
      expansionTail 4 u 0 := by
    have ht {v : ℕ → ℕ} (hv : ∀ i, v i ≤ 1) := summable_expansionTail (by decide : 2 ≤ 4)
      (fun i ↦ (hv i).trans_lt (by decide : 1 < 4)) 0
    unfold expansionTail
    rw [← (ht hw).tsum_sub (ht hu)]
    apply tsum_congr
    intro i
    rw [Nat.cast_sub (hu' _), sub_div]
  obtain ⟨z, hz⟩ := binary_grid hw h
  obtain ⟨a, ha⟩ := he
  refine ⟨s * ((2 ^ N + 1) * (2 ^ M + 1) * a - 3 * z), ?_⟩
  rw [hd]
  rcases hs with rfl | rfl
  · push_cast at ha ⊢
    linear_combination (2 ^ N + 1) * (2 ^ M + 1) * ha - 3 * hz
  · push_cast at ha ⊢
    linear_combination -(2 ^ N + 1) * (2 ^ M + 1) * ha + 3 * hz

set_option maxHeartbeats 500000 in
/-- The first two predecessors agree in all digits unless the larger
exponent is twice an odd number. -/
theorem equal (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1) (hN : 0 < N) (h₄ : 4 * M ∣ N ∨ Even M)
    (hn : 2 ∣ N) (hs : s = 1 ∨ s = -1)
    (hp : Function.Periodic (fun i ↦ (w i : ℤ) - u i) N)
    (he : ∃ a : ℤ, 3 * binaryTail w 0 + s * (expansionTail 4 w 0 - expansionTail 4 u 0) = a)
    (h : ∀ j, w j + w (j + N) + w (j + M) + w (j + M + N) = 3) :
    w = u := by
  let b (i : ℕ) := w i - u i
  have hb (i : ℕ) : b i ≤ 1 := (Nat.sub_le _ _).trans (hw i)
  have hp' : Function.Periodic b N := by
    intro i
    have := hp i
    dsimp [b] at *
    omega
  have hu' (i : ℕ) : u i ≤ w i := by
    have hh := hp i
    dsimp only at hh
    have := h i
    have := hw (i + M)
    have := hw (i + M + N)
    have := hu i
    have := hu (i + N)
    omega
  have hgap (i : ℕ) : b i + b (i + M) ≤ 1 := by
    have hi := hp' i
    have hj := hp' (i + M)
    dsimp [b] at hi hj ⊢
    have := h i
    omega
  have hg := difference_grid hw hu hs he hu' h
  obtain ⟨n, rfl⟩ := hn
  rw [pow_mul] at hg
  norm_num at hg
  have hz : ∀ i, b i = 0 := by
    rcases Nat.even_or_odd M with he | ho
    · obtain ⟨m, rfl⟩ := he
      apply zero_of_gap (n := n) (m := m) hb hN hp' hgap (q := 1) (.inl rfl) (by omega)
      rw [← two_mul, pow_mul] at hg
      norm_num at hg ⊢
      exact hg
    · have hd := h₄.resolve_right (Nat.not_even_iff_odd.mpr ho)
      obtain ⟨m, hm⟩ := ho
      apply zero_of_gap (n := n) (m := m) hb hN hp' hgap (q := 2) (.inr rfl)
      · intro _
        obtain ⟨k, hk⟩ := hd
        exact ⟨k, by nlinarith⟩
      · rw [hm, pow_succ', pow_mul] at hg
        norm_num at hg ⊢
        exact hg
  funext i
  have := hz i
  dsimp only [b] at this
  have := hu' i
  omega

end RokickiConstant.CrossBase.Quartet

#print axioms RokickiConstant.CrossBase.Quartet.equal
