/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthSource

/-! # The real-tail bridge from a sparse congruence to the two fractional digits -/

namespace RokickiConstant.CrossBase.Eighth

noncomputable def fraction (w v : ℕ → ℕ) (s : ℤ) (i : ℕ) : ℝ :=
  s * (expansionTail 4 v i - expansionTail 4 w i) +
    (flip (decide (s = -1)) (lower w v i)).toNat

variable {w v : ℕ → ℕ} {b : ℕ → Bool} {s : ℤ}

theorem Sparse.bounds (h : Sparse w v b) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    fraction w v s i ∈ Set.Ioo 0 1 ∧
    2 * fraction w v s i - (flip (decide (s = -1)) (lower w v i)).toNat ∈ Set.Ioo 0 1 := by
  have ha := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) h.hw i
  have hb := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) h.hv i
  norm_num at ha hb
  rcases h.sign i with ⟨hr, ht⟩ | ⟨hr, ht⟩ <;> rcases hs with rfl | rfl <;>
    norm_num [fraction, flip, hr, Set.mem_Ioo] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem Sparse.step (h : Sparse w v b) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    fraction w v s (i + 1) = 4 * fraction w v s i -
      2 * ((flip (decide (s = -1)) (lower w v i)).toNat : ℝ) -
      (flip (decide (s = -1)) (b i)).toNat := by
  have hd := h.digits i
  unfold fraction
  rw [expansionTail_succ (by decide) (fun j ↦ (h.hv j).trans_lt (by decide : 1 < 4)),
    expansionTail_succ (by decide) (fun j ↦ (h.hw j).trans_lt (by decide : 1 < 4))]
  rcases hs with rfl | rfl
  · norm_num [flip]
    linarith
  · have hc (x : Bool) : ((!x).toNat : ℝ) = 1 - x.toNat := by cases x <;> simp
    norm_num [flip, hc]
    linarith

theorem Sparse.parts {U : ℕ → ℝ} (h : Sparse w v b) (hs : s = 1 ∨ s = -1)
    (g : Orbit U) (he : IntCongr (3 * U 0) (s * (expansionTail 4 v 0 - expansionTail 4 w 0)))
    (i : ℕ) :
    part (U (2 * i + 1)) = 2 * part (U (2 * i)) -
      (flip (decide (s = -1)) (lower w v i)).toNat ∧
    part (U (2 * (i + 1))) = 2 * part (U (2 * i + 1)) -
      (flip (decide (s = -1)) (b i)).toNat := by
  have all (j : ℕ) : part (U (2 * j)) = fraction w v s j := by
    induction j with
    | zero =>
      obtain ⟨z, hz⟩ := he
      refine part_unique (g.unit 0) (h.bounds hs 0).1
        ⟨z - (flip (decide (s = -1)) (lower w v 0)).toNat, ?_⟩
      unfold fraction
      push_cast
      linarith
    | succ j ih =>
      obtain ⟨m, hm⟩ := g.shift (2 * j)
      obtain ⟨n, hn⟩ := g.shift (2 * j + 1)
      refine part_unique (g.unit _) (h.bounds hs (j + 1)).1
        ⟨4 * (rem (U (2 * j)) : ℤ) - 6 * m - 3 * n +
          2 * (flip (decide (s = -1)) (lower w v j)).toNat +
          (flip (decide (s = -1)) (b j)).toNat, ?_⟩
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, h.step hs]
      unfold part at ih
      push_cast
      linarith
  have odd : part (U (2 * i + 1)) = 2 * fraction w v s i -
      (flip (decide (s = -1)) (lower w v i)).toNat := by
    obtain ⟨m, hm⟩ := g.shift (2 * i)
    refine part_unique (g.unit _) (h.bounds hs i).2
      ⟨2 * (rem (U (2 * i)) : ℤ) - 3 * m + (flip (decide (s = -1)) (lower w v i)).toNat, ?_⟩
    have hh := all i
    unfold part at hh
    push_cast
    linarith
  rw [all, all, odd, h.step hs]
  exact ⟨rfl, by ring⟩

end RokickiConstant.CrossBase.Eighth
