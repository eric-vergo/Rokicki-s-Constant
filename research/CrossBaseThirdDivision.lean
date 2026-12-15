/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseThirdWrap

/-! # Extracting two interleaved binary digits from a signed difference -/

namespace RokickiConstant.CrossBase.Third

/-- Complement a bit for the negative sign. -/
def orient (s x : ℤ) : ℤ := if s = 1 then x else 1 - x

/-- Fractional part of the signed sparse difference of a pair separated by a third. -/
noncomputable def frac (u v : ℕ → ℕ) (s : ℤ) (i : ℕ) : ℝ :=
  s * (expansionTail 4 v i - expansionTail 4 u i) + orient s (wrap u v i)

/-- Integer part of the tripled binary reading. -/
noncomputable def carry (u : ℕ → ℕ) (i : ℕ) : ℤ := ⌊3 * binaryTail u i⌋

variable {u v : ℕ → ℕ} {s : ℤ}

theorem Pair.frac_bounds (h : Pair u v) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    frac u v s i ∈ Set.Ioo 0 1 ∧
      2 * frac u v s i - orient s (wrap u v i) ∈ Set.Ioo 0 1 := by
  have ha := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) h.hu i
  have hb := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) h.hv i
  norm_num at ha hb
  rcases h.sparse i with ⟨hr, ht⟩ | ⟨hr, ht⟩ <;> rcases hs with rfl | rfl <;>
    norm_num [frac, orient, hr, Set.mem_Ioo] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem Pair.frac_step (h : Pair u v) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    frac u v s (i + 1) = 4 * frac u v s i -
      2 * orient s (wrap u v i) - orient s (bit i) := by
  have hd : (v i : ℝ) - u i = (bit i : ℝ) - 2 * wrap u v i + wrap u v (i + 1) := by
    exact_mod_cast h.digit i
  unfold frac
  rw [expansionTail_succ (by decide) (fun j ↦ (h.hv j).trans_lt (by decide : 1 < 4)),
    expansionTail_succ (by decide) (fun j ↦ (h.hu j).trans_lt (by decide : 1 < 4))]
  rcases hs with rfl | rfl <;> norm_num [orient] <;> linarith

theorem Pair.carry_range (h : Pair u v) (i : ℕ) : 0 ≤ carry u i ∧ carry u i ≤ 2 := by
  unfold carry
  rw [Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  constructor <;> linarith [(h.left i).1, (h.left i).2]

theorem Pair.wrap_iff (h : Pair u v) (i : ℕ) :
    wrap u v i = 1 ↔ 2 - bit i ≤ carry u i := by
  unfold carry
  rw [Int.le_floor]
  push_cast
  have hn := h.third i
  unfold wrap at *
  by_cases hx : binaryTail v i < binaryTail u i <;> norm_num [hx] at hn ⊢ <;>
    linarith [(h.right i).1, (h.right i).2]

private theorem carry_eq {x f : ℝ} {k : ℤ} (hf : f ∈ Set.Ioo 0 1)
    (he : x = k + f) : ⌊x⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor <;> linarith [hf.1, hf.2]

theorem Pair.division (h : Pair u v) (hs : s = 1 ∨ s = -1)
    (he : IntCongr (3 * binaryTail u 0) (s * (expansionTail 4 v 0 - expansionTail 4 u 0)))
    (i : ℕ) :
    carry u (2 * i + 1) = (2 * carry u (2 * i) + orient s (wrap u v i)) % 3 ∧
    carry u (2 * (i + 1)) = (2 * carry u (2 * i + 1) + orient s (bit i)) % 3 := by
  have htrip (j : ℕ) : 3 * binaryTail u (2 * j) = carry u (2 * j) + frac u v s j := by
    induction j with
    | zero =>
      obtain ⟨k, hk⟩ := he
      have hr : 3 * binaryTail u 0 = ((k - orient s (wrap u v 0) : ℤ) : ℝ) +
          frac u v s 0 := by
        unfold frac
        push_cast
        linarith
      rw [Nat.mul_zero, carry, carry_eq (h.frac_bounds hs 0).1 hr]
      exact hr
    | succ j ih =>
      let z : ℤ := 4 * carry u (2 * j) - 6 * u (2 * j) - 3 * u (2 * j + 1) +
        2 * orient s (wrap u v j) + orient s (bit j)
      have hr : 3 * binaryTail u (2 * (j + 1)) = z + frac u v s (j + 1) := by
        rw [Nat.mul_succ, show 2 * j + 2 = 2 * j + 1 + 1 by omega, binaryTail_succ h.hu,
          binaryTail_succ h.hu, h.frac_step hs]
        dsimp [z]
        push_cast
        linarith
      rw [carry, carry_eq (h.frac_bounds hs (j + 1)).1 hr]
      exact hr
  let z : ℤ := 2 * carry u (2 * i) + orient s (wrap u v i) - 3 * u (2 * i)
  have hr : 3 * binaryTail u (2 * i + 1) =
      z + (2 * frac u v s i - orient s (wrap u v i)) := by
    rw [binaryTail_succ h.hu]
    dsimp [z]
    push_cast
    linarith [htrip i]
  have hz : carry u (2 * i + 1) = z := carry_eq (h.frac_bounds hs i).2 hr
  rw [← hz] at hr
  have hn := htrip (i + 1)
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, binaryTail_succ h.hu, h.frac_step hs] at hn
  have hn' : carry u (2 * (i + 1)) =
      2 * carry u (2 * i + 1) + orient s (bit i) - 3 * u (2 * i + 1) := by
    apply Int.cast_inj (α := ℝ) |>.mp
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    push_cast
    linarith
  have := h.carry_range (2 * i + 1)
  have := h.carry_range (2 * (i + 1))
  dsimp [z] at hz
  omega

end RokickiConstant.CrossBase.Third
