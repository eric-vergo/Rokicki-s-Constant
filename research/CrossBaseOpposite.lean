/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOppositeTargets
import research.CrossBaseDescent

/-! # An opposite rotation forces complementary digits -/

namespace RokickiConstant.CrossBase.CoprimeGrid

variable {w v : ℕ → ℕ} {N : ℕ}

/-- A sparse word on the enlarged negation grid has constant paired digit sum.
An interior binary reading rules out the two constant endpoint words. -/
theorem opposite_digits (hw : ∀ i, w i ≤ 1) (hi : binaryTail w 0 ∈ Set.Ioo 0 1)
    (hg : ∃ a : ℤ, 3 * (4 ^ N + 1) * expansionTail 4 w 0 = a) (j : ℕ) :
    w j + w (j + N) = 1 := by
  let z (i : ℕ) := expansionTail 4 w i + expansionTail 4 w (i + N)
  have hz (i : ℕ) : z i ∈ Set.Icc 0 (2 / 3) := by
    have ha := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw i
    have hb := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw (i + N)
    norm_num at ha hb
    dsimp only [z]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hstep (i : ℕ) : z (i + 1) = 4 * z i - ((w i : ℝ) + w (i + N)) := by
    dsimp only [z]
    rw [add_right_comm i 1 N,
      expansionTail_succ (by decide) (fun i ↦ (hw i).trans_lt (by decide : 1 < 4)),
      expansionTail_succ (by decide) (fun i ↦ (hw i).trans_lt (by decide : 1 < 4))]
    push_cast
    ring
  obtain ⟨a, ha⟩ := hg
  let m : ℤ := a - 3 * ∑ i ∈ Finset.range N, (w i : ℤ) * 4 ^ (N - 1 - i)
  have hm : 3 * z 0 = m := by
    have h := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4)
      (fun i ↦ (hw i).trans_lt (by decide : 1 < 4)) N
    rw [← expansionTail_zero] at h
    dsimp only [m, z]
    rw [zero_add]
    push_cast at h ⊢
    linarith
  have he (i : ℕ) : z i = z 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let n : ℤ := m - (w i + w (i + N) : ℤ)
      have hd : z (i + 1) - z 0 = n := by
        rw [hstep, ih]
        dsimp [n]
        push_cast
        linarith
      have hn : -1 < n := by
        exact_mod_cast (show (-1 : ℝ) < n by linarith [(hz (i + 1)).1, (hz 0).2])
      have hn' : n < 1 := by
        exact_mod_cast (show (n : ℝ) < 1 by linarith [(hz (i + 1)).2, (hz 0).1])
      rw [show n = 0 by omega, Int.cast_zero] at hd
      exact sub_eq_zero.mp hd
  have hpair (i : ℕ) : (w i : ℤ) + w (i + N) = m := by
    have h := hstep i
    rw [he i, he (i + 1)] at h
    exact_mod_cast (show (w i : ℝ) + w (i + N) = m by linarith)
  have h₀ : m ≠ 0 := by
    intro h
    apply hi.1.ne'
    exact (binaryTail_eq_zero_iff hw).mpr (fun i ↦ by rw [zero_add]; have := hpair i; omega)
  have h₂ : m ≠ 2 := by
    intro h
    apply hi.2.ne
    exact (binaryTail_eq_one_iff hw).mpr (fun i ↦ by
      rw [zero_add]
      have := hpair i
      have hwi := hw i
      have := hw (i + N)
      omega)
  have := hpair j
  have := hw j
  have := hw (j + N)
  omega

theorem eq_of_opposite (hw : ∀ i, w i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hi : binaryTail w 0 ∈ Set.Ioo 0 1)
    (hg : ∃ a : ℤ, 3 * (4 ^ N + 1) * expansionTail 4 w 0 = a)
    (hp : Function.Periodic (fun j ↦ (v j : ℤ) - w j) N) : v = w := by
  funext j
  have h := hp j
  dsimp only at h
  have := opposite_digits hw hi hg j
  have := hv j
  have := hv (j + N)
  omega

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.opposite_digits
