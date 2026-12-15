/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthRotation
import research.CrossBaseThirdCollision

/-! # Excluding nonzero coupled collisions of periodic readings -/

namespace RokickiConstant.CrossBase.Eighth

private theorem oriented {w u v : ℕ → ℕ} {P L : ℕ} {s : ℤ}
    (hP : 0 < P) (hL : Odd L) (hs : s = 1 ∨ s = -1)
    (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (pw : Function.Periodic w P) (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (hi : binaryTail w 0 ∈ Set.Ioo 0 1) (hj : binaryTail u 0 ∈ Set.Ioo 0 1)
    (hk : binaryTail v 0 ∈ Set.Ioo 0 1)
    (hp : Function.Periodic (fun j ↦ (v j : ℤ) - u j) (2 * L))
    (h : 3 * (binaryTail v 0 - binaryTail u 0) = 1 ∨
      3 * (binaryTail v 0 - binaryTail u 0) = -2)
    (he : IntCongr (3 * binaryTail v 0) (s * (expansionTail 4 v 0 - expansionTail 4 w 0)))
    (hf : IntCongr (3 * (binaryTail v 0 - binaryTail w 0))
      (s * (expansionTail 4 v 0 - expansionTail 4 u 0))) :
    binaryTail w 0 = binaryTail v 0 := by
  by_contra hne
  have h₀ := binaryTail_mem_Ioo_of_periodic hP hw pw hi
  have h₁ := binaryTail_mem_Ioo_of_periodic hP hu pu hj
  have h₂ := binaryTail_mem_Ioo_of_periodic hP hv pv hk
  have hh := Third.pair_of_start hu hv h₁ h₂ h
  have hm := machine_of_coupled hh hw h₀ (distinct_shift hP hw hv pw pv h₀ h₂ hne) hs he hf
  exact hm.exclude (L := L) (by obtain ⟨k, hk⟩ := hL; omega) (lower_period hu hv hp)

/-- A nonzero third would force the first comparison of the two divisions
to have period twice an odd number. Complementing all three words preserves
both congruences and puts either ordering into the required orientation. -/
theorem coupledCollision_proof : coupledCollision := by
  intro w u v P L s hP hL hs hw hu hv pw pu pv hi hj hk hp h he hf
  obtain ⟨n, hn⟩ := h
  have hlo : -3 < n := by exact_mod_cast (show (-3 : ℝ) < n by linarith [hj.1, hk.2])
  have hhi : n < 3 := by exact_mod_cast (show (n : ℝ) < 3 by linarith [hj.2, hk.1])
  rcases (show n = 0 ∨ (n = -1 ∨ n = 2) ∨ (n = 1 ∨ n = -2) by omega) with h | h | h
  · rw [h, Int.cast_zero] at hn
    have heq : binaryTail u 0 = binaryTail v 0 := by linarith
    have hy := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
      hP hu hv pu hj heq
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hf
    rw [hy, sub_self, mul_zero, sub_zero] at hb
    exact Third.thirdCollisionImpossible_proof w v P s hP hs hw hv pw pv hi hk
      ⟨-b, by push_cast; linarith⟩ ⟨a - b, by push_cast; linarith⟩
  · apply oriented hP hL hs hw hu hv pw pu pv hi hj hk hp _ he hf
    rcases h with rfl | rfl <;> norm_num at hn <;> first | left; linarith | right; linarith
  · have hc {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (hi' : binaryTail d 0 ∈ Set.Ioo 0 1) :
        binaryTail (invert d) 0 ∈ Set.Ioo 0 1 := by
      rw [invert_binary hd]
      constructor <;> linarith [hi'.1, hi'.2]
    have hh : 3 * (binaryTail (invert v) 0 - binaryTail (invert u) 0) = 1 ∨
        3 * (binaryTail (invert v) 0 - binaryTail (invert u) 0) = -2 := by
      rw [invert_binary hv, invert_binary hu]
      rcases h with rfl | rfl <;> norm_num at hn <;> first | left; linarith | right; linarith
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hf
    have ht := oriented hP hL hs (invert_bound w) (invert_bound u) (invert_bound v)
      (invert_period pw) (invert_period pu) (invert_period pv) (hc hw hi) (hc hu hj) (hc hv hk)
      (invert_digits hu hv hp) hh
      ⟨3 - a, by rw [invert_binary hv, invert_sparse hw hv]; push_cast; linarith⟩
      ⟨-b, by rw [invert_binary hv, invert_binary hw, invert_sparse hu hv]; push_cast; linarith⟩
    rw [invert_binary hw, invert_binary hv] at ht
    linarith

end RokickiConstant.CrossBase.Eighth

#print axioms RokickiConstant.CrossBase.Eighth.coupledCollision_proof
