/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareBias

/-! # The direction of the least-nonsquare bias -/

namespace RokickiConstant.EvenSquares

private theorem half_comparison {b : ℕ} (hb : 2 ≤ b) :
    (1 / 2 < classMass b ↔ Nat.nth (fresh b) 0 % 4 = 3) ∧
    (classMass b < 1 / 2 ↔ Nat.nth (fresh b) 0 % 4 = 1) := by
  have hne : classMass b ≠ 1 / 2 := by simpa using (irrational_mass hb).ne_rat (1 / 2)
  have he := binaryTail_succ (bit_le b) 0
  rw [← classMass_eq] at he
  have ht := binaryTail_mem_Icc (bit_le b) (0 + 1)
  rcases fresh_mod_four (Nat.nth_mem_of_infinite (fresh_infinite hb) 0) with h | h
  · have hm : bit b 0 = 0 := by simp [bit, h]
    rw [hm, Nat.cast_zero] at he
    have hl : classMass b < 1 / 2 := lt_of_le_of_ne (by linarith [ht.2]) hne
    exact ⟨iff_of_false hl.not_gt (by omega), iff_of_true hl h⟩
  · have hm : bit b 0 = 1 := by simp [bit, h]
    rw [hm, Nat.cast_one] at he
    have hl : 1 / 2 < classMass b := lt_of_le_of_ne (by linarith [ht.1]) hne.symm
    exact ⟨iff_of_true hl h, iff_of_false hl.not_gt (by omega)⟩

/-- Every eligible population has the geometric first-failure law on the fresh tests. -/
theorem leastLaw_proof {b : ℕ} (hb : 2 ≤ b) (hev : Even b) : leastLaw b :=
  ⟨fun _ ↦ least_fresh hb hev, least_rank_density hb hev, class_density hb hev,
    half_comparison hb⟩

/-- The sign at three is the first free one unless twelve divides the radix. -/
theorem first_three {b : ℕ} (hb : 2 ≤ b) (h12 : ¬ 12 ∣ b) : Nat.nth (fresh b) 0 = 3 := by
  classical
  have h : fresh b 3 := by
    refine ⟨by decide, by decide, ?_⟩
    by_cases hd : 3 ∣ b
    · exact Or.inr ⟨by omega, by decide, fun r hr _ _ ↦ by omega⟩
    · exact Or.inl hd
  have hf := Nat.nth_mem_of_infinite (fresh_infinite hb) 0
  have hl := Nat.nth_monotone (fresh_infinite hb) (Nat.zero_le (Nat.count (fresh b) 3))
  rw [Nat.nth_count h] at hl
  have := hf.1.two_le
  have := hf.2.1
  omega

/-- On a multiple of four every odd divisor is forced. -/
theorem fresh_of_four_dvd {b : ℕ} (h : 4 ∣ b) :
    fresh b = (fun q ↦ q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ b) := by
  funext q
  simp [fresh, h]

/-- A downward bias occurs exactly for multiples of twelve whose smallest odd
prime outside the radix lies in class one. -/
theorem biasLaw_proof {b : ℕ} (hb : 2 ≤ b) : biasLaw b := by
  refine ⟨affine_mass hb, irrational_mass hb, ?_⟩
  rw [(half_comparison hb).1, (half_comparison hb).2]
  by_cases h : 12 ∣ b
  · rw [fresh_of_four_dvd (by omega : 4 ∣ b)]
    simp [firstOutside, h]
  · simp [first_three hb h, h]

/-- Radix two has no missing digits. -/
theorem quadraticCase_proof : quadraticCase := by
  refine ⟨signLaw_proof (by decide) (by decide), leastLaw_proof (by decide) (by decide), ?_⟩
  have hd : deletions 2 = 0 := by
    classical
    unfold deletions
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hl, hp, hn, _⟩ := Finset.mem_filter.mp hr
    have := Finset.mem_range.mp hl
    have := hp.two_le
    omega
  rw [classMass_eq, binaryTail_zero, Real.rokickiConstant]
  apply tsum_congr
  intro n
  unfold bit
  rw [nth_shift (by decide : 2 ≤ 2) (by omega : 2 ≤ n + 2), hd, Nat.add_zero]
  rfl

/-- Joint quadratic law and genuine least nonsquare for all higher even radices. -/
theorem higherEvenLaw_proof : higherEvenLaw :=
  fun _ hb hev ↦ ⟨signLaw_proof hb.le hev, leastLaw_proof hb.le hev⟩

end RokickiConstant.EvenSquares
