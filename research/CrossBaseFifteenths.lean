/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeGrid

/-! # The two-phase predecessor graph at odd denominator fifteen -/

namespace RokickiConstant.CrossBase

/-- An edge between period-two binary grid words at a specified phase. The Boolean
sign distinguishes the sums (true) from the differences (false). At the matching
signed intercept phases, the equation is `3X = ε(c - Y)` modulo one. -/
def fifteenthsEdge (sum : Bool) (phase : Fin 2) (v x : Fin 3) (p p' : Bool) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Function.Periodic w 2 ∧
    binaryTail w 0 = (v : ℕ) / 3 ∧
    IntCongr (3 * ((x : ℕ) / 3 : ℝ)) ((if sum then 1 else -1) *
      (((if phase = 0 then 1 else 4) : ℝ) / 15 - expansionTail 4 w 0)) ∧
    p' = (if sum then !p else p)

private theorem period_two_readings {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (hp : Function.Periodic w 2) :
    3 * binaryTail w 0 = 2 * w 0 + w 1 ∧ 15 * expansionTail 4 w 0 = 4 * w 0 + w 1 := by
  have hx : binaryTail w 2 = binaryTail w 0 := by
    apply tsum_congr
    intro j
    simp [Nat.add_comm 2 j, hp j]
  have hy : expansionTail 4 w 2 = expansionTail 4 w 0 := by
    apply tsum_congr
    intro j
    simp [Nat.add_comm 2 j, hp j]
  have hb := two_pow_mul_tsum_sub_binaryTail hw 2
  have hs := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4)
    (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)) 2
  rw [← binaryTail_zero, hx] at hb
  rw [← expansionTail_zero, hy] at hs
  norm_num [Finset.sum_range_succ] at hb hs
  constructor <;> linarith

/-- At the two phases, only the alternating source word of the corresponding phase is
available. Every compressed-grid target and both admissible side transitions occur
in the finite arithmetic graph. -/
theorem fifteenthsEdge_iff (sum : Bool) (phase : Fin 2) (v x : Fin 3) (p p' : Bool) :
    fifteenthsEdge sum phase v x p p' ↔
      v.val = phase.val + 1 ∧ p' = (if sum then !p else p) := by
  constructor
  · rintro ⟨w, hw, hp, hv, ⟨z, hz⟩, hh⟩
    obtain ⟨hx, hy⟩ := period_two_readings hw hp
    have hY := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw 0
    have hY' : expansionTail 4 w 0 ≤ 1 / 3 := by norm_num at hY; exact hY.2
    have hq : (z : ℤ) = (x.val : ℤ) := by
      have h₁ : z < (x.val : ℤ) + 1 := by
        exact_mod_cast (show (z : ℝ) < x.val + 1 by
          fin_cases phase <;> cases sum <;> norm_num at hz <;> linarith [hY.1])
      have h₂ : (x.val : ℤ) < z + 1 := by
        exact_mod_cast (show (x.val : ℝ) < z + 1 by
          fin_cases phase <;> cases sum <;> norm_num at hz <;> linarith [hY.1])
      omega
    rw [hq] at hz
    have h₀ := hw 0
    have h₁ := hw 1
    refine ⟨?_, hh⟩
    fin_cases phase <;> cases sum <;> norm_num at hz ⊢ <;>
      interval_cases h₀' : w 0 <;> interval_cases h₁' : w 1 <;>
      norm_num [h₀', h₁', hv] at hx hy <;> first
      | linarith
      | exact_mod_cast (show (v.val : ℝ) = 1 by linarith)
      | exact_mod_cast (show (v.val : ℝ) = 2 by linarith)
  · rintro ⟨hv, hp⟩
    let w (j : ℕ) := (j + phase.val) % 2
    have hw (j : ℕ) : w j ≤ 1 := by dsimp [w]; omega
    have hper : Function.Periodic w 2 := by intro j; dsimp [w]; omega
    obtain ⟨hx, hy⟩ := period_two_readings hw hper
    refine ⟨w, hw, hper, ?_, ⟨x.val, ?_⟩, hp⟩
    · rw [hv]; push_cast
      fin_cases phase <;> norm_num [w] at hx ⊢ <;> linarith
    · fin_cases phase <;> cases sum <;> norm_num [w] at hy ⊢ <;> linarith

/-- For the positive combination at phase `1/15`, all images of the zero word
leave the compressed grid of denominator three. -/
theorem fifteenths_zero_images {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    IntCongr (3 * x) (1 / 15) ↔ x = 1 / 45 ∨ x = 16 / 45 ∨ x = 31 / 45 := by
  constructor
  · rintro ⟨z, hz⟩
    have hlo : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [hx.1])
    have hhi : z < 3 := by exact_mod_cast (show (z : ℝ) < 3 by linarith [hx.2])
    interval_cases z <;> norm_num at hz <;> first | left; linarith | right; left; linarith |
      right; right; linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩

/-- The alternating word witnesses the two signed periodic equations, and has
no pair of consecutive zero digits. -/
theorem fifteenths_alternating_example :
    let w := fun j : ℕ ↦ j % 2
    3 * binaryTail w 0 + expansionTail 4 w 0 = 16 / 15 ∧
    3 * binaryTail w 0 - expansionTail 4 w 0 = 14 / 15 ∧
    ∀ n, ¬ (w n = 0 ∧ w (n + 1) = 0) := by
  let w j := j % 2
  have hp : Function.Periodic w 2 := by intro j; dsimp [w]; omega
  obtain ⟨hx, hy⟩ := period_two_readings (w := w) (fun j ↦ by dsimp [w]; omega) hp
  change 3 * binaryTail w 0 + expansionTail 4 w 0 = _ ∧
    3 * binaryTail w 0 - expansionTail 4 w 0 = _ ∧ _
  norm_num [w] at hx hy
  refine ⟨by dsimp [w]; linarith, by dsimp [w]; linarith, fun n ↦ ?_⟩
  dsimp
  omega

/-- At odd denominator fifteen, a signed relation determines the numerator modulo
fifteen up to the two alternating phases. Both constant endpoint words are excluded. -/
theorem fifteenths_numerator {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0) (h₁ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 1)
    {q t : ℕ} (hq : 0 < q) {A s : ℤ} (hs : s = 1 ∨ s = -1)
    (hr : (q : ℝ) * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0) :
    (15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4 := by
  let r : ℚ := A / (2 ^ t * 15)
  have hr' : (r : ℝ) = A / (2 ^ t * 15) := by simp [r]
  have hA : (2 : ℝ) ^ t * (2 ^ 4 - 1) * r = A := by rw [hr']; norm_num; field_simp
  obtain ⟨D, hD, h4, c, ⟨a, ha⟩, hc⟩ := CoprimeGrid.fixed_phase (P := 4) (t := t)
    (by decide) ⟨A, hA⟩
  have heq : (q : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    simpa [hr'] using hr
  obtain ⟨y, ⟨n, hn⟩, hy⟩ := CoprimeGrid.weighted_predecessor hd (k := 2) (by decide) hq hs
    heq hc (x := 0) ⟨0, by simp⟩ (bilateral_zero_of_digit_runs hd h₀ h₁ hD D)
  change Bilateral (expansionTail 4 d '' positivePhase D) y at hy
  norm_num at ha hn hA
  have hS (i : ℕ) := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hd i
  obtain ⟨⟨_, ⟨l, -, rfl⟩, -, hl⟩, ⟨_, ⟨j, -, rfl⟩, hj, -⟩⟩ := hy 1 one_pos
  have hpos : 0 < y := (hS l).1.trans_lt hl
  have htop : y < 1 / 3 := hj.trans_le (by norm_num at *; exact (hS j).2)
  have hY : ((4 : ℝ) ^ 2 - 1) * y = (-s * (a + 15 * n) : ℤ) := by
    rcases hs with rfl | rfl <;> push_cast at * <;> norm_num at * <;> linarith
  obtain ⟨w, hw, hp, hwY, -, -⟩ := exists_periodic_sparseWord_of_grid (by decide : 3 ≤ 4)
    (by decide : 0 < 2) hd hy.mem_closure hY
  have hread := (period_two_readings hw hp).2
  rw [hwY] at hread
  have hchoices : 15 * y = 1 ∨ 15 * y = 4 := by
    have h₀ := hw 0
    have h₁ := hw 1
    interval_cases v : w 0 <;> interval_cases u : w 1 <;>
      norm_num [v, u] at hread <;> first | left; linarith | right; linarith
  obtain ⟨u, hu⟩ := hc D dvd_rfl le_rfl
  obtain ⟨j, hj⟩ := h4
  obtain ⟨e, he⟩ := pow_one_sub_dvd_pow_mul_sub_one (2 : ℤ) 4 j
  rw [← hj] at he
  norm_num at he
  have he' : (2 : ℝ) ^ D - 1 = 15 * e := by exact_mod_cast he
  have key (B : ℤ) (hB : 15 * y = B) : (15 : ℤ) ∣ A + s * 2 ^ t * B := by
    refine ⟨2 ^ t * (u - n) - e * A, ?_⟩
    apply Int.cast_inj (α := ℝ) |>.mp
    push_cast
    linear_combination -(2 : ℝ) ^ D * hA + 15 * (2 : ℝ) ^ t * hu -
      15 * (2 : ℝ) ^ t * hn - (s : ℝ) * 2 ^ t * hB - (A : ℝ) * he'
  rcases hchoices with h | h
  · exact Or.inl (by simpa using key 1 (by simpa using h))
  · exact Or.inr (key 4 (by simpa using h))

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.fifteenthsEdge_iff

#print axioms RokickiConstant.CrossBase.fifteenths_zero_images
#print axioms RokickiConstant.CrossBase.fifteenths_alternating_example

#print axioms RokickiConstant.CrossBase.fifteenths_numerator
