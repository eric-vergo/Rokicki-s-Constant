/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFifteenths

/-! # A forbidden binary word at denominator fifteen -/

namespace RokickiConstant.CrossBase

/-- The four-digit word whose binary interval misses both surviving phases. -/
def has0010 (d : ℕ → ℕ) (j : ℕ) : Prop :=
  d j = 0 ∧ d (j + 1) = 0 ∧ d (j + 2) = 1 ∧ d (j + 3) = 0

/-- Two overlapping copies of 0010 cover both possible starting parities. -/
def has0010010 (d : ℕ → ℕ) (j : ℕ) : Prop := has0010 d j ∧ has0010 d (j + 3)

private theorem prefix_bounds {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {j : ℕ} (hw : has0010 d j) :
    binaryTail d j ∈ Set.Icc (1 / 8) (3 / 16) := by
  obtain ⟨h0, h1, h2, h3⟩ := hw
  have h := two_pow_mul_binaryTail hd j 4
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3] at h
  have hx := binaryTail_mem_Icc hd (j + 4)
  constructor <;> linarith [hx.1, hx.2]

private theorem phase_step {s : ℤ} {r : ℝ} (h : ∃ a : ℤ, ∃ e : ℤ, (e = 1 ∨ e = 4) ∧
    r = a - s * e / 15) : ∃ a : ℤ, ∃ e : ℤ, (e = 1 ∨ e = 4) ∧ 4 * r = a - s * e / 15 := by
  obtain ⟨a, e, (rfl | rfl), ha⟩ := h
  · exact ⟨4 * a, 4, .inr rfl, by rw [ha]; push_cast; ring⟩
  · exact ⟨4 * a - s, 1, .inl rfl, by rw [ha]; push_cast; ring⟩

private theorem phase_at {A s : ℤ} {t n : ℕ} (ht : t ≤ 2 * n)
    (h : (15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4) :
    ∃ a : ℤ, ∃ e : ℤ, (e = 1 ∨ e = 4) ∧
      (2 : ℝ) ^ (2 * n) * (A / (2 ^ t * 15)) = a - s * e / 15 := by
  obtain ⟨e, he, z, hz⟩ : ∃ e : ℤ, (e = 1 ∨ e = 4) ∧ ∃ z : ℤ, A + s * 2 ^ t * e = 15 * z := by
    rcases h with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨1, .inl rfl, z, by simpa using hz⟩
    · exact ⟨4, .inr rfl, z, hz⟩
  have hh (n : ℕ) : ∃ a : ℤ, ∃ f : ℤ, (f = 1 ∨ f = 4) ∧
      (4 : ℝ) ^ n * (-(s : ℝ) * e / 15) = a - s * f / 15 := by
    induction n with
    | zero => exact ⟨0, e, he, by simp; ring⟩
    | succ n ih => simpa only [pow_succ', mul_assoc] using phase_step ih
  obtain ⟨b, f, hf, hb⟩ := hh n
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨2 ^ u * z + b, f, hf, ?_⟩
  have hz' : (A : ℝ) + s * 2 ^ t * e = 15 * z := by exact_mod_cast hz
  have hp : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [hp, hu, pow_add] at hb
  rw [hu, pow_add]
  push_cast
  field_simp at hb ⊢
  linear_combination (2 : ℝ) ^ u * hz' + hb

/-- An aligned occurrence of 0010 forces the dyadic denominator exponent above
its starting index if the numerator has one of the two surviving residues. -/
theorem lt_of_fifteenths_word {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {A s : ℤ} {t n : ℕ}
    (hs : s = 1 ∨ s = -1)
    (hr : 3 * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0)
    (hc : (15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4)
    (hw : has0010 d (2 * n)) : 2 * n < t := by
  by_contra! ht
  let r : ℚ := A / (2 ^ t * 15)
  have hr' : (r : ℝ) = A / (2 ^ t * 15) := by simp [r]
  obtain ⟨z, hz⟩ := CoprimeGrid.weighted_tail_eq (k := 2) (q := 3) (r := r) (s := s)
    hd (by decide) (by simpa [hr'] using hr) n
  obtain ⟨a, e, he, ha⟩ := phase_at ht hc
  rw [hr', ha] at hz
  have hx := prefix_bounds hd hw
  have hy := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hd n
  norm_num at hy hz
  have bad : (0 : ℝ) < z + (a : ℝ) ∧ z + (a : ℝ) < 1 := by
    rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;>
      norm_num at hz <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have b1 : (0 : ℤ) < z + a := by exact_mod_cast bad.1
  have b2 : z + a < (1 : ℤ) := by exact_mod_cast bad.2
  omega

/-- Either parity of the seven-digit word detects a denominator obstruction. -/
theorem lt_of_fifteenths_double_word {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {A s : ℤ} {t j : ℕ}
    (hs : s = 1 ∨ s = -1)
    (hr : 3 * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0)
    (hc : (15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4)
    (hw : has0010010 d j) : j < t := by
  by_cases hj : j % 2 = 0
  · have heq : j = 2 * (j / 2) := by omega
    exact heq ▸ lt_of_fifteenths_word hd hs hr hc (heq ▸ hw.1)
  · have heq : j + 3 = 2 * ((j + 3) / 2) := by omega
    have h := lt_of_fifteenths_word hd hs hr hc (heq ▸ hw.2)
    omega

/-- The unique word representing 43/30 omits 0010010 at every positive start. -/
theorem no_double_word_of_difference_eq_fortyThreeThirtieths {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (he : 3 * binaryTail d 0 - expansionTail 4 d 0 = 43 / 30)
    {j : ℕ} (hj : 0 < j) : ¬ has0010010 d j := by
  intro hw
  have h := lt_of_fifteenths_double_word hd (A := 43) (t := 1) (s := 1) (.inl rfl)
    (by norm_num; linarith) (by decide) hw
  omega

/-- A normal binary word cannot give this offset: the seven-digit word following
one padding digit would have to occur. -/
theorem not_normal_of_difference_eq_fortyThreeThirtieths {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (he : 3 * binaryTail d 0 - expansionTail 4 d 0 = 43 / 30) :
    ¬ IsNormalSeq 2 d := by
  intro hn
  let w (i : Fin 8) : ℕ := if i.val = 3 ∨ i.val = 6 then 1 else 0
  obtain ⟨j, hj⟩ := hn.exists_forall_eq w (fun i ↦ by dsimp [w]; split <;> decide)
  apply no_double_word_of_difference_eq_fortyThreeThirtieths hd he (j := j + 1) (by omega)
  have h (i : Fin 8) := hj i
  have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7
  norm_num [w] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h1, h2, h3, h4⟩, h4, h5, h6, h7⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.lt_of_fifteenths_double_word
#print axioms RokickiConstant.CrossBase.not_normal_of_difference_eq_fortyThreeThirtieths
