/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSubsum

/-! # An odd dyadic denominator exponent rules out periodic tails -/

open Function

namespace RokickiConstant.CrossBase

private def sparseBlock (d : ℕ → ℕ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | L + 1 => 4 * sparseBlock d n L + d (n + L)

private theorem sparseBlock_scale {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (n L : ℕ) :
    (4 : ℝ) ^ L * expansionTail 4 d n = sparseBlock d n L + expansionTail 4 d (n + L) := by
  induction L with
  | zero => simp [sparseBlock]
  | succ L ih =>
    rw [pow_succ, sparseBlock, Nat.add_succ, expansionTail_succ (by decide : 2 ≤ 4)
      (fun j ↦ (hd j).trans_lt (by decide : 1 < 4))]
    push_cast
    linear_combination (4 : ℝ) * ih

private theorem sparseBlock_mod_two (d : ℕ → ℕ) (n L : ℕ) :
    sparseBlock d n (L + 1) % 2 = (d (n + L) : ℤ) % 2 := by
  rw [sparseBlock]
  omega

private theorem odd_of_repunit {H : ℕ} (hH : 0 < H) : Odd ((4 : ℤ) ^ H - 1) := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  refine ⟨2 * (4 : ℤ) ^ J - 1, ?_⟩
  rw [pow_succ]
  ring

private theorem eq_exp_of_pow_two_mul_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {i j : ℕ} (h : (2 : ℤ) ^ i * a = 2 ^ j * b) : i = j := by
  have hnot {a b : ℤ} {i j : ℕ} (ha : Odd a) (hij : i < j)
      (h : (2 : ℤ) ^ i * a = 2 ^ j * b) : False := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    rw [pow_add, mul_assoc] at h
    have h' := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ i ≠ 0) h
    have he : Even ((2 : ℤ) ^ p) := Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) (by omega)
    exact (Int.not_even_iff_odd.mpr ha) (h' ▸ he.mul_right b)
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (hnot ha hij h)
  · exact hij
  · exact False.elim (hnot hb hji h.symm)

private theorem tail_grids {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {H n : ℕ}
    (hp : ∀ j, n ≤ j → d (j + H) = d j) :
    ∃ B : ℤ, ((2 : ℝ) ^ n * (((4 : ℤ) ^ H - 1 : ℤ) : ℝ)) * binaryTail d 0 = B ∧
      ((2 : ℝ) ^ (2 * n) * (((4 : ℤ) ^ H - 1 : ℤ) : ℝ)) * expansionTail 4 d 0 =
        (((4 : ℤ) ^ H - 1) * sparseBlock d 0 n + sparseBlock d n H : ℤ) := by
  let D : ℤ := (4 : ℤ) ^ H - 1
  let f (j : ℕ) := d (n + j)
  have hper : Periodic f H := by
    intro j
    simpa [f, Nat.add_assoc] using hp (n + j) (by omega)
  obtain ⟨a, ha⟩ := binaryTail_grid_of_periodic (fun j ↦ hd (n + j)) hper
  rw [show binaryTail f 0 = binaryTail d n by simpa [f] using binaryTail_add_left d n 0] at ha
  have hX : (D : ℝ) * binaryTail d n = (((2 : ℤ) ^ H + 1) * a : ℤ) := by
    dsimp [D]
    push_cast
    rw [show (4 : ℝ) ^ H = (2 ^ H) ^ 2 by rw [sq, ← mul_pow]; norm_num]
    linear_combination ((2 : ℝ) ^ H + 1) * ha
  let P : ℤ := ∑ j ∈ Finset.range n, (d j : ℤ) * 2 ^ (n - 1 - j)
  have hpre : (2 : ℝ) ^ n * binaryTail d 0 = (P : ℝ) + binaryTail d n := by
    simpa [P, Nat.zero_add] using two_pow_mul_binaryTail hd 0 n
  refine ⟨D * P + ((2 : ℤ) ^ H + 1) * a, ?_, ?_⟩
  · change (2 : ℝ) ^ n * D * binaryTail d 0 = _
    push_cast at hX ⊢
    linear_combination (D : ℝ) * hpre + hX
  · have he : expansionTail 4 d (n + H) = expansionTail 4 d n := by
      apply tsum_congr
      intro j
      have hidx : n + H + j = n + j + H := by omega
      rw [hidx, hp _ (by omega)]
    have htail : (D : ℝ) * expansionTail 4 d n = (sparseBlock d n H : ℝ) := by
      have hs := sparseBlock_scale hd n H
      rw [he] at hs
      dsimp [D]
      push_cast
      linarith
    change (2 : ℝ) ^ (2 * n) * D * expansionTail 4 d 0 =
      (D * sparseBlock d 0 n + sparseBlock d n H : ℤ)
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    push_cast
    have hs := sparseBlock_scale hd 0 n
    simp only [Nat.zero_add] at hs
    linear_combination (D : ℝ) * hs + htail

/-- If a binary word is eventually periodic, its signed combination `3X - Y`
cannot have odd positive dyadic denominator exponent, even on a nonreduced grid. -/
theorem not_eventuallyPeriodic_of_odd_dyadic_difference {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) {u Q : ℕ} {A : ℤ} (hQ : Odd Q) (hA : Odd A)
    (he : ((2 : ℝ) ^ (2 * u + 1) * Q) * (3 * binaryTail d 0 - expansionTail 4 d 0) = A)
    {H : ℕ} (hH : 0 < H) : ¬ EventuallyPeriodic d H := by
  classical
  intro hp
  let Good (n : ℕ) := ∀ j, n ≤ j → d (j + H) = d j
  have hGood : ∃ n, Good n := hp.exists_forall_le
  let n := Nat.find hGood
  have hn : Good n := Nat.find_spec hGood
  let D : ℤ := (4 : ℤ) ^ H - 1
  have hD : Odd D := odd_of_repunit hH
  obtain ⟨B, hB, hY⟩ := tail_grids hd hn
  let C : ℤ := D * sparseBlock d 0 n + sparseBlock d n H
  have hY' : (2 : ℝ) ^ (2 * n) * (D : ℝ) * expansionTail 4 d 0 = C := hY
  let R : ℤ := 3 * 2 ^ n * B - C
  have hR : (2 : ℝ) ^ (2 * n) * D * (3 * binaryTail d 0 - expansionTail 4 d 0) = R := by
    change (2 : ℝ) ^ n * D * binaryTail d 0 = _ at hB
    dsimp [R]
    push_cast
    rw [two_mul, pow_add] at hY' ⊢
    linear_combination (3 * (2 : ℝ) ^ n) * hB - hY'
  have himp : (2 : ℤ) ^ (2 * u + 1) * ((Q : ℤ) * R) = 2 ^ (2 * n) * (D * A) := by
    have h' : (2 : ℝ) ^ (2 * u + 1) * ((Q : ℝ) * R) = 2 ^ (2 * n) * ((D : ℝ) * A) := by
      linear_combination -(2 : ℝ) ^ (2 * u + 1) * (Q : ℝ) * hR +
        (2 : ℝ) ^ (2 * n) * (D : ℝ) * he
    exact_mod_cast h'
  have hDA : Odd (D * A) := hD.mul hA
  by_cases hn0 : n = 0
  · rw [hn0, mul_zero, pow_zero, one_mul] at himp
    have hev : Even ((2 : ℤ) ^ (2 * u + 1)) :=
      Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) (by omega)
    exact (Int.not_even_iff_odd.mpr hDA) (himp ▸ hev.mul_right _)
  · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hdiff : d l ≠ d (l + H) := by
      intro hsame
      have hsmaller : Good l := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj
        · exact hsame.symm
        · exact hn j (by omega)
      have hmin := Nat.find_min' hGood hsmaller
      change n ≤ l at hmin
      omega
    obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
    have hp₀ : sparseBlock d 0 n % 2 = (d l : ℤ) % 2 := by
      rw [hl, sparseBlock_mod_two, zero_add]
    have hp₁ : sparseBlock d n H % 2 = (d (l + H) : ℤ) % 2 := by
      rw [hJ, sparseBlock_mod_two]
      have hidx : n + J = l + (J + 1) := by omega
      rw [hidx]
    have hC : Odd C := by
      apply Int.odd_iff.mpr
      dsimp [C]
      rw [Int.add_emod, Int.mul_emod, Int.odd_iff.mp hD, hp₀, hp₁]
      have hdl := hd l
      have hdr := hd (l + H)
      omega
    have hB' : Even (3 * 2 ^ n * B : ℤ) :=
      ((Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) hn0).mul_left _).mul_right _
    have hR' : Odd R := by
      obtain ⟨a, ha⟩ := hB'
      obtain ⟨b, hb⟩ := hC
      exact ⟨a - b - 1, by dsimp [R]; omega⟩
    have hQ' : Odd (Q : ℤ) := by exact_mod_cast hQ
    have hexp := eq_exp_of_pow_two_mul_odd (hQ'.mul hR') hDA himp
    omega

/-- The subsum value `43/30` has no eventually periodic binary-word representation. -/
theorem not_eventuallyPeriodic_of_difference_eq_fortythree_thirtieths {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (he : 3 * binaryTail d 0 - expansionTail 4 d 0 = 43 / 30)
    {H : ℕ} (hH : 0 < H) : ¬ EventuallyPeriodic d H := by
  apply not_eventuallyPeriodic_of_odd_dyadic_difference hd
    (u := 0) (Q := 15) (A := 43) (by decide) (by decide) _ hH
  rw [he]
  norm_num

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.not_eventuallyPeriodic_of_odd_dyadic_difference
#print axioms RokickiConstant.CrossBase.not_eventuallyPeriodic_of_difference_eq_fortythree_thirtieths
