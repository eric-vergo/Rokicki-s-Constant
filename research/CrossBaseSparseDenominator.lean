/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseWideCoding

/-! # Parity of the last digit before a periodic sparse tail -/

namespace RokickiConstant.CrossBase

/-- If the base is `2 ^ k`, a binary-alphabet sparse word which is periodic after one
digit is periodic from the start whenever its value lies on a grid of denominator
`2 ^ u * T`, with `T` odd and `u < k`. The grid denominator need not be reduced. -/
theorem periodic_of_one_digit_of_odd_grid {k H u T : ℕ} (hk : 0 < k)
    (hu : u < k) (hT : Odd T) {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (hp : Function.Periodic (fun j ↦ w (1 + j)) H)
    (hg : ∃ a : ℤ, ((2 : ℝ) ^ u * T) * expansionTail (2 ^ k) w 0 = a) :
    Function.Periodic w H := by
  let b : ℕ := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow hk.ne' _
  have hwb (j : ℕ) : w j < b := (hw j).trans_lt hb
  have hper (j : ℕ) (hj : 0 < j) : w (j + H) = w j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hp n
  have htail (j : ℕ) (hj : 0 < j) : expansionTail b w (j + H) = expansionTail b w j := by
    apply tsum_congr
    intro i
    simp only [Nat.add_assoc, show ∀ i, H + i = i + H by exact Nat.add_comm H]
    rw [← Nat.add_assoc, hper (j + i) (by omega)]
  have hpow := pow_mul_tsum_sub_expansionTail hb hwb H
  rw [← expansionTail_zero] at hpow
  let P : ℤ := ∑ j ∈ Finset.range H, (w j : ℤ) * b ^ (H - 1 - j)
  have hP : (b : ℝ) ^ H * expansionTail b w 0 - expansionTail b w H = P := by
    simpa [P] using hpow
  have h₀ := expansionTail_succ hb hwb 0
  have h₁ := expansionTail_succ hb hwb H
  have hHe := htail 1 one_pos
  rw [Nat.add_comm 1 H] at hHe
  have hdiff : (b : ℝ) * (expansionTail b w 0 - expansionTail b w H) =
      (w 0 : ℝ) - w H := by
    change expansionTail b w 1 = _ at h₀
    linear_combination -h₀ + h₁ - hHe
  let J : ℤ := (b : ℤ) ^ H - 1
  let V : ℤ := (w 0 : ℤ) - w H
  obtain ⟨a, ha⟩ := hg
  change (2 ^ u * T : ℝ) * expansionTail b w 0 = a at ha
  have factor : (2 : ℝ) ^ u * 2 ^ (k - u) = b := by
    dsimp [b]; push_cast; rw [← pow_add, Nat.add_sub_of_le hu.le]
  have hV : (T : ℤ) * V = (2 : ℤ) ^ (k - u) * ((2 : ℤ) ^ u * T * P - J * a) := by
    have he : (T : ℝ) * (V : ℤ) = (2 : ℝ) ^ (k - u) *
        ((2 : ℝ) ^ u * T * P - (J : ℤ) * a) := by
      dsimp [V, J]; push_cast
      linear_combination (T : ℝ) * (b : ℕ) * hP - (T : ℝ) * hdiff -
        (2 : ℝ) ^ (k - u) * ((b : ℝ) ^ H - 1) * ha +
        (-(T : ℝ) * P + (T : ℝ) * ((b : ℝ) ^ H - 1) * expansionTail b w 0) * factor
    exact_mod_cast he
  have hdvd : (2 : ℤ) ∣ (T : ℤ) * V := hV ▸ dvd_mul_of_dvd_left
    (dvd_pow_self 2 (by omega : k - u ≠ 0)) _
  have hodd : Odd (T : ℤ) := by exact_mod_cast hT
  have hEven : Even V := (Int.even_mul.mp (even_iff_two_dvd.mpr hdvd)).resolve_left (by
    rintro ⟨j, hj⟩; obtain ⟨i, hi⟩ := hodd; omega)
  have heq : w H = w 0 := by
    obtain ⟨z, hz⟩ := hEven
    dsimp [V] at hz
    have := hw H
    have := hw 0
    omega
  intro j
  by_cases hj : j = 0
  · simpa [hj] using heq
  · exact hper j (Nat.pos_of_ne_zero hj)

/-- The sparse word on a residual multiplier grid is periodic from the start. -/
theorem periodic_of_residual_grid {k H m u : ℕ} (hk : 2 ≤ k)
    (hH : 0 < H) (hm : 0 < m) (hu : u < k) (hdiv : m ∣ 2 ^ H - 1)
    {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (h : ∃ a : ℤ, ((2 ^ H - 1) * m * 2 ^ u : ℝ) * expansionTail (2 ^ k) w 0 = a) :
    Function.Periodic w H := by
  let b : ℕ := 2 ^ k
  let M : ℕ := 2 ^ H - 1
  have hb : 4 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hM : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hH.ne')
  have hMb : M ∣ b ^ H - 1 := by
    dsimp [b, M]; rw [← pow_mul, Nat.mul_comm k H]
    exact two_pow_sub_one_dvd_mul_period H k
  obtain ⟨q, hq⟩ := pow_dvd_pow 2 hu.le
  have hqR : (b : ℝ) = 2 ^ u * q := by exact_mod_cast hq
  have hMr : (M : ℝ) = 2 ^ H - 1 := by
    dsimp [M]; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  obtain ⟨a, ha⟩ := h
  have hpre := expansionTail_succ (by omega : 2 ≤ b) (fun j ↦ (hw j).trans_lt (by omega : 1 < b)) 0
  let f j := w (1 + j)
  have hy : expansionTail b f 0 = expansionTail b w 1 := by simp [f, expansionTail]
  have hf : Function.Periodic f H := by
    apply enlargedGridCoding_proof b H m M hb hH hm hM hdiv hMb f (fun j ↦ hw _)
    refine ⟨(q : ℤ) * a - m * (M : ℤ) * w 0, ?_⟩
    rw [hy, hpre, hqR]; push_cast
    change ((2 ^ H - 1) * (m : ℝ) * 2 ^ u) * expansionTail b w 0 = _ at ha
    rw [← hMr] at ha
    linear_combination (q : ℝ) * ha
  have hModd : Odd M := by
    have he : Even (2 ^ H) := Even.pow_of_ne_zero (by decide : Even 2) hH.ne'
    obtain ⟨z, hz⟩ := he
    have hpos : 0 < 2 ^ H := pow_pos (by decide) _
    exact ⟨z - 1, by dsimp [M]; omega⟩
  have hodd : Odd m := hModd.of_dvd_nat hdiv
  apply periodic_of_one_digit_of_odd_grid (by omega : 0 < k) hu (hodd.mul hModd) hw hf
  exact ⟨a, by push_cast; rw [hMr]; linear_combination ha⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.periodic_of_residual_grid
