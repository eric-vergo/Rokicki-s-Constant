/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSparseDenominator

/-! # Dyadic denominator exponents of sparse binary digit words -/

open Function

namespace RokickiConstant.CrossBase

private theorem sparseGrid_of_periodic {b H : ℕ} (hb : 2 ≤ b) {w : ℕ → ℕ}
    (hw : ∀ j, w j ≤ 1) (hp : Periodic w H) :
    ∃ B : ℤ, ((b : ℝ) ^ H - 1) * expansionTail b w 0 = B := by
  have htail : expansionTail b w H = expansionTail b w 0 := by
    apply tsum_congr
    intro j
    rw [Nat.zero_add, Nat.add_comm H j, hp j]
  have h := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (hw j).trans_lt hb) H
  rw [← expansionTail_zero, htail] at h
  refine ⟨∑ j ∈ Finset.range H, (w j : ℤ) * (b : ℤ) ^ (H - 1 - j), ?_⟩
  push_cast
  linarith

/-- The dyadic exponent in a sparse digit reading is a multiple of the exponent
of the base. The representation need only have odd numerator and odd remaining
denominator, so no reduction of the odd factors is required. -/
theorem sparse_dyadic_exponent_dvd {k h Q : ℕ} (hk : 2 ≤ k) (hQ : Odd Q)
    {A : ℤ} (hA : Odd A) {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (hy : ((2 : ℝ) ^ h * Q) * expansionTail (2 ^ k) w 0 = A) : k ∣ h := by
  by_contra hnot
  let b : ℕ := 2 ^ k
  let n := h / k
  let u := h % k
  have hu : u < k := Nat.mod_lt _ (by omega)
  have hu₀ : u ≠ 0 := fun hzero ↦ hnot (Nat.dvd_of_mod_eq_zero hzero)
  have he : (2 : ℝ) ^ h = 2 ^ u * (b : ℝ) ^ n := by
    dsimp [b]
    push_cast
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hb : 2 ≤ b := Nat.le_self_pow (by omega : k ≠ 0) _
  let f (j : ℕ) := w (n + j)
  have hf (j : ℕ) : f j ≤ 1 := hw _
  have hshift : expansionTail b f 0 = expansionTail b w n := by simp [expansionTail, f]
  let P : ℤ := ∑ j ∈ Finset.range n, (w j : ℤ) * (b : ℤ) ^ (n - 1 - j)
  have hpre : (b : ℝ) ^ n * expansionTail b w 0 - expansionTail b w n = (P : ℝ) := by
    simpa [P, expansionTail_zero] using
      pow_mul_tsum_sub_expansionTail hb (fun j ↦ (hw j).trans_lt hb) n
  let C : ℤ := A - (2 : ℤ) ^ u * Q * P
  have hC : ((2 : ℝ) ^ u * Q) * expansionTail b f 0 = C := by
    change (2 ^ h * Q : ℝ) * expansionTail b w 0 = _ at hy
    rw [he] at hy
    rw [hshift]
    dsimp [C]
    push_cast
    linear_combination hy - (2 : ℝ) ^ u * (Q : ℝ) * hpre
  have hpow : (2 : ℝ) ^ u * 2 ^ (k - u) = b := by
    dsimp [b]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hu.le]
  let g (j : ℕ) := f (1 + j)
  have hg (j : ℕ) : g j ≤ 1 := hf _
  let E : ℤ := (2 : ℤ) ^ (k - u) * C - Q * f 0
  have hE : (Q : ℝ) * expansionTail b g 0 = E := by
    have hs := expansionTail_succ hb (fun j ↦ (hf j).trans_lt hb) 0
    rw [show expansionTail b g 0 = expansionTail b f (0 + 1) by simp [expansionTail, g]]
    dsimp [E]
    push_cast
    linear_combination (Q : ℝ) * hs + (2 : ℝ) ^ (k - u) * hC -
      (Q : ℝ) * expansionTail b f 0 * hpow
  let H := Q.totient
  have hQpos : 0 < Q := by obtain ⟨q, hq⟩ := hQ; omega
  have hH : 0 < H := Nat.totient_pos.mpr hQpos
  have hQpow : Q ∣ 2 ^ H - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient
      (Nat.coprime_two_left.mpr hQ)).symm
  have hQb : Q ∣ b ^ H - 1 := by
    dsimp [b]
    rw [← pow_mul, Nat.mul_comm k H]
    exact hQpow.trans (two_pow_sub_one_dvd_mul_period H k)
  obtain ⟨J, hJ⟩ := hQb
  have hJr : (b : ℝ) ^ H - 1 = Q * J := by
    have hbH := Nat.one_le_pow H b (by omega)
    exact_mod_cast hJ
  have hperg : Periodic g H := by
    have hb₃ : 3 ≤ b := by
      have hh : 2 ^ 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
      change 3 ≤ (2 : ℕ) ^ k
      omega
    apply sparseWord_periodic_of_grid hb₃ hH hg (z := (J : ℤ) * E)
    rw [hJr]
    push_cast
    linear_combination (J : ℝ) * hE
  have hperf : Periodic f H :=
    periodic_of_one_digit_of_odd_grid (by omega) hu hQ hf hperg ⟨C, hC⟩
  obtain ⟨B, hB⟩ := sparseGrid_of_periodic hb hf hperf
  let D : ℤ := (b : ℤ) ^ H - 1
  have hD : Odd D := by
    have hbEven : Even (b : ℤ) := by
      dsimp [b]
      exact Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) (by omega)
    obtain ⟨a, ha⟩ := hbEven.pow_of_ne_zero hH.ne'
    exact ⟨a - 1, by dsimp [D]; omega⟩
  have hpowEven : Even ((2 : ℤ) ^ u) :=
    Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) hu₀
  have hCodd : Odd C := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨p, hp⟩ := (hpowEven.mul_right (Q : ℤ)).mul_right P
    exact ⟨a - p, by dsimp [C]; omega⟩
  have hEq : (2 : ℤ) ^ u * Q * B = D * C := by
    have hR : (2 : ℝ) ^ u * Q * B = (D : ℝ) * C := by
      have hDr : (D : ℝ) = (b : ℝ) ^ H - 1 := by dsimp [D]; push_cast; rfl
      rw [hDr]
      linear_combination -(2 : ℝ) ^ u * (Q : ℝ) * hB + ((b : ℝ) ^ H - 1) * hC
    exact_mod_cast hR
  exact (Int.not_even_iff_odd.mpr (hD.mul hCodd))
    (hEq ▸ (hpowEven.mul_right (Q : ℤ)).mul_right B)

/-- Signed odd grid factors give the same divisibility of the dyadic exponent. -/
theorem sparse_dyadic_exponent_dvd_int {k h : ℕ} {Q : ℤ} (hk : 2 ≤ k) (hQ : Odd Q)
    {A : ℤ} (hA : Odd A) {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (hy : ((2 : ℝ) ^ h * Q) * expansionTail (2 ^ k) w 0 = A) : k ∣ h := by
  have hQ' : Odd Q.natAbs := hQ.natAbs
  by_cases hq : 0 ≤ Q
  · have he : (Q.natAbs : ℝ) = Q := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hq]
    exact sparse_dyadic_exponent_dvd hk hQ' hA hw (by rwa [he])
  · have he : (Q.natAbs : ℝ) = -(Q : ℝ) := by
      have hn : 0 ≤ -Q := by omega
      have hnat : (Q.natAbs : ℤ) = -Q := by
        rw [← Int.natAbs_neg Q, Int.natAbs_of_nonneg hn]
      rw [← Int.cast_natCast, hnat, Int.cast_neg]
    apply sparse_dyadic_exponent_dvd hk hQ' hA.neg hw
    rw [he]
    push_cast
    linear_combination -hy

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.sparse_dyadic_exponent_dvd
#print axioms RokickiConstant.CrossBase.sparse_dyadic_exponent_dvd_int
