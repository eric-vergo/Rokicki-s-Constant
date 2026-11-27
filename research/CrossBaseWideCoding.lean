/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseGridPeriod
import research.CrossBaseSparseCoding
import research.CrossBaseRunGrowth

/-! # Periodic coding of sparse values on enlarged odd grids -/

namespace RokickiConstant.CrossBase

/-- Reading a sparse word on the enlarged grid of denominator `m * M` preserves period
`H` when the multiplier divides `M` and `M` divides `b ^ H - 1`. -/
def enlargedGridCoding : Prop := ∀ (b H m M : ℕ), 4 ≤ b → 0 < H → 0 < m → 0 < M →
  m ∣ M → M ∣ b ^ H - 1 → ∀ (w : ℕ → ℕ), (∀ j, w j ≤ 1) →
  (∃ a : ℤ, ((m * M : ℕ) : ℝ) * expansionTail b w 0 = a) → Function.Periodic w H

end RokickiConstant.CrossBase

namespace RokickiConstant.CrossBase

/-- The modular orbit of a sparse reading remains in the lower half of its grid. -/
private theorem short_orbit_of_sparse_grid {b a q : ℕ} (hb : 4 ≤ b) (hq : 0 < q)
    {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1) (hy : (q : ℝ) * expansionTail b w 0 = a) (j : ℕ) :
    2 * ((b ^ j * a) % q) < q := by
  let P := ∑ i ∈ Finset.range j, w i * b ^ (j - 1 - i)
  have hwb (i : ℕ) : w i < b := (hw i).trans_lt (by omega)
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hT := expansionTail_mem_Icc (by omega : 2 ≤ b) hwb j
  have hle := sub_one_mul_expansionTail_le_one (by omega : 2 ≤ b) hw j
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hshort : 2 * expansionTail b w j < 1 := by nlinarith [hT.1]
  have hpre := pow_mul_tsum_sub_expansionTail (by omega : 2 ≤ b) hwb j
  rw [← expansionTail_zero] at hpre
  have he : ((b ^ j * a : ℕ) : ℝ) = (P : ℝ) * q + q * expansionTail b w j := by
    push_cast
    rw [← hy]
    dsimp [P]
    push_cast
    linear_combination (q : ℝ) * hpre
  have hlo : P * q ≤ b ^ j * a := by
    exact_mod_cast (show ((P * q : ℕ) : ℝ) ≤ ((b ^ j * a : ℕ) : ℝ) by
      rw [he]; push_cast; linarith [mul_nonneg hpos.le hT.1])
  have hhi : b ^ j * a < (P + 1) * q := by
    exact_mod_cast (show ((b ^ j * a : ℕ) : ℝ) < (((P + 1) * q : ℕ) : ℝ) by
      rw [he]; push_cast; nlinarith [mul_pos hpos (show 0 < 1 - expansionTail b w j by linarith)])
  have hdiv := Nat.div_eq_of_lt_le hlo hhi
  have hmod := Nat.mod_add_div (b ^ j * a) q
  rw [hdiv] at hmod
  have he' : (((b ^ j * a) % q : ℕ) : ℝ) + (q : ℝ) * P = ((b ^ j * a : ℕ) : ℝ) := by
    exact_mod_cast hmod
  rw [he] at he'
  exact_mod_cast (show 2 * (((b ^ j * a) % q : ℕ) : ℝ) < (q : ℝ) by
    nlinarith [mul_pos hpos (show 0 < 1 - 2 * expansionTail b w j by linarith)])

theorem enlargedGridCoding_proof : enlargedGridCoding := by
  intro b H m M hb hH hm hM hmM hMH w hw hy
  obtain ⟨z, hz⟩ := hy
  have hwb (i : ℕ) : w i < b := (hw i).trans_lt (by omega)
  have hz' : 0 ≤ z := by
    exact_mod_cast (hz ▸ mul_nonneg (Nat.cast_nonneg _) (expansionTail_mem_Icc (by omega) hwb 0).1)
  let a := z.toNat
  have ha : ((m * M : ℕ) : ℝ) * expansionTail b w 0 = a := by
    rw [hz]
    exact_mod_cast (Int.toNat_of_nonneg hz').symm
  have hd := sparseGridPeriod_proof b H m M a (by omega) hH hm hM hmM hMH
    (short_orbit_of_sparse_grid hb (Nat.mul_pos hm hM) hw ha)
  obtain ⟨u, hu⟩ := hd
  apply sparseWord_periodic_of_grid (b := b) (by omega) hH hw (z := u)
  have hb' : 1 ≤ b ^ H := Nat.one_le_pow H b (by omega)
  have hu' : ((b : ℝ) ^ H - 1) * a = (m * M : ℕ) * (u : ℝ) := by
    exact_mod_cast hu
  have hpos : 0 < ((m * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hM
  push_cast
  apply (mul_left_cancel₀ hpos.ne' : ∀ {x y : ℝ}, _ → x = y)
  linear_combination ((b : ℝ) ^ H - 1) * ha + hu'

/-- Repunit divisibility under multiplication of the period. -/
theorem two_pow_sub_one_dvd_mul_period (H j : ℕ) : 2 ^ H - 1 ∣ 2 ^ (H * j) - 1 := by
  have h := pow_one_sub_dvd_pow_mul_sub_one (2 : ℤ) H j
  have hH : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have hHj : 1 ≤ 2 ^ (H * j) := Nat.one_le_two_pow
  exact_mod_cast h

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.enlargedGridCoding_proof
