/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootGridPrefixTargets
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Prefix preservation and periodicity on odd grids -/

open Real

namespace RokickiConstant.Stammer

private theorem grid_clearance {q : ℕ} (hq : 0 < q) (h₂ : q.Coprime 2)
    {a : ℤ} (ha : ¬ q ∣ a.natAbs) (j : ℕ) (k : ℤ) :
    1/(q:ℝ) ≤ |(2:ℝ)^j*((a:ℝ)/q)-k| := by
  let z := (2:ℤ)^j*a-k*q
  have hz : z ≠ 0 := by
    intro H
    have he : (2:ℤ)^j*a=k*q := sub_eq_zero.mp H
    have hdiv : (q:ℤ) ∣ (2:ℤ)^j*a := ⟨k, by rw [he,mul_comm]⟩
    have hd := Int.natAbs_dvd_natAbs.mpr hdiv
    norm_num [Int.natAbs_mul, Int.natAbs_pow] at hd
    exact ha ((h₂.pow_right j).dvd_of_dvd_mul_left hd)
  have h : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (Int.one_le_abs hz)
  have he : (2:ℝ)^j*((a:ℝ)/q)-k = (z:ℝ)/q := by
    dsimp [z]
    push_cast
    field_simp
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

private theorem floor_eq_of_grid_clearance {x y r : ℝ}
    (h : |x-y| < r) (hy : ∀ k : ℤ, r ≤ |y-k|) : ⌊x⌋=⌊y⌋ := by
  apply Int.floor_eq_iff.mpr
  have h₀ := Int.floor_le y
  have h₁ := Int.lt_floor_add_one y
  have hleft := hy ⌊y⌋
  have hright := hy (⌊y⌋+1)
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at hleft
  push_cast at hright
  rw [abs_of_nonpos (sub_nonpos.mpr h₁.le)] at hright
  exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩

private theorem rootGrid_floor_match {a : ℤ} {n q : ℕ}
    (hq : 1 < q) (h₂ : q.Coprime 2) (ha : q.Coprime a.natAbs)
    (hclose : |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2)
    {i : ℕ} (hi : i < Nat.log 2 (2^n*q)) :
    ⌊(2:ℝ)^(n+i+1)*rokickiConstant⌋ = ⌊(2:ℝ)^(i+1)*((a:ℝ)/q)⌋ := by
  have hp : (2:ℝ)^(i+1) ≤ (2:ℝ)^n*q := by
    exact_mod_cast Nat.pow_le_of_le_log (by positivity : 2^n*q ≠ 0) (by omega :
      i+1 ≤ Nat.log 2 (2^n*q))
  have h := mul_lt_mul_of_pos_left hclose (by positivity : 0 < (2:ℝ)^(n+i+1))
  have he : (2:ℝ)^(n+i+1)*(rokickiConstant-(a:ℝ)/((2:ℝ)^n*q)) =
      (2:ℝ)^(n+i+1)*rokickiConstant-(2:ℝ)^(i+1)*((a:ℝ)/q) := by
    rw [show n+i+1=n+(i+1) by omega,pow_add]
    field_simp
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(n+i+1)), ← abs_mul, he,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(n+i+1))] at h
  have hu : (2:ℝ)^(n+i+1)*(1/((2:ℝ)^n*q)^2) ≤ 1/(q:ℝ) := by
    rw [show n+i+1=n+(i+1) by omega,pow_add]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
      (by positivity)).trans_eq
    field_simp
  have hn : ¬ q ∣ a.natAbs := by
    intro hd
    have : q ∣ 1 := ha.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hd
    exact (Nat.ne_of_gt hq) (Nat.dvd_one.mp this)
  exact floor_eq_of_grid_clearance (h.trans_le hu) (grid_clearance (by omega) h₂ hn (i+1))

private theorem floor_mod_two_rokickiDigit (i : ℕ) :
    rokickiDigit i = (⌊(2:ℝ)^(i+1)*rokickiConstant⌋ % 2).toNat := by
  have hρ : 0 ≤ rokickiConstant := by unfold rokickiConstant; positivity
  rw [← Int.natCast_floor_eq_floor (by positivity)]
  have hmod := congrArg Int.toNat (Int.natCast_mod ⌊(2:ℝ)^(i+1)*rokickiConstant⌋₊ 2)
  norm_num only [Int.toNat_natCast, Nat.cast_ofNat] at hmod
  rw [← hmod]
  simpa using (Real.nat_floor_two_pow_succ_mul_rokickiConstant_mod_two i).symm

/-- A small scaled error forces a full prefix of the rational expansion when
the grid point is nonintegral, even if the numerator and modulus share factors. -/
theorem rootGrid_prefix_of_scaled_error {a : ℤ} {n q L : ℕ}
    (hq : 0 < q) (h₂ : q.Coprime 2) (ha : ¬ q ∣ a.natAbs)
    (hclose : |q * (2:ℝ)^n * rokickiConstant - a| < 1 / (2:ℝ)^L) :
    ∀ i < L, rokickiDigit (n+i) = rootGridDigit a q i := by
  intro i hi
  have he : (2:ℝ)^(n+i+1)*rokickiConstant - (2:ℝ)^(i+1)*((a:ℝ)/q) =
      (2:ℝ)^(i+1) * (q * (2:ℝ)^n * rokickiConstant - a) / q := by
    rw [Nat.add_assoc, pow_add]
    field_simp
  have hlt : |(2:ℝ)^(n+i+1)*rokickiConstant - (2:ℝ)^(i+1)*((a:ℝ)/q)| < 1 / (q:ℝ) := by
    rw [he, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < q),
      abs_of_pos (by positivity : 0 < (2:ℝ)^(i+1))]
    apply div_lt_div_of_pos_right _ (by positivity)
    refine (mul_lt_mul_of_pos_left hclose (by positivity)).trans_le ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hi
  unfold rootGridDigit
  rw [floor_mod_two_rokickiDigit,
    floor_eq_of_grid_clearance hlt (grid_clearance hq h₂ ha (i+1))]

/-- An integer within the same tolerance forces a constant prefix. The side
of the integer determines the bit, independently of the position. -/
theorem rootGrid_constant_of_scaled_error {a : ℤ} {n L : ℕ}
    (hclose : |(2:ℝ)^n * rokickiConstant - a| < 1 / (2:ℝ)^L) :
    ∀ i < L, rokickiDigit (n+i) = (⌊(2:ℝ)^n * rokickiConstant - a⌋ % 2).toNat := by
  intro i hi
  let y := (2:ℝ)^n * rokickiConstant - a
  have ht : |(2:ℝ)^(i+1) * y| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(i+1))]
    refine (mul_lt_mul_of_pos_left hclose (by positivity)).trans_le ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hi
  have hy : |y| < 1 := hclose.trans_le (by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num))
  have hf : ⌊(2:ℝ)^(i+1) * y⌋ = ⌊y⌋ := by
    rcases le_or_gt 0 y with h | h
    · rw [Int.floor_eq_zero_iff.mpr ⟨mul_nonneg (by positivity) h, (abs_lt.mp ht).2⟩,
        Int.floor_eq_zero_iff.mpr ⟨h, (abs_lt.mp hy).2⟩]
    · have ht' := mul_neg_of_pos_of_neg (by positivity : 0 < (2:ℝ)^(i+1)) h
      have h₁ : ⌊(2:ℝ)^(i+1) * y⌋ = -1 := Int.floor_eq_iff.mpr (by
        norm_num; exact ⟨(abs_lt.mp ht).1.le, ht'⟩)
      have h₂ : ⌊y⌋ = -1 := Int.floor_eq_iff.mpr (by
        norm_num; exact ⟨(abs_lt.mp hy).1.le, h⟩)
      exact h₁.trans h₂.symm
  have he : (2:ℝ)^(n+i+1)*rokickiConstant =
      (2:ℝ)^(i+1)*y + ((2*(2:ℤ)^i*a : ℤ):ℝ) := by
    unfold y
    push_cast
    rw [Nat.add_assoc, pow_add, pow_succ]
    ring
  rw [floor_mod_two_rokickiDigit, he, Int.floor_add_intCast, hf]
  rw [mul_assoc (2:ℤ)]
  simp [Int.add_emod, y]

/-- Strict quadratic accuracy preserves the full block following the base-two part. -/
theorem rootGridPrefixLaw_proof : rootGridPrefixLaw := by
  intro a n q hq h₂ ha hclose i hi
  unfold rootGridDigit
  rw [floor_mod_two_rokickiDigit, rootGrid_floor_match hq h₂ ha hclose hi]

/-- The same approximation preserves the earlier digits as well. -/
theorem rootGridFullPrefixLaw_proof : rootGridFullPrefixLaw := by
  intro a n q hq h₂ ha hclose i hi
  let L := Nat.log 2 (2^n*q)
  have hL : 0 < L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    simpa using (show 2 ≤ 2^n*q from
      (show 2 ≤ q by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hf := rootGrid_floor_match hq h₂ ha hclose (i := L-1) (by omega)
  have hnL : n+(L-1)+1=n+L := by omega
  have hL1 : L-1+1=L := by omega
  rw [hnL,hL1] at hf
  have he : (2:ℝ)^L*((a:ℝ)/q) = (2:ℝ)^(n+L)*((a:ℝ)/(2^n*q)) := by
    rw [pow_add]
    field_simp
  rw [he] at hf
  let k := n+L-(i+1)
  have hk : n+L=i+1+k := by dsimp [k]; omega
  have h (x : ℝ) : (2:ℝ)^(n+L)*x / ((2^k:ℕ):ℝ) = (2:ℝ)^(i+1)*x := by
    rw [hk,pow_add,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have h' := congrArg (fun z : ℤ ↦ z / ((2^k:ℕ):ℤ)) hf
  rw [← Int.floor_div_natCast,← Int.floor_div_natCast,h,h] at h'
  unfold rootGridDigit
  rw [floor_mod_two_rokickiDigit,h']
  push_cast
  rfl

/-- The shift adds an even integer to the scaled rational, leaving its floor parity fixed. -/
theorem rootGridPeriodLaw_proof : rootGridPeriodLaw := by
  intro a q P hq hP hmod i
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd.mp hmod)
  have he : (2:ℝ)^P = 1-(q:ℝ)*k := by
    have hh : (1:ℝ)-(2:ℝ)^P = (q:ℝ)*k := by exact_mod_cast hk
    linarith
  have hshift : (2:ℝ)^(i+P+1)*((a:ℝ)/q) =
      (2:ℝ)^(i+1)*((a:ℝ)/q) + ((2*(-(2:ℤ)^i*a*k):ℤ):ℝ) := by
    rw [show i+P+1=(i+1)+P by omega,pow_add,he]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  unfold rootGridDigit
  rw [hshift,Int.floor_add_intCast]
  simp [Int.add_emod]

/-- The multiplicative order of two modulo q supplies a positive period. -/
theorem rootGrid_order_period {q : ℕ} (hq : 0 < q) (h₂ : q.Coprime 2) :
    let P := orderOf (ZMod.unitOfCoprime 2 h₂.symm)
    0 < P ∧ 2^P ≡ 1 [MOD q] := by
  let : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime 2 h₂.symm
  refine ⟨(isOfFinOrder_of_finite u).orderOf_pos, ?_⟩
  have h := congrArg (fun v : (ZMod q)ˣ ↦ (v : ZMod q)) (pow_orderOf_eq_one u)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  change (↑(u ^ orderOf u) : ZMod q) = ↑(1 : (ZMod q)ˣ) at h
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h
  have hu : (u : ZMod q) = (2:ℕ) := ZMod.coe_unitOfCoprime ..
  rw [hu] at h
  push_cast
  exact h

/-- Complete copies inside the matched prefix satisfy the original prime-word period condition. -/
theorem rootGrid_prime_copies {a : ℤ} {n q P R : ℕ}
    (hq : 1 < q) (h₂ : q.Coprime 2) (ha : q.Coprime a.natAbs)
    (hclose : |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2)
    (hP : 0 < P) (hmod : 2^P ≡ 1 [MOD q]) (hR : R*P ≤ Nat.log 2 (2^n*q)) :
    ∀ j < R, ∀ i < P, rokickiDigit (n+j*P+i) = rokickiDigit (n+i) := by
  have hperiod (i j : ℕ) : rootGridDigit a q (i+j*P) = rootGridDigit a q i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, rootGridPeriodLaw_proof a q P (by omega) hP hmod, ih]
  intro j hj i hi
  have hji : j*P+i < Nat.log 2 (2^n*q) := by
    apply lt_of_lt_of_le _ hR
    have hstep := Nat.mul_le_mul_right P (Nat.succ_le_iff.mpr hj)
    rw [Nat.succ_mul] at hstep
    omega
  have hilt : i < Nat.log 2 (2^n*q) := by omega
  rw [Nat.add_assoc, rootGridPrefixLaw_proof a n q hq h₂ ha hclose _ hji,
    rootGridPrefixLaw_proof a n q hq h₂ ha hclose _ hilt, Nat.add_comm (j*P), hperiod]

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.rootGridPrefixLaw_proof
#print axioms RokickiConstant.Stammer.rootGridPeriodLaw_proof
#print axioms RokickiConstant.Stammer.rootGridFullPrefixLaw_proof
#print axioms RokickiConstant.Stammer.rootGrid_order_period
#print axioms RokickiConstant.Stammer.rootGrid_prime_copies
