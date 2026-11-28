/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicTwoKernel

/-! # The power class of two in higher dyadic cyclotomic fields -/

namespace RokickiConstant.DyadicNonresidue

private theorem fourth_root_of_pow {K : Type*} [Field K] {ζ a : K}
    {m : ℕ} [NeZero m] (hζ : IsPrimitiveRoot ζ (4 * m))
    (ha : a ^ (4 * m) = (2 : K) ^ m) (h₂ : (2 : K) ≠ 0) :
    ∃ b : K, b ^ 4 = 2 := by
  have hζ4 : IsPrimitiveRoot (ζ ^ 4) m := by
    simpa using hζ.pow_of_dvd (p := 4) (by decide) (dvd_mul_right 4 m)
  have hr : (a ^ 4 / 2) ^ m = 1 := by
    rw [div_pow, ← pow_mul, ha, div_self (pow_ne_zero _ h₂)]
  obtain ⟨i, _, hi⟩ := hζ4.eq_pow_of_pow_eq_one hr
  rw [← pow_mul, Nat.mul_comm] at hi
  have ha₀ : a ≠ 0 := by
    intro he
    rw [he, zero_pow (Nat.mul_ne_zero (by decide) (NeZero.ne m))] at ha
    exact pow_ne_zero _ h₂ ha.symm
  refine ⟨a / ζ ^ i, ?_⟩
  rw [div_pow, ← pow_mul, hi, div_div_cancel₀ (pow_ne_zero _ ha₀)]

/-- The order of two in the group of units modulo the specified powers. -/
noncomputable def twoPowerClassOrder (K : Type*) [Field K] [CharZero K] (n : ℕ) : ℕ :=
  orderOf (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range
    (Units.mk0 2 (by norm_num)))

set_option backward.isDefEq.respectTransparency false in
/-- At dyadic level at least eight, the order of the class of two is half the
radical exponent. -/
theorem orderOf_two_dyadic_powerClass (k : ℕ) (hk : 3 ≤ k) :
    twoPowerClassOrder (CyclotomicField (2 ^ k) ℚ) (2 ^ k) = 2 ^ (k - 1) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j + 3 := ⟨k-3, by omega⟩
  let K := CyclotomicField (2 ^ (j+3)) ℚ
  let : Algebra ℚ K := CyclotomicField.algebra (2 ^ (j+3)) ℚ
  let : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 ^ (j+3)} ℚ K
  let u : Kˣ := Units.mk0 2 (by norm_num)
  let φ := QuotientGroup.mk' (powMonoidHom (2 ^ (j+3)) : Kˣ →* Kˣ).range
  let ζ := IsCyclotomicExtension.zeta (2 ^ (j+3)) ℚ K
  have hζ : IsPrimitiveRoot ζ (2 ^ (j+3)) := IsCyclotomicExtension.zeta_spec _ ℚ K
  have hN : 2 ^ (j+3) = 4 * 2 ^ (j+1) := by rw [pow_succ, pow_succ]; ring
  have hN' : 2 ^ (j+3) = 2 ^ j * 8 := by rw [pow_add]; norm_num
  have h8 : IsPrimitiveRoot (ζ ^ (2 ^ j)) 8 := by
    have h := hζ.pow_of_dvd (p := 2^j) (by positivity)
      (by rw [hN']; exact dvd_mul_right _ _)
    have hd : 2 ^ (j+3) / 2 ^ j = 8 := by
      rw [hN', Nat.mul_div_cancel_left _ (by positivity)]
    exact hd ▸ h
  change orderOf (φ u) = 2 ^ (j+2)
  apply orderOf_eq_prime_pow (p := 2) (n := j+1)
  · intro h
    change (φ u) ^ (2 ^ (j+1)) = 1 at h
    rw [← map_pow] at h
    obtain ⟨a,ha⟩ := (QuotientGroup.eq_one_iff
      (N := (powMonoidHom (2 ^ (j+3)) : Kˣ →* Kˣ).range) _).mp h
    have ha' : (a : K) ^ (2 ^ (j+3)) = 2 ^ (2 ^ (j+1)) := congrArg Units.val ha
    have hζ' : IsPrimitiveRoot ζ (4 * 2 ^ (j+1)) := hN ▸ hζ
    have hA : (a : K) ^ (4 * 2 ^ (j+1)) = 2 ^ (2 ^ (j+1)) := hN ▸ ha'
    obtain ⟨b,hb⟩ := fourth_root_of_pow hζ' hA (by norm_num)
    exact fourth_ne_two_of_isAbelianGalois K b hb
  · change (φ u) ^ (2 ^ (j+2)) = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff
      (N := (powMonoidHom (2 ^ (j+3)) : Kˣ →* Kˣ).range) _).mpr
    let b := ζ ^ (2 ^ j) + (ζ ^ (2 ^ j))⁻¹
    have hb : b ^ 2 = 2 := square_add_inv_of_primitive_eighth_root h8
    have hb₀ : b ≠ 0 := by intro he; norm_num [he] at hb
    refine ⟨Units.mk0 b hb₀, Units.ext ?_⟩
    change b ^ (2 ^ (j+3)) = 2 ^ (2 ^ (j+2))
    have he : 2 ^ (j+3) = 2 * 2 ^ (j+2) := pow_succ' _ _
    calc
      _ = b ^ (2 * 2 ^ (j+2)) := congrArg (fun n : ℕ ↦ b ^ n) he
      _ = _ := by rw [pow_mul, hb]

end RokickiConstant.DyadicNonresidue

#print axioms RokickiConstant.DyadicNonresidue.orderOf_two_dyadic_powerClass
