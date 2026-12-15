/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedClusterTargets
import research.MixedSpacing

/-! # A common reduced denominator for a square of mixed returns -/

open Real
namespace RokickiConstant.MixedPower

def cellMultiplier (d i j : ℕ) : ℕ := ((2:ℤ)^i * 3^d - 3^j).natAbs

theorem cellMultiplier_congr {q d i j : ℕ} (h : q ∣ cellMultiplier d i j) :
    2^i * 3^d ≡ 3^j [MOD q] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]
  push_cast
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)

theorem cellMultiplier_pos {a : ℕ} (ha : 0 < a) (d b : ℕ) : 0 < cellMultiplier d a b := by
  by_contra! h
  have he := cellMultiplier_congr (show 2 ∣ cellMultiplier d a b by
    rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)
  have hd := (he.dvd_iff (dvd_refl 2)).mp (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
  exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem cell_approx {k n m i j d : ℕ} (hk : 0 < k)
    (h₀ : mixedCell k n m 0 d) (h : mixedCell k n m i j) :
    (cellMultiplier d i j : ℝ) ≤ (2:ℝ)^(3*k) ∧ ∃ z : ℤ,
      |cellMultiplier d i j * (2:ℝ)^n * rokickiConstant - z| ≤ 1 / (2:ℝ)^(5*k) := by
  have hd := Nat.pow_le_pow_right (by decide : 0 < 3) h₀.2.1
  have hj := Nat.pow_le_pow_right (by decide : 0 < 3) h.2.1
  have h₃ : (3:ℕ)^k ≤ 2^(2*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  constructor
  · have h₁ : (2:ℕ)^i * 3^d ≤ 2^(3*k) := by
      rw [show 3*k = k + 2*k by omega, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h.1) (hd.trans h₃)
    have h₂ := (hj.trans h₃).trans (Nat.pow_le_pow_right (by decide) (show 2*k ≤ 3*k by omega))
    suffices cellMultiplier d i j ≤ 2^(3*k) by exact_mod_cast this
    have he : cellMultiplier d i j = (((2^i*3^d:ℕ):ℤ)-((3^j:ℕ):ℤ)).natAbs := by
      simp [cellMultiplier]
    rw [he]
    generalize (2^i*3^d:ℕ) = u at h₁ ⊢
    generalize (3^j:ℕ) = v at h₂ ⊢
    omega
  · obtain ⟨z,hz⟩ := eliminate (n := n) (m := m) (a := i) (d := d) (e := j)
      hd hj h₀.2.2 h.2.2
    refine ⟨z,hz.trans ?_⟩
    have hu : 2 * ((3^k:ℕ):ℝ) ≤ 2^(3*k) := by
      norm_cast
      rw [show 3*k = k + 2*k by omega, pow_add]
      exact Nat.mul_le_mul (Nat.le_self_pow hk.ne' _) h₃
    rw [show 8*k = 3*k + 5*k by omega, pow_add]
    field_simp
    exact hu

theorem shared_den_dvd {A B : ℕ} {z w : ℤ} {x L r : ℝ}
    (ha : 0 < A) (hA : (A:ℝ) ≤ L) (hB : (B:ℝ) ≤ L) (hr : 2*L*r < 1)
    (hz : |A*x-z| ≤ r) (hw : |B*x-w| ≤ r) : (Rat.divInt z A).den ∣ B := by
  by_cases hb : B = 0
  · rw [hb]; exact dvd_zero _
  have he : z*(B:ℤ) = w*(A:ℤ) := by
    by_contra hn
    have h₁ : (1:ℝ) ≤ |(z:ℝ)*B-w*A| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
    rw [show (z:ℝ)*B-w*A = A*(B*x-w) - B*(A*x-z) by ring] at h₁
    have hu := h₁.trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)] at hu
    have h₂ := hu.trans (add_le_add (mul_le_mul hA hw (abs_nonneg _) ((Nat.cast_nonneg _).trans hA))
      (mul_le_mul hB hz (abs_nonneg _) ((Nat.cast_nonneg _).trans hB)))
    linarith
  have hq : Rat.divInt z A = Rat.divInt w B := by
    rw [Rat.divInt_eq_div,Rat.divInt_eq_div]
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast he)
  rw [hq]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd w B)

theorem reduced_ratio_error {A : ℕ} {z : ℤ} {x r : ℝ} (ha : 0 < A)
    (hz : |A*x-z| ≤ r) :
    |(Rat.divInt z A).den*x - (Rat.divInt z A).num| ≤ r := by
  let y := Rat.divInt z A
  have hd : y.den ≤ A := Nat.le_of_dvd ha (Int.natCast_dvd_natCast.mp (Rat.den_dvd z A))
  have he : (y.num:ℝ) * A = z * (y.den:ℝ) := by
    have h : (y.num:ℚ) / y.den = z / (A:ℚ) := by
      rw [Rat.num_div_den]; simp [y,Rat.divInt_eq_div]
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast y.den_pos.ne') (by positivity)).mp h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A by positivity)
  change A * |(y.den:ℝ)*x-y.num| ≤ _
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A), ← abs_mul,
    show (A:ℝ)*(y.den*x-y.num) = y.den*(A*x-z) by linear_combination -he,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y.den),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A)]
  exact mul_le_mul (by exact_mod_cast hd) hz (abs_nonneg _) (by positivity)

theorem cell_ratio {k n m d a b : ℕ} (hk : 0 < k)
    (h₀ : mixedCell k n m 0 d) (ha : 0 < a) (h : mixedCell k n m a b) :
    ∃ q : ℕ, 0 < q ∧ (∃ z : ℤ, |q*(2:ℝ)^n*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*k)) ∧
      ∀ i j : ℕ, mixedCell k n m i j → 2^i * 3^d ≡ 3^j [MOD q] := by
  obtain ⟨hA,z,hz⟩ := cell_approx hk h₀ h
  rw [mul_assoc] at hz
  have hp := cellMultiplier_pos ha d b
  let y := Rat.divInt z (cellMultiplier d a b)
  refine ⟨y.den,y.den_pos,⟨y.num, by rw [mul_assoc]; exact reduced_ratio_error hp hz⟩,?_⟩
  intro i j hij
  obtain ⟨hB,w,hw⟩ := cell_approx hk h₀ hij
  rw [mul_assoc] at hw
  apply cellMultiplier_congr
  refine shared_den_dvd hp hA hB ?_ hz hw
  rw [← pow_succ',mul_one_div,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end RokickiConstant.MixedPower
