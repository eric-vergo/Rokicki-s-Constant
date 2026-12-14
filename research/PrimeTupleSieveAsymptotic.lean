/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Asymptotic normalization of a finite tuple sieve bound -/

open Filter Real
open scoped Topology

namespace RokickiConstant.PrimeTupleSelberg

/-- The finite inequality at the structured levels (Y=MN) and (Z=Y^r). -/
def FiniteAsymptoticBound (P : ℕ → ℕ) (r M : ℕ) : Prop :=
  ∀ X N : ℕ, 0 < N → ∃ G : ℝ, 1 ≤ G ∧ (Real.log ((N : ℝ) + 1) / M) ^ r / 2 ≤ G ∧
    (P X : ℝ) ≤ (((M * N) ^ r : ℕ) : ℝ) + 1 + X / G +
      ((((M * N) ^ r : ℕ) : ℝ) + 1) ^ 4 / G ^ 2

/-- Uniform normalization for any family of real counts satisfying the same
main term with an undivided fourth-power remainder. -/
theorem eventually_log_normalized_family {P : ℕ → ℝ → Prop} {r M : ℕ}
    (hr : 0 < r) (hM : 0 < M)
    (h : ∀ X N : ℕ, 0 < N → ∀ y : ℝ, P X y → ∃ G : ℝ, 1 ≤ G ∧
      (Real.log ((N : ℝ) + 1) / M) ^ r / 2 ≤ G ∧
      y ≤ (((M * N) ^ r : ℕ) : ℝ) + 1 + X / G + ((((M * N) ^ r : ℕ) : ℝ) + 1) ^ 4) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, P X y → y * Real.log X ^ r / X ≤ C := by
  let a : ℝ := 1 / (8 * r)
  let D : ℝ := (M : ℝ) ^ r + 1
  have hra : (0 : ℝ) < r := by exact_mod_cast hr
  have hMa : (0 : ℝ) < M := by exact_mod_cast hM
  have ha : 0 < a := by dsimp [a]; positivity
  have har : a * r = 1 / 8 := by dsimp [a]; field_simp
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsmall : Tendsto (fun X : ℕ ↦ Real.log X ^ r / (X : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (r : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨D + 2 * ((M : ℝ) / a) ^ r + D ^ 4, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with X hX hsmallX y hy
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans_le hx
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hx
  let N := ⌊(X : ℝ) ^ a⌋₊
  let Z : ℝ := (((M * N) ^ r : ℕ) : ℝ) + 1
  have hN : 0 < N := Nat.le_floor (by simpa using Real.one_le_rpow hx ha.le)
  obtain ⟨G, hG, hden, hcount⟩ := h X N hN y hy
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hNlo : (X : ℝ) ^ a < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNhi : (N : ℝ) ≤ (X : ℝ) ^ a := Nat.floor_le (by positivity)
  have hlogN : a * Real.log (X : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (by positivity) hNlo.le
  have hpowers : ((X : ℝ) ^ a) ^ r = (X : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, har]
  have hZ : Z ≤ D * (X : ℝ) ^ (1 / 8 : ℝ) := by
    have hmain : ((N : ℝ) ^ r) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← hpowers]
      gcongr
    have hone : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_le_rpow hx (by norm_num)
    dsimp [D, Z]
    push_cast
    rw [mul_pow, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) hone
  have hZhalf : Z ≤ D * (X : ℝ) ^ (1 / 2 : ℝ) :=
    hZ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hD)
  have hZ4 : Z ^ 4 ≤ D ^ 4 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (D * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hx0.le]
        norm_num
  have hloghalf : Real.log (X : ℝ) ^ r ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [one_mul] using
      (div_le_iff₀ (show 0 < (X : ℝ) ^ (1 / 2 : ℝ) by positivity)).mp hsmallX
  have hnormalize : (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ r / X ≤ 1 := by
    apply (div_le_iff₀ hx0).mpr
    rw [one_mul]
    calc
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hloghalf (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hmain : Real.log (X : ℝ) ^ r / G ≤ 2 * ((M : ℝ) / a) ^ r := by
    have hpow : ((a / M) * Real.log (X : ℝ)) ^ r ≤ 2 * G := by
      calc
        _ ≤ (Real.log ((N : ℝ) + 1) / M) ^ r := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hlogN hMa.le
        _ ≤ _ := by linarith
    rw [mul_pow] at hpow
    have he : ((a / M) ^ r) * ((M : ℝ) / a) ^ r = 1 := by
      rw [← mul_pow, show a / M * ((M : ℝ) / a) = 1 by field_simp, one_pow]
    have hu := mul_le_mul_of_nonneg_right hpow (show 0 ≤ ((M : ℝ) / a) ^ r by positivity)
    apply (div_le_iff₀ hG0).mpr
    calc
      Real.log (X : ℝ) ^ r =
          (a / M) ^ r * Real.log (X : ℝ) ^ r * ((M : ℝ) / a) ^ r := by
        rw [mul_right_comm, he, one_mul]
      _ ≤ 2 * G * ((M : ℝ) / a) ^ r := hu
      _ = _ := by ring
  change y ≤ Z + X / G + Z ^ 4 at hcount
  have htotal := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount (pow_nonneg hlog r)) hx0.le
  rw [add_mul, add_mul, add_div, add_div] at htotal
  have hmid : (X : ℝ) / G * Real.log (X : ℝ) ^ r / X =
      Real.log (X : ℝ) ^ r / G := by field_simp
  rw [hmid] at htotal
  have hnormalize_left (c : ℝ) (hc : 0 ≤ c) :
      c * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ r / X ≤ c := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_of_le_one_right hc hnormalize
  have hfirst := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hZhalf (pow_nonneg hlog r)) hx0.le).trans
      (hnormalize_left D hD)
  have hlast := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hZ4 (pow_nonneg hlog r)) hx0.le).trans
      (hnormalize_left (D ^ 4) (by positivity))
  exact htotal.trans (add_le_add (add_le_add hfirst hmain) hlast)

/-- A fixed positive tuple size and a finite bound on these levels give the
expected logarithmic normalization. -/
theorem eventually_log_normalized_le {P : ℕ → ℕ} {r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    (h : FiniteAsymptoticBound P r M) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, (P X : ℝ) * Real.log X ^ r / X ≤ C := by
  obtain ⟨C,hC⟩ := eventually_log_normalized_family (P := fun X y ↦ y = P X) hr hM (by
    intro X N hN y hy
    obtain ⟨G,hG,hlog,hcount⟩ := h X N hN
    exact ⟨G,hG,hlog,le_trans (hy.le.trans hcount) (add_le_add le_rfl
      (div_le_self (by positivity) (one_le_pow₀ hG)))⟩)
  exact ⟨C, hC.mono fun X hx ↦ hx _ rfl⟩

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.eventually_log_normalized_le
