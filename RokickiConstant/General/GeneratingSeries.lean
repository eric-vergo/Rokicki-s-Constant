/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Irrational
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # The generating function of the odd - prime residue digits -/

open Filter Topology Polynomial Finset

namespace RokickiConstant

/-- The coefficient of the first power is the bit attached to the prime three. -/
noncomputable def digitSeries (z : ℂ) : ℂ := ∑' k, (Real.rokickiDigit k : ℂ) * z ^ (k + 1)

/-- Evaluation inside the disk at an inverse integer base reads the digits in that base. -/
theorem digitSeries_inv_natCast (b : ℕ) :
    digitSeries (b : ℂ)⁻¹ = (Real.rokickiConstantBase b : ℂ) := by
  rw [digitSeries, Real.rokickiConstantBase, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  push_cast
  simp [div_eq_mul_inv]

private theorem frequently_rokickiDigit_eq_one : ∃ᶠ k in atTop, Real.rokickiDigit k = 1 := by
  by_contra! hz
  have hzero : ∀ᶠ k in atTop, Real.rokickiDigit k = 0 := hz.mono fun k hk ↦ by
    have := Real.rokickiDigit_le_one k
    omega
  apply Real.not_eventuallyPeriodic_rokickiDigit (p := 1) (by decide)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hzero
  exact eventually_atTop.mpr ⟨N, fun k hk ↦ (hN _ (by omega)).trans (hN _ hk).symm⟩

/-- The series converges absolutely precisely on the open unit disk. -/
theorem summable_digitSeries_iff (z : ℂ) :
    Summable (fun k ↦ (Real.rokickiDigit k : ℂ) * z ^ (k + 1)) ↔ ‖z‖ < 1 := by
  constructor
  · intro hs
    by_contra! hz
    have he := (hs.tendsto_atTop_zero.norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
    obtain ⟨k, hk, h₁⟩ := (frequently_rokickiDigit_eq_one.and_eventually he).exists
    simp only [hk, Nat.cast_one, one_mul, norm_pow] at h₁
    exact (not_lt_of_ge (one_le_pow₀ hz)) h₁
  · intro hz
    apply Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖z‖ ^ (k + 1))
    · exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hz)
    · intro k
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (by
        exact_mod_cast Real.rokickiDigit_le_one k)

/-- No quotient of rational polynomials represents the generating function on its disk. -/
theorem digitSeries_not_ratPolynomial_quotient (P Q : ℚ[X]) (hQ : Q ≠ 0) :
    ¬ ∀ z : ℂ, ‖z‖ < 1 →
      Q.eval₂ (Rat.castHom ℂ) z * digitSeries z = P.eval₂ (Rat.castHom ℂ) z := by
  intro heq
  let u (k : ℕ) : ℚ := ((k + 2 : ℕ) : ℚ)⁻¹
  have hu : Function.Injective u := by
    intro i j hij
    have he : ((i + 2 : ℕ) : ℚ) = ((j + 2 : ℕ) : ℚ) := inv_injective hij
    exact Nat.add_right_cancel (Nat.cast_injective he)
  apply hQ
  apply Q.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hu).mono
  rintro _ ⟨k, rfl⟩
  by_contra hroot
  have hv : Q.eval (u k) ≠ 0 := hroot
  have hz : ‖((k + 2 : ℕ) : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < k + 2 by omega))
  have h := heq _ hz
  rw [digitSeries_inv_natCast] at h
  have hcast : (Rat.castHom ℂ) (u k) = ((k + 2 : ℕ) : ℂ)⁻¹ := by simp [u]
  rw [← hcast, eval₂_at_apply, eval₂_at_apply] at h
  apply Real.irrational_rokickiConstantBase (b := k + 2) (by omega)
  refine ⟨P.eval (u k) / Q.eval (u k), ?_⟩
  apply Complex.ofReal_injective
  push_cast
  apply (div_eq_iff (by exact_mod_cast hv : ((Q.eval (u k) : ℚ) : ℂ) ≠ 0)).mpr
  simpa [mul_comm] using h.symm

/-- A binary sequence whose next digit is determined by a fixed window is eventually periodic. -/
theorem periodic_of_predictable_block (d : ℕ → ℕ) (hd : ∀ k, d k ≤ 1)
    (K D : ℕ) (step : ∀ i j, K ≤ i → K ≤ j → (∀ t < D, d (i + t) = d (j + t)) →
      d (i + D) = d (j + D)) : ∃ p > 0, Function.EventuallyPeriodic d p := by
  let block (n : ℕ) : Fin D → Fin 2 := fun t ↦ ⟨d (K + n + t), by have := hd (K + n + t); omega⟩
  obtain ⟨i, j, hij, hb⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := block) (t := Set.univ) (fun _ ↦ Set.mem_univ _) Set.finite_univ
  have he (t : ℕ) : d (K + i + t) = d (K + j + t) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t < D
      · exact congrArg Fin.val (congrFun hb ⟨t, ht⟩)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
        have hm := step (K + i + k) (K + j + k) (by omega) (by omega) (fun u hu ↦ by
          simpa only [Nat.add_assoc] using ih (k + u) (by omega))
        convert hm using 2 <;> omega
  refine ⟨j - i, by omega, eventually_atTop.mpr ⟨K + i, fun n hn ↦ ?_⟩⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show K + i + t + (j - i) = K + j + t by omega]
  exact (he t).symm

/-- The coefficients of a rational formal series with binary coefficients are eventually periodic.
The denominator has a nonzero constant term, so the last coefficient of each block is determined
by its predecessors. -/
theorem periodic_of_polynomial_mul_binarySeries (d : ℕ → ℕ) (hd : ∀ k, d k ≤ 1)
    (P Q : ℂ[X]) (hq : Q.coeff 0 ≠ 0)
    (heq : (Q : PowerSeries ℂ) * PowerSeries.mk (fun k ↦ (d k : ℂ)) = P) :
    ∃ p > 0, Function.EventuallyPeriodic d p := by
  let D := Q.natDegree
  have recurrence (n : ℕ) (hn : P.natDegree < n) (hD : D ≤ n) :
      (∑ k ∈ range D, Q.coeff (k + 1) * (d (n - (k + 1)) : ℂ)) +
        Q.coeff 0 * (d n : ℂ) = 0 := by
    have h := congrArg (PowerSeries.coeff (R := ℂ) n) heq
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, coeff_eq_zero_of_natDegree_lt hn] at h
    rw [sum_range_succ'] at h
    simp only [Nat.sub_zero] at h
    convert h using 2
    apply sum_subset (range_mono hD)
    intro k _ hk
    have hle : D ≤ k := Nat.le_of_not_gt fun hlt ↦ hk (mem_range.mpr hlt)
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hle), zero_mul]
  apply periodic_of_predictable_block d hd (P.natDegree + 1) D
  intro i j hi hj hwin
  have h₁ := recurrence (i + D) (by omega) (by omega)
  have h₂ := recurrence (j + D) (by omega) (by omega)
  have hsum : (∑ k ∈ range D, Q.coeff (k + 1) * (d (i + D - (k + 1)) : ℂ)) =
      ∑ k ∈ range D, Q.coeff (k + 1) * (d (j + D - (k + 1)) : ℂ) := by
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show i + D - (k + 1) = i + (D - (k + 1)) by omega,
        show j + D - (k + 1) = j + (D - (k + 1)) by omega, hwin _ (by omega)]
  rw [hsum] at h₁
  have he := add_left_cancel (h₁.trans h₂.symm)
  exact_mod_cast (mul_left_cancel₀ hq he)

/-- The Taylor coefficients, including the zero constant term. -/
noncomputable def digitSeriesCoeff : ℕ → ℕ
  | 0 => 0
  | n + 1 => Real.rokickiDigit n

/-- The Taylor series of the prime digits is not a rational formal power series over ℂ.
Every rational series regular at the origin admits a denominator with nonzero constant term. -/
theorem digitSeriesCoeff_not_rational (P Q : ℂ[X]) (hq : Q.coeff 0 ≠ 0) :
    (Q : PowerSeries ℂ) * PowerSeries.mk (fun k ↦ (digitSeriesCoeff k : ℂ)) ≠ P := by
  intro heq
  have hd : ∀ k, digitSeriesCoeff k ≤ 1 := by
    rintro (_ | k)
    · decide +revert
    · exact Real.rokickiDigit_le_one k
  obtain ⟨p, hp, h⟩ := periodic_of_polynomial_mul_binarySeries _ hd P Q hq heq
  apply Real.not_eventuallyPeriodic_rokickiDigit hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  simpa only [show n + 1 + p = n + p + 1 by omega, digitSeriesCoeff] using
    hN (n + 1) (by omega)

end RokickiConstant
