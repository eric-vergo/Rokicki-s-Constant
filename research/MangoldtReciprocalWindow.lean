/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic

/-! # Uniform bounds for the logarithmically weighted reciprocal Mangoldt sum -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction
namespace RokickiConstant.LeastNonresidueSieve

/-- Sum of the von Mangoldt weight divided by its argument through N. -/
noncomputable def weightedMass (N : ℕ) : ℝ := ∑ d ∈ range (N+1), vonMangoldt d / d

private theorem log_factorial_eq (N : ℕ) :
    Real.log N.factorial = ∑ d ∈ range (N+1), (N / d : ℕ) * vonMangoldt d := by
  rw [← sum_log_add_one_eq_log_factorial]
  have hd (i : ℕ) (hi : i ∈ range N) :
      Real.log (i+1 : ℕ) = ∑ d ∈ range (N+1), (if d ∣ i+1 then vonMangoldt d else 0) := by
    rw [← vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors,
      mem_filter, mem_range]
    exact ⟨fun h ↦ ⟨by have := Nat.le_of_dvd (Nat.succ_pos _) h.1; have := mem_range.mp hi; omega,h.1⟩,
      fun h ↦ ⟨h.2, by omega⟩⟩
  simp only [← Nat.cast_add_one]
  rw [sum_congr rfl hd,sum_comm]
  apply sum_congr rfl
  intro d hd
  simp only [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]

/-- The first Mertens estimate with a uniform additive error, proved via log(N!). -/
theorem weightedMass_bounds {N : ℕ} (hN : 0 < N) :
    Real.log N - 1 ≤ weightedMass N ∧ weightedMass N ≤ Real.log N + 2*(Real.log 4+4) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have htop (d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
  have hbot (d : ℕ) : (N : ℝ)/d ≤ ((N/d : ℕ) : ℝ) + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    · apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).2
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero hd)).le
  have hm : (N:ℝ) * weightedMass N = ∑ d ∈ range (N+1), ((N:ℝ)/d)*vonMangoldt d := by
    simp [weightedMass, mul_sum, div_eq_mul_inv, mul_comm, mul_assoc]
  have h₁ : Real.log N.factorial ≤ (N:ℝ)*weightedMass N := by
    rw [hm,log_factorial_eq]
    exact sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (htop d) vonMangoldt_nonneg
  have h₂ : (N:ℝ)*weightedMass N ≤ Real.log N.factorial + ∑ d ∈ range (N+1), vonMangoldt d := by
    rw [hm,log_factorial_eq,←sum_add_distrib]
    exact sum_le_sum fun d _ ↦ by
      simpa [add_mul] using mul_le_mul_of_nonneg_right (hbot d) (@vonMangoldt_nonneg d)
  have hlo := le_sum_log_nat (N := N)
  rw [sum_log_eq_log_factorial] at hlo
  have hup := sum_log_le' (x := (N:ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast,sum_log_eq_log_factorial] at hup
  have hv := Chebyshev.sum_range_vonMangoldt_le (N+1)
  push_cast at hv
  constructor
  · apply (le_of_mul_le_mul_left _ hN')
    nlinarith
  · have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have := mul_nonneg (sub_nonneg.mpr h1) (by positivity : (0:ℝ) ≤ Real.log 4 + 4)
    apply (le_of_mul_le_mul_left _ hN')
    nlinarith

/-- The reciprocal sum of primes in (A,B], bounded using two endpoint estimates. -/
theorem prime_reciprocal_window {A B : ℕ} (hA : 1 < A) (hAB : A ≤ B) :
    ∑ q ∈ (B+1).primesBelow \ (A+1).primesBelow, (1:ℝ)/q ≤
      (Real.log B - Real.log A + (2*(Real.log 4+4)+1)) / Real.log A := by
  let P := (B+1).primesBelow \ (A+1).primesBelow
  let I := range (B+1) \ range (A+1)
  have hp {q : ℕ} (hq : q ∈ P) : q.Prime ∧ A < q ∧ q ≤ B := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp hq
    obtain ⟨hqB,hprime⟩ := Nat.mem_primesBelow.mp h
    exact ⟨hprime, by
      by_contra! ht
      exact hn (Nat.mem_primesBelow.mpr ⟨by omega,hprime⟩),by omega⟩
  have hsub : P ⊆ I := by
    intro q hq
    obtain ⟨_,hl,hr⟩ := hp hq
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h ↦ by have := mem_range.mp h; omega⟩
  have hl := weightedMass_bounds (N := A) (by omega)
  have hr := weightedMass_bounds (N := B) (by omega)
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hA))).2
  change (∑ q ∈ P, _) * _ ≤ _
  calc
    _ = ∑ q ∈ P, Real.log A / q := by rw [sum_mul]; apply sum_congr rfl; intros; ring
    _ ≤ ∑ q ∈ P, vonMangoldt q / q := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [vonMangoldt_apply_prime (hp hq).1]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (by exact_mod_cast (hp hq).2.1.le)) (by positivity)
    _ ≤ ∑ q ∈ I, vonMangoldt q / q :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ div_nonneg vonMangoldt_nonneg (by positivity))
    _ = weightedMass B - weightedMass A := by
      dsimp only [I]
      rw [sum_sdiff_eq_sub (Finset.range_mono (by omega : A+1 ≤ B+1))]
      rfl
    _ ≤ _ := by linarith

/-- The two prime windows from m^33 to m^42 to m^51 leave a strict margin below one half. -/
theorem two_prime_windows {m : ℕ} (hm : 1 < m) (hlog : 1000 ≤ Real.log m) :
    ∑ q ∈ (m^51+1).primesBelow \ (m^33+1).primesBelow, (1:ℝ)/(q:ℕ) ≤ 49/100 := by
  have h₁ : m^33 ≤ m^42 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : m^42 ≤ m^51 := Nat.pow_le_pow_right (by omega) (by decide)
  have hA := prime_reciprocal_window (one_lt_pow₀ hm (by decide : 33 ≠ 0)) h₁
  have hB := prime_reciprocal_window (one_lt_pow₀ hm (by decide : 42 ≠ 0)) h₂
  simp only [Nat.cast_pow, Real.log_pow] at hA hB
  let P (j : ℕ) := (m^j+1).primesBelow
  have hsub {a b : ℕ} (h : m^a ≤ m^b) : P a ⊆ P b := Nat.primesBelow_mono (by omega)
  have he : ∑ q ∈ P 51 \ P 33, (1:ℝ)/q =
      (∑ q ∈ P 42 \ P 33, (1:ℝ)/q) + ∑ q ∈ P 51 \ P 42, (1:ℝ)/q := by
    rw [sum_sdiff_eq_sub (hsub (h₁.trans h₂)),sum_sdiff_eq_sub (hsub h₁),sum_sdiff_eq_sub (hsub h₂)]
    ring
  apply he.le.trans ((add_le_add hA hB).trans _)
  have hp : 0 < Real.log m := by linarith
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  field_simp [hp.ne']
  norm_num
  linarith

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.weightedMass_bounds
