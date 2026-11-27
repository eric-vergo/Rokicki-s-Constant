/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.Analysis.Real.OfDigits
import RokickiConstant.General.ErdosPrimeSeries

/-! # Residue-preserving replacements of the primes with a prescribed series value

Write `pₙ` for the zero-based primes, so `p₀ = 2`. Fix a modulus `M`, a prefix length `N` and a
binary digit stream `b₀, b₁, …`. The replacement sequence keeps `pₙ` for `n < N` and raises
`p_{N+j}` by `M (b₀ + ⋯ + bⱼ)`. Every consecutive gap is the prime gap or the prime gap plus `M`,
every term agrees with its prime modulo `M`, and the weighted series `∑ xₙ / 2ⁿ⁺¹` exceeds the
prime series by `2M y / 2ᴺ`, where `y = ∑ bⱼ / 2ʲ⁺¹`. Since every `y ∈ [0, 1]` has a binary
expansion, the attainable values fill a closed interval. With `M = 4`, `N = 1` and
`y = (4 − S) / 4` the replacement series sums to exactly four.

## Main results

* `RokickiConstant.ErdosResidueCountermodel.hasSum_raised`: the value of the replacement series.
* `RokickiConstant.ErdosResidueCountermodel.exists_of_mem_Icc`: every value of the closed interval
  is attained.
* `RokickiConstant.ErdosResidueCountermodel.exists_hasSum_four`: the replacement with value four,
  given the upper bound `S ≤ 4` for the prime series.
-/

open Finset

namespace RokickiConstant.ErdosResidueCountermodel

open ErdosPrimeSeries

/-- The digit stream `b` delayed so that its first digit sits at index `N`. -/
def delayed (N : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℕ := if N ≤ i then b (i - N) else 0

/-- The number of delayed digits at indices up to and including `n`. -/
def cumulative (N : ℕ) (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), delayed N b i

/-- The `n`th prime raised by `M` times the cumulative digit count. -/
noncomputable def raised (M N : ℕ) (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n + M * cumulative N b n

variable {M N : ℕ} {b : ℕ → ℕ}

theorem cumulative_succ (n : ℕ) :
    cumulative N b (n + 1) = cumulative N b n + delayed N b (n + 1) :=
  sum_range_succ ..

theorem cumulative_eq_zero {n : ℕ} (h : n < N) : cumulative N b n = 0 :=
  sum_eq_zero fun i hi ↦ by
    rw [Finset.mem_range] at hi
    simp only [delayed, ite_eq_right_iff]
    omega

theorem raised_eq_of_lt {n : ℕ} (h : n < N) : raised M N b n = Nat.nth Nat.Prime n := by
  simp [raised, cumulative_eq_zero h]

theorem raised_modEq (n : ℕ) : raised M N b n ≡ Nat.nth Nat.Prime n [MOD M] :=
  Nat.add_mul_mod_self_left ..

theorem raised_succ_sub (n : ℕ) :
    raised M N b (n + 1) - raised M N b n =
      Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n + M * delayed N b (n + 1) := by
  have h : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
  simp only [raised, cumulative_succ, mul_add]
  omega

theorem raised_strictMono : StrictMono (raised M N b) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  simp only [raised, cumulative_succ, mul_add]
  omega

/-- With binary digits, each gap is the prime gap or the prime gap plus `M`. -/
theorem raised_gap (hb : ∀ i, b i ≤ 1) (n : ℕ) :
    raised M N b (n + 1) - raised M N b n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ∨
      raised M N b (n + 1) - raised M N b n =
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n + M := by
  rw [raised_succ_sub]
  have : delayed N b (n + 1) ≤ 1 := by unfold delayed; split_ifs <;> simp [hb]
  interval_cases delayed N b (n + 1) <;> simp

/-- The weighted series of the delayed digits, shifted by `N` places. -/
theorem hasSum_delayed {y : ℝ} (hy : HasSum (fun j ↦ (b j : ℝ) / 2 ^ (j + 1)) y) :
    HasSum (fun i ↦ (delayed N b i : ℝ) / 2 ^ (i + 1)) (y / 2 ^ N) := by
  refine (hasSum_nat_add_iff' N).mp ?_
  rw [sum_eq_zero fun i hi ↦ by
    rw [Finset.mem_range] at hi
    simp [delayed, show ¬N ≤ i by omega], sub_zero]
  refine (hy.div_const (2 ^ N)).congr_fun fun j ↦ ?_
  simp only [delayed, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
  rw [div_div, ← pow_add]
  ring_nf

/-- Collecting each delayed digit over all later indices doubles its weight. -/
theorem hasSum_cumulative {y : ℝ}
    (hy : HasSum (fun j ↦ (b j : ℝ) / 2 ^ (j + 1)) y) :
    HasSum (fun n ↦ (cumulative N b n : ℝ) / 2 ^ (n + 1)) (2 * y / 2 ^ N) := by
  let f (i : ℕ) : ℝ := (delayed N b i : ℝ) / 2 ^ (i + 1)
  let g (m : ℕ) : ℝ := (1 / 2) ^ m
  have hf : HasSum f (y / 2 ^ N) := hasSum_delayed hy
  have hg : HasSum g 2 := hasSum_geometric_two
  have hfn : Summable fun i ↦ ‖f i‖ :=
    hf.summable.congr fun i ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hgn : Summable fun m ↦ ‖g m‖ :=
    hg.summable.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm
  have h := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at h
  rw [show 2 * y / 2 ^ N = y / 2 ^ N * 2 by ring]
  refine h.congr_fun fun n ↦ ?_
  simp only [cumulative, Nat.cast_sum, sum_div, f, g]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [Nat.add_sub_cancel_left, one_div_pow, show k + t + 1 = k + 1 + t by omega, pow_add]
  field_simp

/-- The value of the replacement series. -/
theorem hasSum_raised {y : ℝ} (hy : HasSum (fun j ↦ (b j : ℝ) / 2 ^ (j + 1)) y) :
    HasSum (fun n ↦ (raised M N b n : ℝ) / 2 ^ (n + 1))
      (primeSeries + 2 * M * y / 2 ^ N) := by
  convert hasSum_primeSeries.add ((hasSum_cumulative (N := N) hy).mul_left (M : ℝ)) using 1
  · funext n
    simp only [raised]
    push_cast
    ring
  · ring

/-- Every point of the unit interval is the value of a binary digit stream. -/
theorem exists_binary_hasSum {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    ∃ b : ℕ → ℕ, (∀ i, b i ≤ 1) ∧ HasSum (fun j ↦ (b j : ℝ) / 2 ^ (j + 1)) y := by
  obtain ⟨d, -, rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hy
  refine ⟨fun j ↦ d j, fun j ↦ Nat.lt_succ_iff.mp (d j).isLt, ?_⟩
  convert (Real.summable_ofDigitsTerm (digits := d)).hasSum using 1
  · funext j
    simp [Real.ofDigitsTerm, div_eq_mul_inv]
  · rfl

/-- Every value in the closed interval `[S, S + 2M / 2ᴺ]` is attained by a strictly increasing
sequence that keeps the first `N` primes, agrees with every prime modulo `M`, and raises each
prime gap by zero or `M`. -/
theorem exists_of_mem_Icc (M N : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ n < N, x n = Nat.nth Nat.Prime n) ∧
      (∀ n, x n ≡ Nat.nth Nat.Prime n [MOD M]) ∧
      HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) (primeSeries + 2 * M * y / 2 ^ N) ∧
      ∀ n, x (n + 1) - x n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ∨
        x (n + 1) - x n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n + M := by
  obtain ⟨b, hb, hy⟩ := exists_binary_hasSum hy
  exact ⟨raised M N b, raised_strictMono, fun n hn ↦ raised_eq_of_lt hn, raised_modEq,
    hasSum_raised hy, raised_gap hb⟩

theorem primeSeries_nonneg : 0 ≤ primeSeries :=
  tsum_nonneg fun n ↦ by positivity

/-- If the prime series is at most four, then keeping `p₀ = 2` and every residue modulo four,
with each gap raised by zero or four, the replacement series sums to exactly four. -/
theorem exists_hasSum_four (h : primeSeries ≤ 4) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ n < 1, x n = Nat.nth Nat.Prime n) ∧
      (∀ n, x n ≡ Nat.nth Nat.Prime n [MOD 4]) ∧
      HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) 4 ∧
      ∀ n, x (n + 1) - x n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ∨
        x (n + 1) - x n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n + 4 := by
  have h₀ := primeSeries_nonneg
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_of_mem_Icc 4 1 (y := (4 - primeSeries) / 4) ⟨by linarith, by linarith⟩
  refine ⟨x, h₁, h₂, h₃, ?_, h₅⟩
  convert h₄ using 1
  push_cast
  ring

end RokickiConstant.ErdosResidueCountermodel
