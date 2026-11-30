/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries

/-! # A quadratic bound for the infinite tail after any finite prime prefix -/

open Finset Real
namespace RokickiConstant.ErdosPrimeSeries

/-- The interval after retaining the initial prime and the first N odd primes. -/
theorem primeSeries_sub_prefix (N : ℕ) :
    primeSeries -
      (∑ n ∈ range (N + 1), (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)) ∈
      Set.Ioc 0 (16 * (((N : ℝ) + 4) ^ 2 + 2 * (N + 4) + 3) / 2 ^ (N + 1)) := by
  let f (n : ℕ) : ℝ := (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)
  let C : ℝ := N + 4
  let r : ℝ := 1 / 2
  have hr : ‖r‖ < 1 := by norm_num [r]
  have h₀ : HasSum (fun i : ℕ ↦ r ^ i) 2 := by
    have ht := hasSum_geometric_of_lt_one (r := r) (by norm_num [r]) (by norm_num [r])
    rwa [show (1 - r)⁻¹ = 2 by norm_num [r]] at ht
  have h₁ : HasSum (fun i : ℕ ↦ (i : ℝ) * r ^ i) 2 := by
    have ht := hasSum_coe_mul_geometric_of_norm_lt_one hr
    have he : r / (1 - r) ^ 2 = 2 := by norm_num [r]
    rwa [he] at ht
  let a (i : ℕ) := (i : ℝ) ^ 2 * r ^ i
  have hsa : Summable a := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hh := ((hsa.hasSum.add (h₁.mul_left 2)).add h₀).mul_left r
  have hshift : HasSum (fun i ↦ a (i + 1)) (r * ((∑' i, a i) + 2 * 2 + 2)) := by
    apply hh.congr_fun
    intro i
    dsimp [a]
    push_cast
    rw [pow_succ r]
    ring
  have ht := (hasSum_nat_add_iff (f := a) 1).mp hshift
  have ht' := hsa.hasSum.unique ht
  have hz : a 0 = 0 := by simp [a]
  rw [Finset.sum_range_one, hz, add_zero] at ht'
  have h₂ : HasSum a 6 := by
    have he : (∑' i, a i) = 6 := by change _ = (1 / 2 : ℝ) * _ at ht'; linarith
    exact he ▸ hsa.hasSum
  let g (i : ℕ) : ℝ := (16 / 2 ^ (N + 2)) * ((i : ℝ) + C) ^ 2 * r ^ i
  have hg : HasSum g (16 * (C ^ 2 + 2 * C + 3) / 2 ^ (N + 1)) := by
    have ht := ((h₂.add (h₁.mul_left (2 * C))).add (h₀.mul_left (C ^ 2))).mul_left
      (16 / 2 ^ (N + 2))
    have he : 16 / 2 ^ (N + 2) * (6 + 2 * C * 2 + C ^ 2 * 2) =
        16 * (C ^ 2 + 2 * C + 3) / 2 ^ (N + 1) := by rw [pow_succ (2:ℝ) (N + 1)]; ring
    rw [he] at ht
    apply ht.congr_fun
    intro i
    dsimp [a,g]
    ring
  have hle (i : ℕ) : f (i + (N + 1)) ≤ g i := by
    have h := oddPrime_le_sq (i + N)
    push_cast at h
    have hp : Nat.nth Nat.Prime (i + (N + 1)) = oddPrime (i + N) := by
      simp [oddPrime, Nat.add_assoc]
    simp only [f, hp, g, C, r, one_div_pow]
    rw [show i + (N + 1) + 1 = (N + 2) + i by omega, pow_add]
    field_simp
    linarith
  have ht : Summable fun i : ℕ ↦ f (i + (N + 1)) :=
    Summable.of_nonneg_of_le (fun i ↦ by dsimp [f]; positivity) hle hg.summable
  have hpos := ht.tsum_pos (fun i ↦ by dsimp [f]; positivity) 0
    (by
      dsimp [f]
      positivity [Nat.Prime.pos (Nat.prime_nth_prime (0 + (N + 1)))])
  have hhi := ht.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at hhi
  have hs := ((summable_nat_add_iff (N + 1)).1 ht).sum_add_tsum_nat_add (N + 1)
  change (∑' n, f n) - (∑ n ∈ range (N + 1), f n) ∈ _
  rw [← hs, add_sub_cancel_left]
  exact ⟨hpos, hhi⟩

end RokickiConstant.ErdosPrimeSeries
