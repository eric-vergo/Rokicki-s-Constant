/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothMetricTargets
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # A summable weight for the numerator and denominator separately -/

open Finset
namespace RokickiConstant.MixedPower

noncomputable def factorCost (S : Finset ℕ) (κ r : ℝ) (n : ℕ) : ℝ :=
  (smoothPart S n : ℝ) ^ κ / (n : ℝ) ^ r

theorem factorCost_nonneg (S : Finset ℕ) (κ r : ℝ) : 0 ≤ factorCost S κ r := by
  intro n
  change 0 ≤ (_ : ℝ) ^ κ / (n : ℝ) ^ r
  positivity

private theorem split_smooth {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (n : ℕ) :
    smoothPart (insert p S) n = ordProj[p] n * smoothPart S (ordCompl[p] n) := by
  unfold smoothPart
  rw [prod_insert hp]
  congr 1
  refine prod_congr rfl fun q hq ↦ ?_
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne (show q ≠ p by rintro rfl; exact hp hq)]

private theorem split_cost {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (κ r : ℝ) (n : ℕ) :
    ((p : ℝ) ^ κ / (p : ℝ) ^ r) ^ (n.factorization p) *
      factorCost S κ r (ordCompl[p] n) = factorCost (insert p S) κ r n := by
  unfold factorCost
  rw [split_smooth hp, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), div_pow,
    div_mul_div_comm, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity), mul_comm κ, mul_comm r,
    Real.rpow_natCast_mul (by positivity), Real.rpow_natCast_mul (by positivity), Nat.cast_pow,
    ← Real.mul_rpow (z := r) (by positivity) (by positivity)]
  congr 2
  exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n p

/-- A p-series for the outside part and one geometric series per selected prime. -/
theorem factorCost_summable (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {κ r : ℝ} (hr : 1 < r) (hk : κ < r) : Summable (factorCost S κ r) := by
  induction S using Finset.induction_on with
  | empty =>
    refine (Real.summable_one_div_nat_rpow.mpr hr).congr fun n ↦ ?_
    simp [factorCost, smoothPart]
  | @insert p S hp ih =>
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hS p (mem_insert_self _ _)).one_lt
    have hg := summable_geometric_of_lt_one
      (show 0 ≤ (p : ℝ) ^ κ / (p : ℝ) ^ r by positivity)
      ((div_lt_one (by positivity)).mpr (Real.rpow_lt_rpow_of_exponent_lt hp' hk))
    have hb := ih fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hi : Function.Injective (fun n : ℕ ↦ (n.factorization p, ordCompl[p] n)) := by
      intro m n h
      have he := congrArg (fun x : ℕ × ℕ ↦ p ^ x.1 * x.2) h
      simpa only [Nat.ordProj_mul_ordCompl_eq_self] using he
    have h := (hg.mul_of_nonneg hb (fun n ↦ by simp only [Pi.zero_apply]; positivity)
      (factorCost_nonneg _ _ _)).comp_injective hi
    exact h.congr (split_cost hp κ r)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.factorCost_summable
