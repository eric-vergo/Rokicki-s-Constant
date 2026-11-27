/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueWeightedLaw

/-! # Conditional mean on the event defining Rokicki's prime density -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve
open LeastNonresidueMeanTargets

/-- Mean on the odd prime moduli for which the least nonsquare is 3 modulo 4. -/
noncomputable def classThreeMean (X : ℕ) : ℝ :=
  let S := (range X).filter fun p ↦ p.Prime ∧ 2<p ∧ leastNonresidue p % 4 = 3
  (∑ p ∈ S, (leastNonresidue p:ℝ))/S.card

private def hit (q : ℕ) : ℝ := if q % 4 = 3 then 1 else 0

private theorem mass_three : (∑' t, hit (Nat.nth Nat.Prime t)/(2:ℝ)^(t+1)) = rokickiConstant/2 := by
  let w (t : ℕ) := hit (Nat.nth Nat.Prime t)/(2:ℝ)^(t+1)
  have hs : Summable w := by
    apply Summable.of_nonneg_of_le (fun t ↦ by dsimp [w,hit]; split_ifs <;> positivity)
      (fun t ↦ show w t ≤ (1/2:ℝ)^(t+1) by
        dsimp [w,hit]; rw [one_div_pow]; split_ifs <;> simp [one_div])
      ((summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one (x := (1/2:ℝ)) (by norm_num)))
  have hw (t : ℕ) : w (t+1) = ((rokickiDigit t:ℝ)/2^(t+1))/2 := by
    simp only [w,hit,rokickiDigit,pow_succ (2:ℝ) (t+1),div_div]
    split_ifs <;> simp
  change ∑' t, w t = _
  rw [hs.tsum_eq_zero_add,tsum_congr hw,tsum_div_const]
  norm_num [w,hit,Nat.nth_prime_zero_eq_two,rokickiConstant]

private theorem positive_mass : 0 < rokickiConstant := by
  have h := Real.summable_rokickiDigit_div_two_pow.le_tsum 0
    (fun n _ ↦ by positivity)
  have h₀ : Real.rokickiDigit 0 = 1 := Real.rokickiDigit_eq_one_iff.mpr (by
    change oddPrime 0 % 4 = 3; rw [oddPrime_zero])
  change 0 < ∑' n, (Real.rokickiDigit n:ℝ)/2^(n+1)
  calc
    _ < (Real.rokickiDigit 0:ℝ)/2^(0+1) := by norm_num [h₀]
    _ ≤ _ := h

/-- The normalizing probability on all odd prime moduli is ρ/2. The numerator
is the first-moment series restricted to primes congruent to three modulo four. -/
theorem tendsto_classThreeMean : Tendsto classThreeMean atTop (𝓝
    ((∑' t, (if Nat.nth Nat.Prime t % 4 = 3 then (Nat.nth Nat.Prime t:ℝ) else 0) /
      (2:ℝ)^(t+1)) / (rokickiConstant/2))) := by
  let g (q : ℕ) : ℝ := if q%4=3 then q else 0
  have hnum := tendsto_mean_statistic g (fun p _ ↦ by dsimp [g]; split_ifs <;> simp)
  have hden := tendsto_mean_statistic hit (fun p hp ↦ by
    unfold hit; split_ifs <;> simp [hp.one_le])
  rw [mass_three] at hden
  have H := hnum.div hden (by positivity [positive_mass])
  apply H.congr
  intro X
  let P := (range X).filter fun p ↦ p.Prime ∧ 2<p
  let S := P.filter (fun p ↦ leastNonresidue p%4=3)
  have he : S = (range X).filter (fun p ↦ p.Prime ∧ 2<p ∧ leastNonresidue p%4=3) := by
    ext p; simp [S,P,and_assoc]
  have hn : (∑ p ∈ P, g (leastNonresidue p)) = ∑ p ∈ S, (leastNonresidue p:ℝ) := by
    simp only [S,sum_filter,g]
  have hd : (∑ p ∈ P, hit (leastNonresidue p)) = S.card := by simp [hit,S]
  change ((∑ p ∈ P, g (leastNonresidue p)) / P.card) /
    ((∑ p ∈ P, hit (leastNonresidue p))/P.card) = _
  rw [hn,hd]
  unfold classThreeMean
  rw [← he]
  by_cases hp : P.card = 0
  · have hempty : P = ∅ := card_eq_zero.mp hp
    simp [S,hempty]
  · field_simp

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.tendsto_classThreeMean
