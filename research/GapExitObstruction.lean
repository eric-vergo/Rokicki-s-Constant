/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapExitObstructionTargets
import Mathlib.Data.Nat.Sqrt

/-! # A rational model retaining all fixed-modulus strings and their short spans -/

open Filter
namespace RokickiConstant.GapCarry
open ErdosResidueTargets

theorem rationalShortStringModel_proof : rationalShortStringModel := by
  intro N w hw htop
  let h (n : ℕ) := Nat.sqrt (w (n/2))
  have hh : Tendsto h atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    obtain ⟨m,hm⟩ := eventually_atTop.1 (htop.eventually_ge_atTop (k*k))
    filter_upwards [eventually_ge_atTop (2*m)] with n hn
    exact Nat.le_sqrt.mpr (hm _ (by omega))
  obtain ⟨q,x,hx,hv⟩ := exists_rational_translate (M := 4) (N := N) (by decide) hh 0
  refine ⟨q,x,hx.1,by simpa using hv,fun n ↦ (hx.2.1 n).1,hx.2.2,?_⟩
  intro K
  filter_upwards [htop.eventually_ge_atTop (K*K)] with n hn
  intro j hj
  have h₁ := hx.2.1 n
  have h₂ := hx.2.1 (n+j)
  have h₃ : h n ≤ Nat.sqrt (w n) := Nat.sqrt_le_sqrt (hw (by omega))
  have h₄ : h (n+j) ≤ Nat.sqrt (w n) := Nat.sqrt_le_sqrt (hw (by omega))
  have h₅ := hx.1.1.monotone (Nat.le_add_right n j)
  have h₆ := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right n j)
  change p n ≤ p (n+j) at h₆
  have h₇ : Nat.dist (x (n+j) - x n) (p (n+j)-p n) ≤ Nat.sqrt (w n) := by
    simp only [Nat.dist]
    omega
  exact (Nat.mul_le_mul (Nat.le_sqrt.mpr hn) h₇).trans (Nat.sqrt_le _)

/-- A rational weighted-sum model satisfies the short-span conclusion of a
positive-proportion congruent-string theorem whenever the primes satisfy it.
The implication holds simultaneously at every fixed length and precision. -/
theorem rationalModel_short_log_spans (N : ℕ) :
    ∃ (q : ℚ) (x : ℕ → ℕ), preserves x 4 N ∧ hasValue x q ∧
      (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ p n [MOD m]) ∧
      ∀ (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j ≤ n,
        ((p (n+j)-p n : ℕ) : ℝ) ≤ ε/2 * Real.log (p n) →
        ((x (n+j)-x n : ℕ) : ℝ) ≤ ε * Real.log (x n) := by
  let w (n : ℕ) := ⌊Real.log (p n)⌋₊
  have hp := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpos (n : ℕ) : 0 < (p n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime n).pos
  have hw : Monotone w := fun _ _ hij ↦ Nat.floor_mono
    (Real.log_le_log (hpos _) (by exact_mod_cast hp.monotone hij))
  have ht : Tendsto w atTop atTop := tendsto_nat_floor_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop))
  obtain ⟨q,x,hp₀,hq,hge,hm,hs⟩ := rationalShortStringModel_proof N w hw ht
  refine ⟨q,x,hp₀,hq,hm,?_⟩
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  have hK' : (2 : ℝ) < ε*K := by
    simpa only [mul_comm] using (div_lt_iff₀ he).mp hK
  filter_upwards [hs K] with n hn
  intro j hj hsmall
  let a := x (n+j)-x n
  let b := p (n+j)-p n
  have hl : 0 ≤ Real.log (p n) := Real.log_nonneg
    (by exact_mod_cast (Nat.prime_nth_prime n).one_lt.le)
  have hlog := Real.log_le_log (hpos n) (show (p n : ℝ) ≤ x n by exact_mod_cast hge n)
  have hdiff : (K : ℝ) * (Nat.dist a b : ℝ) ≤ w n := by exact_mod_cast hn j hj
  have hwle : (w n : ℝ) ≤ Real.log (p n) := Nat.floor_le hl
  have hdist : a ≤ b + Nat.dist a b := by simp only [Nat.dist]; omega
  have ha : (a : ℝ) ≤ b + (Nat.dist a b : ℝ) := by exact_mod_cast hdist
  have hb : (b : ℝ) ≤ ε/2*Real.log (p n) := hsmall
  have hf : 2*(Nat.dist a b : ℝ) ≤ ε * Real.log (p n) := by
    nlinarith [mul_le_mul_of_nonneg_left (hdiff.trans hwle) he.le,
      mul_le_mul_of_nonneg_right hK'.le (by positivity : (0 : ℝ) ≤ Nat.dist a b)]
  change (a : ℝ) ≤ ε * Real.log (x n)
  nlinarith [mul_le_mul_of_nonneg_left hlog he.le]

end RokickiConstant.GapCarry
