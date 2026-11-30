/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarryTargets

/-! # The reduced denominator forces a lower bound after dyadic prime blocks -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem blockNumerator_add_gapTail (n L : ℕ) :
    (blockNumerator n L : ℝ) + gapTail (n+L) = 2^L * gapTail n := by
  induction L with
  | zero => simp [blockNumerator]
  | succ L ih =>
    have h := gapTail_succ (n+L)
    have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (n+L))).le
    simp only [blockNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm,
      pow_succ, Nat.add_succ] at *
    linarith

private theorem gapTail_pos (n : ℕ) : 0 < gapTail n := by
  have hn : 0 ≤ gapTail (n+1) := tsum_nonneg fun j ↦ by positivity
  have hg := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hc : (Nat.nth Nat.Prime n : ℝ) < Nat.nth Nat.Prime (n+1) := by exact_mod_cast hg
  linarith [gapTail_succ n]

/-- The reduced denominator of any rational full series clears every gap tail. -/
theorem integral_gapTail {q : ℚ} (h : (q : ℝ) = primeSeries) (n : ℕ) :
    ∃ z : ℤ, (q.den : ℝ) * gapTail n = z := by
  have he := two_pow_mul_primeSeries n
  rw [← h, Rat.cast_def] at he
  refine ⟨(2 : ℤ)^n*q.num - q.den*(primePrefix n + Nat.nth Nat.Prime n),?_⟩
  rw [gapTail_eq]
  field_simp at he
  push_cast
  linarith

theorem terminalResidueBound_proof : terminalResidueBound := by
  intro q h n L
  obtain ⟨z,hz⟩ := integral_gapTail h n
  let a := blockNumerator n L
  let d := 2^L
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : ((a % d : ℕ) : ℝ) + d * (a/d : ℕ) = a := by exact_mod_cast Nat.mod_add_div a d
  have hpow : (d : ℝ) = 2^L := by simp [d]
  have hgrid : (q.den : ℝ) * (gapTail (n+L) + (a % d : ℕ)) =
      (d : ℝ) * (z - (q.den : ℤ)*((a/d : ℕ) : ℤ) : ℤ) := by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [← hz]
    have hb := blockNumerator_add_gapTail n L
    change (a : ℝ) + gapTail (n+L) = _ at hb
    rw [← hpow] at hb
    linear_combination (q.den : ℝ) * hb + (q.den : ℝ) * hr
  have hpos : 0 < (q.den : ℝ) * (gapTail (n+L) + (a % d : ℕ)) :=
    mul_pos (by exact_mod_cast q.pos) (add_pos_of_pos_of_nonneg (gapTail_pos _) (by positivity))
  have hzpos : 0 < (z - (q.den : ℤ)*((a/d : ℕ) : ℤ) : ℤ) := by
    rw [hgrid] at hpos
    exact_mod_cast (pos_of_mul_pos_right hpos (by positivity : (0 : ℝ) ≤ d))
  have hone : (1 : ℝ) ≤ (z - (q.den : ℤ)*((a/d : ℕ) : ℤ) : ℤ) := by exact_mod_cast hzpos
  change (2 : ℝ)^L ≤ (q.den : ℝ) * (gapTail (n+L) + (a % d : ℕ))
  rw [hgrid,← hpow]
  nlinarith [show (0 : ℝ) ≤ d by positivity]

theorem blockNumerator_dvd (n L : ℕ)
    (h : ∀ j < L, 2^(j+1) ∣ Nat.nth Nat.Prime (n+j+1)-Nat.nth Nat.Prime (n+j)) :
    2^L ∣ blockNumerator n L := by
  induction L with
  | zero => simp [blockNumerator]
  | succ L ih =>
    rw [blockNumerator]
    apply dvd_add _ (h L (by omega))
    rw [pow_succ, mul_comm 2]
    exact mul_dvd_mul_right (ih (fun j hj ↦ h j (by omega))) _

theorem congruenceExitCriterion_proof : congruenceExitCriterion := by
  intro H ⟨q,hq⟩
  obtain ⟨n,L,hmod,hsmall⟩ := H q.den
  have he := terminalResidueBound_proof q hq n L
  rw [Nat.mod_eq_zero_of_dvd (blockNumerator_dvd n L hmod)] at he
  simp only [Nat.cast_zero,add_zero] at he
  exact hsmall.not_ge he

end RokickiConstant.GapCarry
