/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueSmoothPrefix
import research.MangoldtReciprocalWindow
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # A sub-cubic-root pointwise bound for the genuine least quadratic nonresidue -/

open Finset Real Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve
open QuadraticCharacterShift

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem pointwise_of_bracket {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 2^120 ≤ m) (hl : 1000 ≤ log m) (hlo : m^100 ≤ p) (hhi : p < (m+1)^100) :
    leastNonresidue p ≤ m^33 := by
  have hm1 : 1 < m := by omega
  have hn : m^51 < p := (Nat.pow_lt_pow_right hm1 (by decide : 51 < 100)).trans_le hlo
  have hH : m^50 ≤ p := (Nat.pow_le_pow_right (by omega) (by decide : 50 ≤ 100)).trans hlo
  by_contra! hbad
  let Q := (m^51+1).primesBelow \ (m^33+1).primesBelow
  have hrec := two_prime_windows hm1 hl
  have hfloor : ((∑ q ∈ Q, m^51 / q : ℕ) : ℝ) ≤ (m:ℝ)^51*(49/100) := by
    push_cast
    calc
      _ ≤ ∑ q ∈ Q, (m:ℝ)^51 / q := sum_le_sum fun q _ ↦ by
        have h : (((m^51 / q : ℕ) : ℝ)) ≤ ((m^51 : ℕ) : ℝ)/(q:ℝ) := Nat.cast_div_le
        simpa only [Nat.cast_pow] using h
      _ = (m:ℝ)^51 * ∑ q ∈ Q, (1 : ℝ)/q := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  have hbot := prefix_lower (k := m^33+1) hn hbad
  have hbot' : (m:ℝ)^51 - 2*((∑ q ∈ Q, m^51 / q : ℕ) : ℝ) ≤ (prefixSum p (m^51+1) : ℝ) := by
    exact_mod_cast hbot
  have htop := prefix_mul_le (H := m^50) hp (Nat.succ_le_iff.mpr hn) hH
  push_cast at htop
  have hm' : (2:ℝ)^120 ≤ m := by exact_mod_cast hm
  have hm2 : 1 ≤ (m : ℝ) := by exact_mod_cast hm1.le
  have hpp : (p : ℝ) ≤ (2*(m:ℝ))^100 := by
    have hrr : p ≤ (2*m)^100 := hhi.le.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hrr
  have hM : 1 ≤ (m:ℝ)^51 := one_le_pow₀ hm2
  have hrad : ((m:ℝ)^51+1)*m^50*p ≤ (m^50*(m:ℝ)^51/100)^2 := by
    calc
      _ ≤ (2*(m:ℝ)^51)*m^50*(2*m)^100 := by gcongr; linarith
      _ = 2^101*(m:ℝ)^201 := by ring
      _ ≤ (m/10000)*(m:ℝ)^201 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [hm']
      _ = _ := by ring
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hrad⟩
  have hsmall : (m:ℝ)^50*m^50 < m^50*m^51/100 := by
    have h := mul_lt_mul_of_pos_right (show (100:ℝ) < m by linarith only [hm'])
      (pow_pos (lt_of_lt_of_le zero_lt_one hm2) 100)
    nlinarith only [h]
  have hpos : 0 < (m:ℝ)^50 := by positivity
  have hlow : (m:ℝ)^51 / 50 ≤ (prefixSum p (m^51+1) : ℝ) := by linarith only [hfloor,hbot']
  have hlower := mul_le_mul_of_nonneg_left hlow hpos.le
  nlinarith only [hsmall,hs,htop,hlower]

/-- For every sufficiently large prime, its least nonsquare to power 100
is bounded by the 33rd power of the modulus. -/
theorem eventually_leastNonresidue_pow_le : ∀ᶠ p : ℕ in atTop,
    p.Prime → leastNonresidue p ^ 100 ≤ p ^ 33 := by
  have hroot : Tendsto (Nat.nthRoot 100) atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (b^100)] with p hp
    exact (Nat.le_nthRoot_iff (by decide : 100 ≠ 0)).2 hp
  have hlog : Tendsto (fun p : ℕ ↦ Real.log (Nat.nthRoot 100 p)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hroot)
  filter_upwards [hroot.eventually_ge_atTop (2^120), hlog.eventually_ge_atTop 1000,
    eventually_ge_atTop 3] with p hm hl hp hP
  let : Fact p.Prime := ⟨hP⟩
  have hfloor : (Nat.nthRoot 100 p)^100 ≤ p := Nat.pow_nthRoot_le (.inl (by decide))
  have h := pointwise_of_bracket (p := p) (by omega) hm hl hfloor
    (Nat.lt_pow_nthRoot_add_one (by decide) p)
  calc
    _ ≤ ((Nat.nthRoot 100 p)^33)^100 := Nat.pow_le_pow_left h _
    _ = ((Nat.nthRoot 100 p)^100)^33 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 33 100]
    _ ≤ _ := Nat.pow_le_pow_left hfloor _

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.eventually_leastNonresidue_pow_le
