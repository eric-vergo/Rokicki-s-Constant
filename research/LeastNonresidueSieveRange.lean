/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueSieve
import RokickiConstantPNT.LeastNonresidue
import Mathlib.Data.Nat.Choose.Bounds

/-! # A growing-threshold bound for the genuine least quadratic nonresidue -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve

open Classical in
private noncomputable def tests (y : ℕ) := (range y).filter fun q ↦ q.Prime ∧ q % 4 = 1

/-- The bound is simultaneous in the modulus height X for every sufficiently large
test threshold y. Its constant and the threshold for y depend only on the fixed r. -/
theorem eventually_exceptional_card_le (r : ℕ) : ∀ᶠ y : ℕ in atTop, ∀ X : ℕ,
    ((exceptional X y).card : ℝ) ≤
      X * r.factorial * (8 * log y / y)^r + (y : ℝ)^(2*r) := by
  classical
  have hd := PNT.hasPrimeDensity_mod (q := 4) (a := 1) (by decide) (by decide) (by decide)
  have he (y : ℕ) : PNT.primeCount (fun q ↦ q % 4 = 1) y = (tests y).card := by
    unfold PNT.primeCount tests
    apply congrArg Finset.card
    ext p
    simp
  unfold PNT.HasPrimeDensity at hd
  simp_rw [he] at hd
  have hbound := hd.eventually_const_lt (show (1/4 : ℝ) < 1 / (Nat.totient 4 : ℝ) by norm_num [show Nat.totient 4 = 2 by decide])
  have hsmall : Tendsto (fun y : ℕ ↦ log y / y) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hgrow := hsmall.eventually_lt_const (by positivity : (0:ℝ) < 1/(8*(r+1:ℝ)))
  filter_upwards [hbound, hgrow, eventually_ge_atTop 2] with y hcount hlog hy X
  have hy' : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hy1 : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have hl := Real.log_pos hy1
  have hcount' := (lt_div_iff₀ hy').mp hcount
  have hlog' := (div_lt_div_iff₀ hy' (by positivity : (0:ℝ) < 8*(r+1:ℝ))).mp hlog
  have hqr : 2*r ≤ (tests y).card := by
    by_contra! hn
    have hn' : ((tests y).card : ℝ) < 2*r := by exact_mod_cast hn
    nlinarith [mul_lt_mul_of_pos_right hn' hl]
  have hc := Nat.pow_le_choose (α := ℝ) r (tests y).card
  have hsub : r ≤ (tests y).card+1 := by omega
  have hmain : (y : ℝ) ≤ 8 * log y * (((tests y).card + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
    have hqr' : 2*(r:ℝ) ≤ (tests y).card := by exact_mod_cast hqr
    nlinarith [mul_nonneg (sub_nonneg.mpr hqr') hl.le]
  have hpow := pow_le_pow_left₀ hy'.le hmain r
  rw [mul_pow] at hpow
  have hfac : (0:ℝ) < r.factorial := by positivity
  have hchoose : (0:ℝ) < (tests y).card.choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ (tests y).card)
  have hN := exceptional_card_le_choose (X := X) (y := y) (r := r) (tests y) (by
    intro q hq
    obtain ⟨h, hp, hc⟩ := mem_filter.mp hq
    exact ⟨hp,hc,(mem_range.mp h).le⟩) (by omega)
  apply hN.trans (add_le_add_left _ _)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hchoose (pow_pos hy' r)]
  have hcp := (div_le_iff₀ hfac).mp hc
  calc
    _ ≤ (X : ℝ) * ((8 * log y)^r * (((tests y).card + 1 - r : ℕ) : ℝ)^r) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ (X : ℝ) * ((8 * log y)^r * (((tests y).card.choose r : ℝ) * r.factorial)) :=
      by gcongr
    _ = _ := by ring

/-- The unnormalized first moment in the dyadic interval (y,2y] of least
nonresidues. The cutoff X always refers to the height of the prime modulus. -/
noncomputable def dyadicMoment (X y : ℕ) : ℝ :=
  ∑ p ∈ (exceptional X y).filter (fun p ↦ leastNonresidue p ≤ 2*y), (leastNonresidue p : ℝ)

/-- First-moment control on a growing dyadic range, uniformly in the height cutoff. -/
theorem eventually_dyadicMoment_le (r : ℕ) : ∀ᶠ y : ℕ in atTop, ∀ X : ℕ,
    dyadicMoment X y ≤ 2*y*(X * r.factorial * (8*log y/y)^r + (y:ℝ)^(2*r)) := by
  filter_upwards [eventually_exceptional_card_le r] with y hy X
  let S := (exceptional X y).filter (fun p ↦ leastNonresidue p ≤ 2*y)
  calc
    _ ≤ ∑ _p ∈ S, (2*(y:ℝ)) := sum_le_sum fun _ hp ↦ by exact_mod_cast (mem_filter.mp hp).2
    _ = 2*y*S.card := by simp [mul_comm]
    _ ≤ 2*y*((exceptional X y).card : ℝ) := by
      gcongr
      exact filter_subset _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hy X) (by positivity)

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.eventually_exceptional_card_le
