/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootGridGrowthTargets
import research.RootAPTransfer
import research.RootGridPrefix

/-! # Reading a rational period in a quadratic approximation -/

open Filter Real Finset
open scoped Topology

namespace RokickiConstant.Stammer

/-- Complete rational periods cover at least half the matched block whenever
one period fits, and preserve that period's exact signed excess. -/
theorem rootGrid_macroscopic_copies {a : ℤ} {n q P L : ℕ}
    (hq : 1 < q) (hodd : q.Coprime 2) (ha : q.Coprime a.natAbs)
    (hlen : Nat.log 2 (2^n*q) = L) (hP : 0 < P) (hpL : P ≤ L)
    (hmod : 2^P ≡ 1 [MOD q])
    (hclose : |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2) :
    ∃ R : ℕ, R*P ≤ L ∧ L ≤ 2*(R*P) ∧ excess n P = gridExcess a q P ∧
      ∀ j < R, ∀ i < P, rokickiDigit (n+j*P+i) = rokickiDigit (n+i) := by
  have hm := rootGridPrefixLaw_proof a n q hq hodd ha hclose
  rw [hlen] at hm
  have hmatch : excess n P = gridExcess a q P := by
    unfold excess gridExcess
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [hm i (lt_of_lt_of_le (mem_range.mp hi) (by omega))]
  let R := L / P
  have hR : 0 < R := Nat.div_pos (by omega) hP
  have hend : R*P ≤ L := Nat.div_mul_le_self L P
  have hhalf : L ≤ 2*(R*P) := by
    have hr := Nat.mod_add_div L P
    have hrem := Nat.mod_lt L hP
    have hp := Nat.le_mul_of_pos_left P hR
    dsimp [R] at *
    rw [Nat.mul_comm P (L/P)] at hr
    omega
  have hcopies := rootGrid_prime_copies hq hodd ha hclose hP hmod (hlen.symm ▸ hend)
  exact ⟨R,hend,hhalf,hmatch,hcopies⟩

/-- Exact alignment followed by full copies transfers the discrepancy bound to the
odd part of the denominator, even when the period itself grows. -/
theorem rootOddPartBound_of_period (h : rootPeriodBound) : rootOddPartBound := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨16*C+1, by positivity, ?_⟩
  have hdouble : Tendsto (fun L : ℕ ↦ 2*L) atTop atTop :=
    tendsto_atTop_mono (fun L ↦ by omega : ∀ L : ℕ, L ≤ 2*L) tendsto_id
  filter_upwards [hdouble.eventually h, eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with L hL h₂ hlog
  intro a n q P hq hodd ha hlen hP hPq hmod hB hclose
  have hn : n ≤ L := by
    rw [← hlen]
    apply (Nat.le_log_iff_pow_le (by decide : 1<2) (by positivity)).2
    exact Nat.le_mul_of_pos_right _ (by omega)
  change 1 ≤ log (L : ℝ) at hlog
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let s := sqrt (log L) * log L
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le (by simpa using sqrt_le_sqrt hlog) hlog
  have hqr : (0:ℝ) ≤ q := Nat.cast_nonneg q
  change sqrt L ≤ (16*C+1) * q * s
  by_cases hpL : L < P
  · have hqn : (L:ℝ) ≤ q := by exact_mod_cast (by omega : L ≤ q)
    have hroot : sqrt L ≤ L := by
      have ht := sqrt_le_sqrt hLr
      simp only [sqrt_one] at ht
      nlinarith [sq_sqrt (Nat.cast_nonneg L), mul_nonneg (sub_nonneg.mpr ht) (sqrt_nonneg L)]
    nlinarith [mul_le_mul_of_nonneg_left hs hqr, mul_nonneg (mul_nonneg hC.le hqr) (by linarith : 0 ≤ s)]
  · obtain ⟨R,hend,hhalf,hmatch,hcopies⟩ :=
      rootGrid_macroscopic_copies hq hodd ha hlen hP (by omega) hmod hclose
    have hV := hL n P R (1/4) (by omega) (by
      push_cast
      have : (L:ℝ) ≤ 2*((R:ℝ)*P) := by exact_mod_cast hhalf
      linarith) hcopies
    have hb := one_le_abs_excess (hmatch.trans_ne hB)
    have hlog₂ : log ((2*L : ℕ):ℝ) ≤ 2*log L := by
      rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
      have := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast h₂ : (2:ℝ) ≤ L)
      linarith
    have hscale : sqrt (log ((2*L : ℕ):ℝ)) * log ((2*L : ℕ):ℝ) ≤ 4*s := by
      have hroot : sqrt (log ((2*L : ℕ):ℝ)) ≤ 2*sqrt (log L) := by
        calc
          _ ≤ sqrt (4*log L) := sqrt_le_sqrt (by linarith)
          _ = _ := by rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg 4]]
      calc
        _ ≤ (2*sqrt (log L))*(2*log L) := by gcongr
        _ = _ := by dsimp [s]; ring
    have hr := sqrt_le_sqrt (show (L:ℝ) ≤ ((2*L:ℕ):ℝ) by exact_mod_cast (by omega : L ≤ 2*L))
    have hleft : (1/4:ℝ)*sqrt L ≤ 1/4 * |excess n P| * sqrt ((2*L:ℕ):ℝ) := by
      calc
        _ ≤ 1/4 * sqrt ((2*L:ℕ):ℝ) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sqrt_nonneg (((2*L):ℕ):ℝ))]
    have hright : C * P * (sqrt (log ((2*L : ℕ):ℝ)) * log ((2*L : ℕ):ℝ)) ≤ C*q*(4*s) := by
      gcongr
    nlinarith [hleft.trans (hV.trans hright), mul_nonneg hqr (by linarith : 0 ≤ s)]

/-- The full growing odd-part restriction for the original prime digits under
the two fixed-modulus prime-counting bounds. -/
theorem rootOddPartBound_of_AP {main : ℕ → ℝ} (h : rootAPEstimate main) : rootOddPartBound :=
  rootOddPartBound_of_period (rootPeriodBound_of_AP h)

/-- A full period of odd length always has a nonzero excess, for every numerator. -/
theorem gridExcess_ne_zero_of_odd (a : ℤ) (q : ℕ) {P : ℕ} (hp : Odd P) :
    gridExcess a q P ≠ 0 := by
  intro hz
  have he : (2 : ℕ) * (∑ i ∈ range P, rootGridDigit a q i) = P := by
    exact_mod_cast sub_eq_zero.mp hz
  obtain ⟨k,hk⟩ := hp
  omega

/-- The order of two gives a canonical period no larger than the odd part itself. -/
theorem rootGrid_order_le {q : ℕ} (hq : 0 < q) (h₂ : q.Coprime 2) :
    orderOf (ZMod.unitOfCoprime 2 h₂.symm) ≤ q := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    _ ≤ Fintype.card (ZMod q)ˣ := orderOf_le_card_univ
    _ = q.totient := ZMod.card_units_eq_totient q
    _ ≤ q := Nat.totient_le q

/-- Every odd denominator of odd doubling order is covered, independently of the
numerator. The denominator may vary throughout the family. -/
theorem rootOddOrderBound_of_AP {main : ℕ → ℝ} (h : rootAPEstimate main) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ (a : ℤ) (n q : ℕ),
      1 < q → ∀ h₂ : q.Coprime 2, q.Coprime a.natAbs → Nat.log 2 (2^n*q) = L →
      Odd (orderOf (ZMod.unitOfCoprime 2 h₂.symm)) →
      |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2 →
      sqrt L ≤ C * q * (sqrt (log L) * log L) := by
  obtain ⟨C,hC,hb⟩ := rootOddPartBound_of_AP h
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with L hL a n q hq h₂ ha hlog hodd hclose
  have hp := rootGrid_order_period (by omega : 0 < q) h₂
  exact hL a n q _ hq h₂ ha hlog hp.1 (rootGrid_order_le (by omega) h₂) hp.2
    (gridExcess_ne_zero_of_odd a q hodd) hclose

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.rootPeriodBound_of_AP
#print axioms RokickiConstant.Stammer.rootOddPartBound_of_AP
#print axioms RokickiConstant.Stammer.rootOddOrderBound_of_AP
