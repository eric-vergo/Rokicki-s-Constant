/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagWindow
import research.PrimeTripleMoment

/-! # An unconditional lower bound for lag matches from measured shell energy -/

open Real Finset Filter
namespace RokickiConstant.MarkedMoments
open GapCarry PrimeTupleSelberg

namespace Lag

theorem width_bounds {n d : ℕ} (hl : 1 ≤ log n) (hd : 0 < d) :
    256 * (d : ℝ)^2 * log n ≤ lagWidth n d ∧
    (lagWidth n d : ℝ) ≤ 257 * (d : ℝ)^2 * log n := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h (n:=2)) hl
  unfold lagWidth
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hm])⟩

theorem width_pos {n d : ℕ} (hl : 1 ≤ log n) (hd : 0 < d) : 0 < lagWidth n d := by
  have ht : 0 < log n := by linarith
  exact Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) (width_bounds hl hd).1)

private theorem sum_forward :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d →
    ∑ i ∈ Ico n (2*n), 3 * (1 + (ahead i (lagWidth n d) : ℝ))^2 ≤ K * d^4 * n := by
  obtain ⟨C,hC,h⟩ := factorialMomentLaw_proof
  refine ⟨12 + 12*C*257^2,by positivity,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hn hn' hl d hd
  let H := lagWidth n d
  have hL : 0 < log n := lt_of_lt_of_le zero_lt_one hl
  have hv (i : ℕ) : ahead i H = futureCount (i+1) H := by
    simp only [ahead, futureCount, oddPrime, Nat.floor_natCast]; rfl
  have hsum := hn 1 hn' H (by positivity)
  have hb : (H : ℝ) / log n ≤ 257 * (d : ℝ)^2 := (div_le_iff₀ hL).mpr (width_bounds hl hd).2
  have ht := hsum.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hb 2) (by positivity))
  have h₀ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ h₀ (n:=4)) (Nat.cast_nonneg (α:=ℝ) n)
  let f (i : ℕ) : ℝ := futureCount (i+1) H
  refine le_trans (b := ∑ i ∈ Ico n (2*n), (12 + 12 * (f i * (f i - 1)))) ?_ ?_
  · refine sum_le_sum fun i _ ↦ ?_
    rw [show lagWidth n d = H from rfl,hv]
    unfold f
    nlinarith [sq_nonneg ((futureCount (i+1) H : ℝ)-1)]
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico,
      show 2*n-n=n by omega, ← mul_sum]
    unfold f
    linarith only [ht,hh]

private theorem energy_step {n d : ℕ} {K : ℝ} (hk : 0 < K) (hn : 0 < n) (hd : 0 < d)
    (hl : 1 ≤ log n) (hnd : 32*d^2 ≤ n)
    (hp : (oddPrime (2*n) : ℝ) ≤ 6 * n * log n)
    (hs : ∑ i ∈ Ico n (2*n), 3 * (1 + (ahead i (lagWidth n d) : ℝ))^2 ≤ K * d^4 * n)
    (he : (lagWidth n d : ℝ) * n / 4 ≤ shellEnergy n (lagWidth n d)) :
    1 / (256*K) * n ≤ (d:ℝ)^4 * lagMatches n d := by
  let H := lagWidth n d
  let T := 16 * K * (d:ℝ)^4
  have ht : 0 < T := by unfold T; positivity
  have hh : 0 < H := width_pos hl hd
  have hp' : (oddPrime (2*n) : ℝ) * (d:ℝ)^2 ≤ H * (n:ℝ) / 32 := by
    have h := mul_le_mul_of_nonneg_right (width_bounds hl hd).1 (Nat.cast_nonneg (α:=ℝ) n)
    have h' := mul_le_mul_of_nonneg_right hp (sq_nonneg (d:ℝ))
    have hL : 0 < log n := by linarith
    unfold H
    linarith only [h,h', show 0 ≤ (d:ℝ)^2 * n * log n by positivity]
  have hn' : (32:ℝ) * d^2 ≤ n := by exact_mod_cast hnd
  have h₁ : ((oddPrime (2*n):ℝ) + H) * d^2 ≤ H * (n:ℝ) / 16 := by
    linarith only [hp',mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α:=ℝ) H)]
  have h₂ := finite_bound n H d ht
  have hu : (n:ℝ) ≤ 16 * T * lagMatches n d := by
    apply le_of_mul_le_mul_left _ (show 0 < T * H by positivity)
    have h₃ : K * (d:ℝ)^4 * n = T * n / 16 := by unfold T; ring
    rw [h₃] at hs
    change (H:ℝ) * n / 4 ≤ shellEnergy n H at he
    change ∑ i ∈ Ico n (2*n), 3 * (1 + (ahead i H : ℝ))^2 ≤ T * n / 16 at hs
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ ht.le,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) H),mul_le_mul_of_nonneg_left he ht.le]
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  unfold T at hu
  linarith only [hu]

end Lag

theorem lagEnergyLaw_proof : lagEnergyLaw := by
  obtain ⟨K,hk,hs⟩ := Lag.sum_forward
  refine ⟨1/(256*K),by positivity,?_⟩
  filter_upwards [hs, prime_at_triple, eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n h hp hn hl d hd hnd he
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp' : oddPrime (2*n) ≤ allPrime (3*n) := hm.monotone (by omega : 2*n+1 ≤ 3*n)
  exact Lag.energy_step hk hn hd hl hnd ((Nat.cast_le.mpr hp').trans hp) (h d hd) he

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.lagEnergyLaw_proof
