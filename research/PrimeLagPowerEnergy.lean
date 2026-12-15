/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCap
import research.PrimeLagWindowPower

/-! # Near-quadratic transfer from measured short-race energy -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments
open PrimeTupleSelberg GapCarry
namespace Lag

private theorem base_cost {n d : ℕ} (hl : 1 ≤ log n) (hd : 0 < d) (hnd : 32*d^2 ≤ n)
    (hp : (oddPrime (2*n) : ℝ) ≤ 6 * n * log n) :
    ((oddPrime (2*n):ℝ) + lagWidth n d) * d^2 ≤ lagWidth n d * (n:ℝ) / 16 := by
  have h₁ := mul_le_mul_of_nonneg_right (width_bounds hl hd).1 (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right hp (sq_nonneg (d:ℝ))
  have h₃ : (32:ℝ) * d^2 ≤ n := by exact_mod_cast hnd
  have hL : 0 < log n := by linarith
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) (lagWidth n d)),
    show 0 ≤ (d:ℝ)^2 * n * log n by positivity]

end Lag
open Lag

theorem lagPowerEnergyLaw_proof : lagPowerEnergyLaw := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk' : 0 < k := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : (0:ℝ)<2/ε).trans hk)
  have he := ((div_lt_iff₀ hε).mp hk).le
  obtain ⟨C,hC,hm⟩ := windowMoments_proof (k+1) (by omega)
  refine ⟨1/(16*(1+16*C)),by positivity,?_⟩
  filter_upwards [hm,prime_at_triple,eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hs hp hn hl d hd hnd hE
  let T := (1+16*C)*(d:ℝ)^(2+ε)
  have ht : 0 < T := by unfold T; positivity
  let H := lagWidth n d
  have hu := threshold_bound hC hd hk' he
  have hf : (oddPrime (2*n):ℝ) ≤ 6 * n * log n := by
    have h : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hp' : oddPrime (2*n) ≤ allPrime (3*n) := h.monotone (by omega : 2*n+1 ≤ 3*n)
    exact (Nat.cast_le.mpr hp').trans hp
  have ha := base_cost hl hd hnd hf
  have hh : ∑ x ∈ range (oddPrime (2*n) + H), ((window n H x).card : ℝ)^(k+2) ≤
      T^k * (H*n:ℝ) / 16 := by
    refine (hs d hd).trans ?_
    change 16*C*(d:ℝ)^(2*(k+1)) ≤ T^k at hu
    change C * H * n * (d:ℝ)^(2*(k+1)) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (H*n:ℝ) by positivity)]
  have hm' := count_of_energy n H d k ht (width_pos hl hd) ha hh hE
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  unfold T at hm'
  linarith only [hm']

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.lagPowerEnergyLaw_proof
