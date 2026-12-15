/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCap

/-! # Absorbing any fixed divisor power in the mean progression estimate -/

open Finset Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag.Band
open PrimeTupleSelberg GapCarry

private theorem power_cauchy (k : ℕ) {s : Finset ℕ} {E : ℕ → ℝ} (hp : ∀ m, 0 ≤ E m) :
    (∑ m ∈ s, (divisorsCount m:ℝ)^k * E m)^2 ≤
      (∑ m ∈ s, E m) * ∑ m ∈ s, (divisorsCount m:ℝ)^(2*k) * E m := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun m ↦ √(E m))
    (fun m ↦ (divisorsCount m:ℝ)^k * √(E m))
  have h₁ (m) : √(E m) * ((divisorsCount m:ℝ)^k * √(E m)) =
      (divisorsCount m:ℝ)^k * E m := by
    rw [mul_left_comm,Real.mul_self_sqrt (hp m)]
  have h₂ (m) : ((divisorsCount m:ℝ)^k * √(E m))^2 =
      (divisorsCount m:ℝ)^(2*k) * E m := by
    rw [mul_pow,Real.sq_sqrt (hp m),← pow_mul,Nat.mul_comm k]
  simp_rw [h₁,h₂,Real.sq_sqrt (hp _)] at h
  exact h

private noncomputable def budget (k n : ℕ) (V : ℝ) :=
  √(V * (8 * 2^(expCost k) * (log n)^(expCost k+1) * n))

theorem powerError_of_progressions (hb : lagProgressions) (k : ℕ) : powerError k := by
  obtain ⟨V,hv,hs⟩ := hb
  refine ⟨fun n ↦ budget k n (V n),?_,?_⟩
  · filter_upwards [hv,prime_at_triple,log_top.eventually_ge_atTop 1,eventually_gt_atTop 0]
      with n he hp hl hn
    have h : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hz : oddPrime (2*n) ≤ allPrime (3*n) := h.monotone (by omega : 2*n+1 ≤ 3*n)
    obtain ⟨E,hE,he,hu⟩ := he
    let G (m) := min (E m) (plainCap n m)
    have h₁ (m) : 0 ≤ G m :=
      le_min (hE m) (by unfold plainCap; have := zero_lt_one.trans_le hl; positivity)
    refine ⟨G,h₁,fun m hm a ha ↦ le_min (he m (sf_subset hm) a ha)
      (plain_cap hn hl ((Nat.cast_le.mpr hz).trans hp) hm a ha),?_⟩
    have h₂ : ∑ m ∈ squarefreeRange (cutoff n), G m ≤ V n :=
      (sum_le_sum (fun m _ ↦ min_le_left (E m) (plainCap n m))).trans
        ((sum_le_sum_of_subset_of_nonneg sf_subset (fun m _ _ ↦ hE m)).trans hu)
    apply Real.le_sqrt_of_sq_le
    exact (power_cauchy k h₁).trans (mul_le_mul h₂
      (cap_sum k hn hl (E := G) fun _ ↦ min_le_right ..)
      (sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (h₁ m))
      ((sum_nonneg fun m _ ↦ h₁ m).trans h₂))
  intro j
  have ht := ((hs (2*j+(expCost k+1))).const_mul (8*2^(expCost k))).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hv,log_top.eventually_ge_atTop 1,eventually_gt_atTop 0] with n he hl hn
  obtain ⟨E,hE,_,hu⟩ := he
  have hV := (sum_nonneg fun m _ ↦ hE m).trans hu
  have hp := zero_lt_one.trans_le hl
  change √(8*2^(expCost k) * ((log n)^(2*j+(expCost k+1)) * V n / n)) =
    (log n)^j * budget k n (V n) / n
  unfold budget
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),pow_add _ (2*j),← pow_mul]
  field_simp
  ring

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.powerError_of_progressions
