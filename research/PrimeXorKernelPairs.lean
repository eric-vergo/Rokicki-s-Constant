/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelTargets
import research.PrimePairUniform
import research.PrimePairLoss
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # A linear bound in the radius, simultaneously at all physical scales -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open MarkedMoments PrimeTupleSelberg PNT

theorem distance_nonneg (N m n : ℕ) : 0 ≤ distance N m n := by unfold distance; positivity

theorem distance_le {N m n B : ℕ} :
    distance N m n ≤ B ↔ oddPrime n - oddPrime m ≤ B * depth N := by
  have hl : 0 < depth N := Nat.succ_pos _
  rw [distance,div_le_iff₀ (by positivity)]
  norm_cast

private theorem close_pairs (N B : ℕ) :
    (∑ n ∈ range N, ∑ m ∈ range n, if distance N m n ≤ B then (1:ℝ) else 0) ≤
      ((∑ d ∈ Ioc 0 (B * depth N),
        primeCount (fun p ↦ (p+d).Prime) (oddPrime N) : ℕ) : ℝ) := by
  classical
  simp only [sum_boole,← Nat.cast_sum, Nat.cast_le,primeCount,← card_sigma (σ := fun _ ↦ ℕ)]
  refine card_le_card_of_injOn (fun x ↦
    ⟨oddPrime x.1 - oddPrime x.2, oddPrime x.2⟩) ?_ ?_
  · rintro ⟨n,m⟩ h
    simp only [mem_coe,mem_sigma,mem_filter,mem_range,mem_Ioc] at h ⊢
    have hp := oddPrime_strictMono h.2.1
    refine ⟨⟨by omega,distance_le.mp h.2.2⟩,oddPrime_strictMono (h.2.1.trans h.1),
      prime_oddPrime _,?_⟩
    rw [Nat.add_sub_of_le hp.le]
    exact prime_oddPrime _
  · rintro ⟨n,m⟩ h ⟨l,k⟩ h' he
    simp only [mem_coe,mem_sigma,mem_filter,mem_range] at h h'
    have hm : oddPrime m = oddPrime k := congrArg (fun x ↦ x.2) he
    obtain rfl := oddPrime_strictMono.injective hm
    have hn : oddPrime n - oddPrime m = oddPrime l - oddPrime m := congrArg Sigma.fst he
    have := oddPrime_strictMono h.2.1
    have := oddPrime_strictMono h'.2.1
    obtain rfl := oddPrime_strictMono.injective (show oddPrime n = oddPrime l by omega)
    rfl

theorem cumulativePairLaw_proof : cumulativePairLaw := by
  obtain ⟨C,hc,hu⟩ := uniformPairLaw_proof
  obtain ⟨A,ha,hl⟩ := pairLossLaw_proof
  let L := 2/log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C*64*A*L^2,by positivity,?_⟩
  filter_upwards [guard_le, oddPrime_strictMono.tendsto_atTop.eventually hu,
    eventually_ge_atTop 2] with N hg hp hn B
  have hlN : log 2 ≤ log N := log_le_log (by positivity) (by exact_mod_cast hn)
  have hlog := h2.trans_le hlN
  have hs : (Nat.log 2 N : ℝ) + 1 ≤ L * log N := by
    have h := natLog_le_logb N 2
    rw [logb,Nat.cast_ofNat] at h
    unfold L
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    linarith [(le_div_iff₀ h2).mp h]
  have hx : (oddPrime N : ℝ) ≤ 32 * N * (L * log N) := by
    refine (Nat.cast_le.mpr hg).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  let H := B * depth N
  have hH : (H : ℝ) ≤ B * (L * log N) := by
    unfold H depth
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have he : log N ≤ log (oddPrime N) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (oddPrime_strictMono.id_le _))
  have hsq : √(H:ℝ) ≤ H := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) H
  have hb : ∑ d ∈ Ioc 0 H, pairLoss d ≤ A * (2 * (B * (L * log N))) := by
    refine (hl 0 H (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
    rw [Nat.sub_zero]
    linarith only [hsq,hH]
  refine (close_pairs N B).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ 2 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le he 2) (by positivity)).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum fun d hd ↦ hp d (mem_Ioc.mp hd).1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le)
    (by positivity)).trans_eq ?_
  ring

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.cumulativePairLaw_proof
