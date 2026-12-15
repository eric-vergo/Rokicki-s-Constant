/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighWitness
import research.PrimeLagBandLoss

/-! # No height loss when averaging pure multiplicities -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open PrimeTupleSelberg
variable {m H : ℕ}

private theorem dist_sum {H x : ℕ} (hx : x ∈ Ioc 0 H) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ y ∈ Ioc 0 H, (if x ≠ y then f (Nat.dist x y) else 0) ≤ 2 * ∑ v ∈ Ioc 0 H, f v := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have h (y) : (if x ≠ y then f (Nat.dist x y) else 0) =
      (if y < x then f (x-y) else 0) + if x < y then f (y-x) else 0 := by
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le,Nat.dist_eq_sub_of_le h.le]
    · simp [h]
    simp [h,h.ne',not_lt.mpr h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,← sum_filter,two_mul]
  refine add_le_add (sum_injection (fun y ↦ x-y) ?_ ?_ (fun v _ ↦ hf v) (fun _ _ ↦ le_rfl))
    (sum_injection (fun y ↦ y-x) ?_ ?_ (fun v _ ↦ hf v) (fun _ _ ↦ le_rfl))
  · intro y hy
    simp only [mem_filter,mem_Ioc] at hy ⊢
    omega
  · intro y hy z hz h
    change x-y = x-z at h
    simp only [mem_coe,mem_filter,mem_Ioc] at hy hz
    omega
  · intro y hy
    simp only [mem_filter,mem_Ioc] at hy ⊢
    omega
  intro y hy z hz h
  change y-x = z-x at h
  simp only [mem_coe,mem_filter,mem_Ioc] at hy hz
  omega

private theorem renew (H : ℕ) (i : Fin m) (f : (Fin m → ℕ) → ℝ) :
    H * ∑ x ∈ assignments m H, f x =
      ∑ x ∈ assignments m H, ∑ a ∈ Ioc 0 H, f (Function.update x i a) := by
  let S := assignments m H ×ˢ Ioc 0 H
  let τ (p : (Fin m → ℕ) × ℕ) := (Function.update p.1 i p.2,p.1 i)
  have hτ (p) : τ (τ p) = p := by simp [τ]
  have hs (p) (hp : p ∈ S) : τ p ∈ S := by
    obtain ⟨hx,ha⟩ := mem_product.mp hp
    have hu := Fintype.mem_piFinset.mp hx
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_,hu i⟩
    by_cases he : j = i
    · simpa [τ,he] using ha
    simpa [τ,he] using hu j
  have he : ∑ p ∈ S, f p.1 = ∑ p ∈ S, f (τ p).1 :=
    sum_bij' (fun p _ ↦ τ p) (fun p _ ↦ τ p) hs hs
      (fun p _ ↦ hτ p) (fun p _ ↦ hτ p) (fun p _ ↦ by rw [hτ])
  simpa only [S,sum_product,τ,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
    ← mul_sum] using he

private theorem witness_mean {C : ℝ} {k : ℕ} (hh : 1 ≤ H)
    (hc : 0 < C) (h : ∀ H : ℕ, ∑ x ∈ Ioc 0 H, tripleLoss x ^ k ≤ C * H)
    (u : Fin m × Fin m) :
    ∑ x ∈ assignments m H, tripleLoss (witness x u)^k ≤ 2*C*(H:ℝ)^m := by
  let f (x) := tripleLoss x ^ k
  have hp (x) : 0 ≤ f x := pow_nonneg (loss_nonneg _) _
  have hu (x) (hx : x ∈ assignments m H) :
      ∑ a ∈ Ioc 0 H, f (witness (Function.update x u.2 a) u) ≤ 2*(C*H) := by
    by_cases he : u.1 = u.2
    · simp only [witness,he,if_true,Function.update_self]
      exact (h H).trans (by linarith only [show 0 ≤ C*H by positivity])
    by_cases hk : k = 0
    · subst k
      simpa [f] using (h H).trans (by linarith only [show 0 ≤ C*H by positivity] : C*H ≤ 2*(C*H))
    have hb := dist_sum (Fintype.mem_piFinset.mp hx u.1) hp
    refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_left (h H) (by norm_num)))
    refine sum_le_sum fun a _ ↦ ?_
    simp only [witness,if_neg he,Function.update_of_ne he,Function.update_self]
    by_cases h₁ : x u.1 = a
    · simp [h₁,f,tripleLoss,hk]
    rw [if_pos h₁]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  rw [renew H u.2]
  refine (sum_le_sum hu).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,assignments,Fintype.card_piFinset,Nat.card_Ioc,Nat.sub_zero,
    prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  ring

theorem witnessLaw_proof (m k : ℕ) : witnessLaw m k := by
  obtain ⟨C,hc,h⟩ := lossMoments_proof (m*m*k)
  refine ⟨1+(m:ℝ)*m*(2*C),by positivity,fun H hh ↦ ?_⟩
  refine (sum_le_sum fun x hx ↦ witness_dominate hx k).trans ?_
  rw [sum_add_distrib,sum_comm (s := assignments m H) (t := univ)]
  refine (add_le_add le_rfl (sum_le_sum fun u _ ↦ witness_mean hh hc h u)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,assignments,Fintype.card_piFinset,Nat.card_Ioc,Nat.sub_zero,
    prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul]
  ring

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.witnessLaw_proof
