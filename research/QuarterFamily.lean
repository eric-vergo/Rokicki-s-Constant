/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarterFamilyTargets

/-! # Injective families of primitive characters for the centered race -/

open Finset Real DirichletCharacter
namespace RokickiConstant.MarkedMoments

private noncomputable abbrev quarter : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem lift_mul_apply {a b : ℕ} (χ : DirichletCharacter ℂ a)
    (ψ : DirichletCharacter ℂ b) (p : ℤ) :
    (changeLevel (a.dvd_mul_left b) χ * changeLevel (b.dvd_mul_right a) ψ) p =
      χ p * ψ p := by
  by_cases h : IsCoprime p ↑(b * a)
  · rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h,
      changeLevel_eq_cast_of_dvd' _ _ h]
  rw [(apply_eq_zero_iff _ _).mpr h]
  rw [Nat.cast_mul, IsCoprime.mul_right_iff] at h
  rcases not_and_or.mp h with hb | ha
  · rw [(apply_eq_zero_iff ψ _).mpr hb, mul_zero]
  · rw [(apply_eq_zero_iff χ _).mpr ha, zero_mul]

theorem quarterEvaluation_proof : quarterEvaluation := by
  intro ℓ p χ
  simpa only [Int.cast_natCast, quarterTwist, quarter, MulChar.ringHomComp_apply, Int.coe_castRingHom] using
    lift_mul_apply χ quarter (p : ℤ)

private theorem quarter_primitive : quarter.IsPrimitive := by
  by_contra h
  have hd : quarter.conductor ∣ 2 := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp
      quarter.conductor_dvd_level
    change quarter.conductor ≠ 4 at h
    interval_cases k <;> norm_num at he <;> rw [he] <;> norm_num
    contradiction
  have h₃ := quarter.primitiveCharacter_apply_of_isCoprime
    (show IsCoprime (3 : ℤ) ↑(4 : ℕ) from Nat.Coprime.isCoprime (m := 3) (by decide))
  have he : (3 : ZMod quarter.conductor) = 1 := by
    have ht := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    norm_num at ht
    calc
      (3 : ZMod quarter.conductor) = 2 + 1 := by norm_num
      _ = 1 := by rw [ht, zero_add]
  push_cast at h₃
  rw [he, map_one] at h₃
  norm_num [quarter] at h₃

private theorem factor_dvd_conductor {d : ℕ} (χ ψ : DirichletCharacter ℂ d)
    (hc : χ.conductor.Coprime ψ.conductor) :
    χ.conductor ∣ (χ * ψ).conductor := by
  have h := conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  rw [mul_inv_cancel_right, conductor_inv] at h
  exact hc.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ _))

theorem active_primitive {ℓ : ℕ} (hp : ℓ.Prime) (χ : ActiveCharacter ℓ) :
    χ.val.IsPrimitive := by
  let : NeZero ℓ := ⟨hp.ne_zero⟩
  exact ((Nat.dvd_prime hp).mp χ.val.conductor_dvd_level).resolve_left
    (mt eq_one_iff_conductor_eq_one.mpr χ.property)

theorem quarterTwist_primitive {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 2 < ℓ) (χ : ActiveCharacter ℓ) :
    (quarterTwist χ.val).IsPrimitive := by
  let : NeZero ℓ := ⟨hp.ne_zero⟩
  have hc : Nat.Coprime 4 ℓ :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hℓ.ne).pow_left 2
  let α := changeLevel (ℓ.dvd_mul_left 4) χ.val
  let β := changeLevel (Nat.dvd_mul_right 4 ℓ) quarter
  have ha : α.conductor = ℓ := (conductor_changeLevel ..).trans (active_primitive hp χ)
  have hb : β.conductor = 4 := (conductor_changeLevel ..).trans quarter_primitive
  have hcop : β.conductor.Coprime α.conductor := by rwa [ha, hb]
  apply Nat.dvd_antisymm (conductor_dvd_level _)
  change 4 * ℓ ∣ (α * β).conductor
  apply hc.mul_dvd_of_dvd_of_dvd
  · simpa only [mul_comm β α, hb] using factor_dvd_conductor β α hcop
  · simpa only [ha] using factor_dvd_conductor α β hcop.symm

private theorem mass_le {ℓ d : ℕ} (X Z : ℕ) [Fintype (ActiveCharacter ℓ)]
    (f : ActiveCharacter ℓ → DirichletCharacter ℂ d)
    (hp : ∀ χ, (f χ).IsPrimitive) (hi : Function.Injective f) :
    (∑ χ : ActiveCharacter ℓ, ‖primeTwist X Z (f χ)‖) ≤
      primitiveMass (fun _ χ ↦ ‖primeTwist X Z χ‖) d := by
  let : Fintype {χ : DirichletCharacter ℂ d // χ.IsPrimitive} := Fintype.ofFinite _
  let e : ActiveCharacter ℓ ↪ {χ : DirichletCharacter ℂ d // χ.IsPrimitive} :=
    ⟨fun χ ↦ ⟨f χ, hp χ⟩, fun _ _ he ↦ hi (congrArg Subtype.val he)⟩
  let g := fun χ : {χ : DirichletCharacter ℂ d // χ.IsPrimitive} ↦ ‖primeTwist X Z χ.val‖
  change ∑ χ, g (e χ) ≤ _
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ norm_nonneg _)

private theorem quarterMass_le (X Z : ℕ) {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 2 < ℓ) :
    quarterMass X Z ℓ ≤
      primitiveMass (fun _ χ ↦ ‖primeTwist X Z χ‖) ℓ +
      primitiveMass (fun _ χ ↦ ‖primeTwist X Z χ‖) (4 * ℓ) := by
  let : NeZero ℓ := ⟨hp.ne_zero⟩
  let : Fintype (ActiveCharacter ℓ) := Fintype.ofFinite _
  unfold quarterMass
  rw [sum_add_distrib]
  refine add_le_add (mass_le X Z Subtype.val (active_primitive hp) Subtype.val_injective)
    (mass_le X Z (fun χ ↦ quarterTwist χ.val) (quarterTwist_primitive hp hℓ) ?_)
  intro χ ψ h
  exact Subtype.ext (changeLevel_injective (ℓ.dvd_mul_left 4) (mul_right_cancel h))

private theorem prime_mem {ℓ H : ℕ} (h : ℓ ∈ testPrimes H) :
    ℓ.Prime ∧ H < ℓ ∧ ℓ ≤ 2 * H := by
  simpa only [testPrimes, mem_filter, mem_Ioc, and_comm] using h

theorem quarterFamily_of_primeTwistMean (h : primeTwistMeanLaw) : quarterFamilyLaw := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro X Z H hx hz hz' hh hs
  let J := testPrimes H
  let e : ℕ ↪ ℕ := ⟨fun d ↦ 4 * d, fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left (by decide) he⟩
  have hd : Disjoint J (J.map e) := by
    rw [disjoint_left]
    intro ℓ h₁ h₂
    obtain ⟨d,_,rfl⟩ := mem_map.mp h₂
    obtain ⟨hp,hl,_⟩ := prime_mem h₁
    have ht : 2 ∣ e d := (show 2 ∣ 4 by decide).trans (Nat.dvd_mul_right 4 d)
    rcases (Nat.dvd_prime hp).mp ht with he | he <;> omega
  have hsub : J ∪ J.map e ⊆ Icc 1 (8 * H) := by
    intro ℓ hl
    rw [mem_Icc]
    rcases mem_union.mp hl with h₁ | h₂
    · obtain ⟨_,h₁,h₂⟩ := prime_mem h₁
      omega
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h₂
      obtain ⟨_,h₁,h₂⟩ := prime_mem hd
      change 1 ≤ 4 * d ∧ 4 * d ≤ 8 * H
      omega
  refine le_trans ?_ (h X Z (8 * H) hx hz hz' hs)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦
    sum_nonneg fun _ _ ↦ norm_nonneg _))
  rw [sum_union hd, sum_map, ← sum_add_distrib]
  exact sum_le_sum fun _ hm ↦ quarterMass_le X Z (prime_mem hm).1
    (hh.trans_lt (prime_mem hm).2.1)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.quarterEvaluation_proof
#print axioms RokickiConstant.MarkedMoments.quarterFamily_of_primeTwistMean
