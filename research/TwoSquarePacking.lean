/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareDoubling

/-! # Disjoint dilates by primes three modulo four -/

open Finset Filter Topology Real
namespace RokickiConstant.TwoSquare

private theorem even_mult {p s : ℕ} (hp : p.Prime) (hd : p % 4 = 3)
    (hs : Nat.IsSumTwoSq s) : Even (multiplicity p s) := by
  by_cases h : p ∣ s
  · have hm := Nat.eq_sq_add_sq_iff.mp hs.2 p (Nat.mem_primeFactors.mpr ⟨hp,h,hs.1.ne'⟩) hd
    rwa [Nat.padicValNat_def] at hm
  rw [multiplicity_eq_zero_of_not_dvd h]
  exact ⟨0,rfl⟩

private theorem separate {p q s t : ℕ} (hp : p.Prime) (hd : p % 4 = 3)
    (hq : q.Prime) (hs : Nat.IsSumTwoSq s) (ht : Nat.IsSumTwoSq t)
    (he : p*s = q*t) : p = q := by
  by_contra hn
  have hnd : ¬ p ∣ q := fun h ↦ hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have : Fact p.Prime := ⟨hp⟩
  have hh := congrArg (multiplicity p) he
  rw [Nat.multiplicity_mul hp.ne_zero hs.1.ne',Nat.multiplicity_mul hq.ne_zero ht.1.ne',
    Nat.Prime.multiplicity_self,multiplicity_eq_zero_of_not_dvd hnd] at hh
  obtain ⟨a,ha⟩ := even_mult hp hd hs
  obtain ⟨b,hb⟩ := even_mult hp hd ht
  omega

theorem packing {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p % 4 = 3)
    (N : ℕ → ℕ) (X : ℕ) (h : ∀ p ∈ T, p * N p ≤ X) :
    ∑ p ∈ T, Nat.sumTwoSqCount (N p) ≤ X := by
  have hx : (Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
  simp_rw [← card_support]
  rw [← card_sigma (σ := fun _ ↦ ℕ)]
  apply le_trans _ hx.le
  refine card_le_card_of_injOn (fun x ↦ x.1*x.2) ?_ ?_
  · rintro ⟨p,s⟩ hh
    obtain ⟨hp,hs⟩ := mem_sigma.mp hh
    obtain ⟨hl,hx⟩ := mem_support.mp hs
    exact mem_Icc.mpr ⟨Nat.mul_pos (hT p hp).1.pos hx.1,
      (Nat.mul_le_mul_left p hl).trans (h p hp)⟩
  · rintro ⟨p,s⟩ h₁ ⟨q,t⟩ h₂ he
    obtain ⟨hp,hs⟩ := mem_sigma.mp h₁
    obtain ⟨hq,ht⟩ := mem_sigma.mp h₂
    change p*s = q*t at he
    have hp' := (hT p hp).1
    have h := separate hp' (hT p hp).2 (hT q hq).1 (mem_support.mp hs).2
      (mem_support.mp ht).2 he
    subst q
    have := Nat.eq_of_mul_eq_mul_left hp'.pos he
    subst t
    rfl

/-- A single dyadic ray of positive density would bound every finite
sum of reciprocals of primes congruent to three modulo four. -/
theorem prohibit_dense (m : ℕ) (h : ∀ k : ℕ, (2:ℝ)^k ≤ B (2^k*m)) : False := by
  obtain ⟨T,hT,ht⟩ := class_recip 1 le_rfl (2*m)
  let j := T.sup (Nat.log 2)
  let N (p : ℕ) := 2^(j-Nat.log 2 p)*m
  have hj (p : ℕ) (hp : p ∈ T) : Nat.log 2 p ≤ j := le_sup (f := Nat.log 2) hp
  have hu (p : ℕ) (hp : p ∈ T) : p * N p ≤ 2^(j+1)*m := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    unfold N
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_right _ hh.le).trans_eq ?_
    rw [← pow_add,show Nat.log 2 p + 1 + (j-Nat.log 2 p) = j + 1 by have := hj p hp; omega]
  have hv : ∑ p ∈ T, B (N p) ≤ (2:ℝ)^(j+1)*m := by
    unfold B
    exact_mod_cast packing (T := T) hT N _ hu
  have hl (p : ℕ) (hp : p ∈ T) : (2:ℝ)^j * (p:ℝ)⁻¹ ≤ B (N p) := by
    refine le_trans ?_ (h (j-Nat.log 2 p))
    have hpp := (hT p hp).1.pos
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hb : (2:ℝ)^(Nat.log 2 p) ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 hpp.ne'
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [← pow_add,Nat.sub_add_cancel (hj p hp)]
  have he := (sum_le_sum hl).trans hv
  rw [← mul_sum,pow_succ,mul_assoc] at he
  exact ht.not_ge (le_of_mul_le_mul_left he (by positivity))

end RokickiConstant.TwoSquare
