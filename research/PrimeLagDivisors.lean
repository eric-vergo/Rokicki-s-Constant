/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagErrorTargets
import research.PrimeLagMass
import research.PrimeLagTurn

/-! # Counting repeated arithmetic progressions and powers of divisor counts -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

theorem sf_mem {m R : ℕ} (h : m ∈ squarefreeRange R) :
    0 < m ∧ m ≤ R ∧ Squarefree m := by
  simpa [squarefreeRange,and_assoc] using h

theorem pairCostLaw_proof : pairCostLaw := by
  intro R Q hr E he
  have ht (m : ℕ) :
      (divisorsCount m:ℝ)^2 * E m = ∑ _ ∈ m.divisors ×ˢ m.divisors, E m := by
    rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq,divisorsCount]
  simp_rw [ht]
  rw [← sum_product',sum_sigma' (σ := fun _ ↦ ℕ × ℕ)]
  refine sum_injection (fun p : ℕ × ℕ ↦ ⟨p.1.lcm p.2,p⟩) ?_ ?_
    (fun _ _ ↦ he _) (fun _ _ ↦ le_rfl)
  · rintro ⟨d,e⟩ h
    obtain ⟨hd,hv⟩ := mem_product.mp h
    obtain ⟨hd,h₁,h₃⟩ := sf_mem hd
    obtain ⟨hv,h₂,h₄⟩ := sf_mem hv
    have hp := squarefree_lcm h₃ h₄
    have hu : d.lcm e ≤ Q := by
      rw [sq] at hr
      exact (Nat.le_of_dvd (Nat.mul_pos hd hv)
        (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))).trans
        ((Nat.mul_le_mul h₁ h₂).trans hr)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.ne_zero.bot_lt,hu⟩,hp⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left ..,hp.ne_zero⟩,
        Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right ..,hp.ne_zero⟩⟩⟩
  · intro a _ b _ h
    exact congrArg (fun x : Σ _ : ℕ, ℕ × ℕ ↦ x.2) h

theorem count_submul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    divisorsCount (m*n) ≤ divisorsCount m * divisorsCount n := by
  unfold divisorsCount
  rw [← card_product]
  let f := fun p : ℕ × ℕ ↦ p.1*p.2
  refine (card_le_card (t := (m.divisors ×ˢ n.divisors).image f) ?_).trans card_image_le
  intro x hx
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hx)
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hm.ne'⟩,
    Nat.mem_divisors.mpr ⟨hv,hn.ne'⟩⟩,rfl⟩

private theorem divisor_step (k X : ℕ) :
    ∑ m ∈ Ioc 0 X, (divisorsCount m:ℝ)^(k+1) / m ≤
      (∑ m ∈ Ioc 0 X, (divisorsCount m:ℝ)^k / m)^2 := by
  have h (m : ℕ) : (divisorsCount m:ℝ)^(k+1) / m =
      ∑ _ ∈ m.divisors, (divisorsCount m:ℝ)^k / m := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,pow_succ',divisorsCount]
  simp_rw [h]
  rw [sum_sigma' (σ := fun _ ↦ ℕ),sq,sum_mul_sum,← sum_product']
  refine sum_injection (fun p : Σ _ : ℕ, ℕ ↦ (p.2,p.1/p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨m,d⟩ h
    obtain ⟨hm,hd⟩ := mem_sigma.mp h
    obtain ⟨hm,hx⟩ := mem_Ioc.mp hm
    have h₁ := Nat.pos_of_mem_divisors hd
    have h₂ := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.trans hx⟩,mem_Ioc.mpr
      ⟨Nat.div_pos h₂ h₁,(Nat.div_le_self ..).trans hx⟩⟩
  · rintro ⟨m,d⟩ hm ⟨n,e⟩ hn he
    obtain ⟨hd,hq⟩ := Prod.mk.inj he
    change d = e at hd
    subst e
    have hm' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hm).2)
    have hn' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hn).2)
    have he' := hm'.symm.trans ((congrArg (d * ·) hq).trans hn')
    change m = n at he'
    subst n
    rfl
  · intro _ _
    positivity
  · rintro ⟨m,d⟩ hm
    have hd := (mem_sigma.mp hm).2
    have hp := Nat.pos_of_mem_divisors hd
    obtain ⟨n,rfl⟩ : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hn := Nat.pos_of_mul_pos_left (mem_Ioc.mp (mem_sigma.mp hm).1).1
    dsimp only
    rw [Nat.mul_div_cancel_left _ hp,div_mul_div_comm,Nat.cast_mul,← mul_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast count_submul hp hn) k) (by positivity)

theorem divisorPowerLaw_proof : divisorPowerLaw := by
  intro k X
  induction k with
  | zero =>
    have h : Ioc 0 X = Icc 1 X := by ext; simp; omega
    simpa only [h,pow_zero,pow_one,one_div,harmonic_eq_sum_Icc,
      Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
  | succ k ih =>
    rw [pow_succ 2,pow_mul]
    exact (divisor_step _ _).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ ↦ by positivity) ih 2)

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.divisorPowerLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.pairCostLaw_proof
