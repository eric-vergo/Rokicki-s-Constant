/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ShiftConvergentTargets

/-! # Exact recovery of small reduced residuals by signed binary shifts -/

open Real
namespace RokickiConstant.MixedPower

theorem residual_shift (x : ℝ) {n k u q : ℕ} (hu : 0 < u) (hq : 0 < q)
    (ho : ¬ 2 ∣ u) (hp : ¬ 2 ∣ q) :
    weightedResidual x (2^n*q) (↑(2^k*u : ℕ)) =
      (q:ℝ)^2 * |(2:ℝ)^n*x/2^k - u/(q:ℝ)| := by
  unfold weightedResidual
  rw [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hp, Int.natAbs_natCast,
    Nat.factorization_mul (by positivity) hu.ne', Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd ho, add_zero]
  push_cast
  have h : (2:ℝ)^n*x/2^k - u/(q:ℝ) = (2^n*q*x - 2^k*u)/(2^k*q) := by
    field_simp
  rw [h, abs_div, abs_of_pos (show 0 < (2:ℝ)^k*q by positivity)]
  field_simp

private theorem legendre {y : ℝ} {u q : ℕ} (hq : 0 < q)
    (h : (q:ℝ)^2 * |y - u/(q:ℝ)| < 1/2) :
    ∃ i, y.convergent i = (u:ℚ)/q := by
  let z := Rat.divInt (u:ℤ) (q:ℤ)
  have hz : (z.den:ℝ) ≤ q := by
    exact_mod_cast Int.le_of_dvd (show (0:ℤ) < q by omega) (Rat.den_dvd (u:ℤ) q)
  have he : |y - (z:ℝ)| < 1/(2*(z.den:ℝ)^2) := by
    have hd := z.pos
    refine lt_of_lt_of_le ?_ (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2) (by norm_num)))
    simp only [z, Rat.cast_divInt, Int.cast_natCast]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨i,hi⟩ := Real.exists_rat_eq_convergent he
  exact ⟨i, by simpa [z, Rat.divInt_eq_div] using hi.symm⟩

theorem shiftCertificate_sound {x r : ℝ} {D a : ℕ} (h : shiftCertificate x r D a) :
    0 < a ∧ a ≤ D ∧ D.Coprime a ∧ weightedResidual x D a ≤ r := by
  obtain ⟨n,k,u,q,_,hn,_,_,hu,hq,ho,hp,hc,rfl,rfl,ha,_,he⟩ := h
  refine ⟨by positivity,ha,?_,by rw [residual_shift x hu hq ho hp]; exact he⟩
  rcases hn with rfl | rfl
  · rw [pow_zero,one_mul]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hp).symm.pow_right _).mul_right hc
  · rw [pow_zero,one_mul]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left _).mul_left hc

theorem shiftCertificateLaw_proof : shiftCertificateLaw := by
  intro x r D a hr
  refine ⟨?_,shiftCertificate_sound⟩
  rintro ⟨ha,hu,hc,he⟩
  have hd := ha.trans_le hu
  let n := D.factorization 2
  let k := a.factorization 2
  let q := ordCompl[2] D
  let u := ordCompl[2] a
  have hq : 0 < q := Nat.ordCompl_pos 2 hd.ne'
  have hm : 0 < u := Nat.ordCompl_pos 2 ha.ne'
  have ho : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
  have hp : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hd.ne'
  have hD : D = 2^n*q := (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
  have hA : a = 2^k*u := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have hnk : n = 0 ∨ k = 0 := by
    by_cases ht : 2 ∣ D
    · exact .inr (Nat.factorization_eq_zero_of_not_dvd fun h ↦ by
        have := Nat.eq_one_of_dvd_coprimes hc ht h
        omega)
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd ht)
  have hn : n ≤ Nat.log 2 D := (Nat.le_log_iff_pow_le (by decide) hd.ne').mpr
    (Nat.le_of_dvd hd (Nat.ordProj_dvd D 2))
  have hk : k ≤ Nat.log 2 D := (Nat.le_log_iff_pow_le (by decide) hd.ne').mpr
    ((Nat.le_of_dvd ha (Nat.ordProj_dvd a 2)).trans hu)
  have hs : q.Coprime u := (hc.coprime_dvd_left (Nat.ordCompl_dvd D 2)).coprime_dvd_right
    (Nat.ordCompl_dvd a 2)
  rw [hD,hA,residual_shift x hm hq ho hp] at he
  obtain ⟨i,hi⟩ := legendre hq (he.trans_lt hr)
  exact ⟨n,k,u,q,i,hnk,hn,hk,hm,hq,ho,hp,hs,hD,hA,hu,hi,he⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftCertificateLaw_proof
