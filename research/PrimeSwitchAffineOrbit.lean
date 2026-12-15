/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineTargets

/-! # An odd modulus divides a geometric sum for every positive rank lag -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

private theorem geometric {m : ℕ} (hm : Odd m) {h : ℕ} (hh : 0 < h) :
    ∃ z : ℕ, 0 < z ∧ m*z*(2^h-1) = 2^(m*m.totient*h)-1 := by
  let A := (2^h:ℕ)
  let B := A^m.totient
  let S := ∑ j ∈ range m, B^j
  let T := ∑ j ∈ range m.totient, A^j
  have hu : (B:ZMod m) = 1 := by
    have hc : A.Coprime m := (Nat.coprime_two_left.mpr hm).pow_left _
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  have hs : m ∣ S := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [S,hu]
  have hv : m ∣ S*T := dvd_mul_of_dvd_left hs _
  obtain ⟨z,hz⟩ := hv
  have h₀ : 1 ≤ A := Nat.one_le_two_pow
  have h₁ : S*T*(A-1) = 2^(m*m.totient*h)-1 := by
    rw [mul_assoc,show T*(A-1) = B-1 from geom_sum_mul_of_one_le h₀ _,
      show S*(B-1) = B^m-1 from geom_sum_mul_of_one_le (Nat.one_le_pow _ _ h₀) _]
    unfold B A
    rw [← pow_mul,← pow_mul]
    congr 2
    ring
  rw [hz] at h₁
  refine ⟨z,?_,h₁⟩
  by_contra! hnot
  rw [show z = 0 by omega,mul_zero,zero_mul] at h₁
  have hp := hm.pos
  have ht := Nat.totient_pos.mpr hp
  have h₂ := Nat.one_lt_two_pow (by positivity : m*m.totient*h ≠ 0)
  omega

theorem orbitLaw_proof : orbitLaw := by
  intro p r q m hp hq hm y
  obtain ⟨s,A,hA,hp'⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hp)
  obtain ⟨t,D,hD,ht⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨e,he,hs⟩ : ∃ e : ℤ, e.natAbs = 1 ∧ e*p = (p.natAbs:ℤ) := by
    rcases le_total 0 p with hh|hh
    · exact ⟨1,rfl,by simp [abs_of_nonneg hh]⟩
    exact ⟨-1,rfl,by simp [abs_of_nonpos hh]⟩
  let a := A*D
  have ha : Odd a := hA.mul hD
  have ha' := ha.pos
  have hf := Nat.totient_pos.mpr ha'
  have he' : e ≠ 0 := by intro hx; subst e; contradiction
  refine ⟨a*a.totient,s,t,by positivity,fun h hh ↦ ?_⟩
  obtain ⟨z,hz,hu⟩ := geometric ha hh
  have hd := hD.pos
  refine ⟨e*q*D*z,e*q*z*(2^h-1)*r,?_,by positivity,?_⟩
  · have hp₀ : (e:ℝ)*p = 2^s*A := by rw [← Int.cast_mul,hs,hp']; push_cast; rfl
    have hm₀ : (m:ℝ) = 2^t*D := by exact_mod_cast ht
    have hv : (A:ℝ)*D*z*(2^h-1) = 2^(a*a.totient*h)-1 := by
      unfold a at hu ⊢
      have hv := congrArg Nat.cast (α := ℕ) (β := ℝ) hu
      simp only [Nat.cast_mul,Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,
        Nat.cast_one,Nat.cast_ofNat] at hv
      exact hv
    unfold relation y
    push_cast
    rw [hm₀,← hv]
    field_simp
    linear_combination D * (2^h-1) * 2^t * rokickiConstant * hp₀
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,he,one_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast,mul_assoc]
  refine Nat.mul_le_mul_left _ (le_trans (b := a*z) ?_ ?_)
  · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hA.pos)
  have ht := Nat.one_lt_two_pow hh.ne'
  exact (Nat.le_mul_of_pos_right _ (show 0 < 2^h-1 by omega)).trans
    (hu.le.trans (Nat.sub_le ..))

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.orbitLaw_proof
