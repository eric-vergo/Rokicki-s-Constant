/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMassTargets
import Mathlib.Data.Nat.Choose.Factorization

/-! # A uniform reciprocal mass bound for one prime band -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem divides_factorial (X : ℕ) (B : Finset ℕ) (hb : ∀ p ∈ B, Nat.Prime p) :
    ∏ p ∈ B, p^(X/p) ∣ X.factorial := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hu := hb p (mem_insert_self ..)
    have hv (q) (hq : q ∈ B) := hb q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ B, q^(X/q)) :=
      Nat.coprime_prod_right_iff.mpr fun q hq ↦
        ((Nat.coprime_primes hu (hv q hq)).mpr (fun he ↦ hp (he.symm ▸ hq))).pow_right _
    rw [prod_insert hp]
    refine (hc.pow_left _).mul_dvd_of_dvd_of_dvd ?_ (ih hv)
    rw [hu.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial hu (show Nat.log p X < Nat.log p X + 2 by omega)]
    simpa using (single_le_sum (f := fun i ↦ X/p^i) (fun _ _ ↦ Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p X + 2) by simp))

private theorem harmonic_bound {B : Finset ℕ} {X : ℕ} (hx : 1 < X)
    (hb : ∀ p ∈ B, Nat.Prime p) (hu : ∀ p ∈ B, p ≤ X) (hl : ∀ p ∈ B, X ≤ p^2) :
    ∑ p ∈ B, 1/(p:ℝ) ≤ 4 := by
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hp : 0 < X := by omega
  have he : (∏ p ∈ B, (p:ℝ)^(X/p)) ≤ (X:ℝ)^X := by
    exact_mod_cast (Nat.le_of_dvd X.factorial_pos (divides_factorial X B hb)).trans
      X.factorial_le_pow
  have hpos (p) (h : p ∈ B) : 0 < (p:ℝ) := by exact_mod_cast (hb _ h).pos
  have h := Real.log_le_log (prod_pos fun p h ↦ pow_pos (hpos p h) _) he
  rw [Real.log_prod (fun p h ↦ (pow_pos (hpos p h) _).ne'),Real.log_pow] at h
  simp_rw [Real.log_pow] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X * log X by positivity)
  rw [mul_sum,mul_comm _ 4]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun p hP ↦ ?_
  have h₁ := hpos p hP
  have h₂ : log X ≤ 2*log p := by
    have h' := Real.log_le_log (show (0:ℝ) < X by positivity)
      (show (X:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hl p hP)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h'
  have h₃ : (X:ℝ) ≤ 2*((X/p:ℕ):ℝ)*p := by
    have hq : 1 ≤ X/p := Nat.div_pos (hu p hP) (hb _ hP).pos
    have hr : p ≤ X/p*p := Nat.le_mul_of_pos_left _ hq
    have := Nat.mod_add_div' X p
    have := Nat.mod_lt X (hb _ hP).pos
    exact_mod_cast (show X ≤ 2*(X/p)*p by rw [mul_assoc]; omega)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ h₁]
  exact (mul_le_mul h₃ h₂ hlog.le (by positivity)).trans_eq (by ring)

theorem bandHarmonicLaw_proof : bandHarmonicLaw := by
  intro y j
  rcases (primes y j).eq_empty_or_nonempty with h|h
  · simp [h]
  let X := (primes y j).max' h
  have hm := mem_filter.mp (max'_mem _ h)
  refine harmonic_bound (X := X) hm.2.1.one_lt (fun p hp ↦ (mem_filter.mp hp).2.1)
    (fun p hp ↦ le_max' _ _ hp) ?_
  intro p hp
  have he : X^(2^j) < (p^2)^(2^j) := by
    rw [← pow_mul,← pow_succ']
    exact lt_of_le_of_lt hm.2.2.1 (mem_filter.mp hp).2.2.2
  exact le_of_not_gt fun hn ↦ he.not_ge (Nat.pow_le_pow_left hn.le _)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.bandHarmonicLaw_proof
