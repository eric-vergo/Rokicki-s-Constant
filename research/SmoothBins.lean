/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothPackingTargets

/-! # Signed prime-power bins and common divisors -/

open Finset
namespace RokickiConstant.MixedPower

theorem smoothPart_le (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : smoothPart S n ≤ n := by
  unfold smoothPart
  calc
    _ ≤ ∏ p ∈ S ∪ n.primeFactors, ordProj[p] n :=
      prod_le_prod_of_subset_of_one_le subset_union_left fun p _ _ ↦ Nat.ordProj_pos n p
    _ = ∏ p ∈ n.primeFactors, ordProj[p] n := by
      refine (prod_subset subset_union_right ?_).symm
      intro p _ hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      simp [hp]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem smoothPart_pos (S : Finset ℕ) (n : ℕ) : 0 < smoothPart S n :=
  prod_pos fun p _ ↦ Nat.ordProj_pos n p

variable {B : ℝ} (hB : 1 < B)

include hB in
private theorem level_exists (p n : ℕ) :
    ∃ i : ℕ, B^i ≤ (ordProj[p] n : ℕ) ∧ ((ordProj[p] n : ℕ) : ℝ) < B^(i+1) :=
  exists_nat_pow_near (by exact_mod_cast Nat.ordProj_pos n p) hB

private noncomputable def level (p n : ℕ) : ℕ := (level_exists hB p n).choose

private theorem level_spec (p n : ℕ) :
    B^(level hB p n) ≤ (ordProj[p] n : ℕ) ∧
    ((ordProj[p] n : ℕ) : ℝ) < B^(level hB p n + 1) :=
  (level_exists hB p n).choose_spec

private theorem level_zero {p n : ℕ} (h : ¬ p ∣ n) : level hB p n = 0 := by
  have hu := (level_spec hB p n).1
  rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero, Nat.cast_one] at hu
  exact Nat.eq_zero_of_not_pos fun hpos ↦ (one_lt_pow₀ hB hpos.ne').not_ge hu

private theorem level_le {n M : ℕ} (p : ℕ) (hn : 0 < n) (hm : (n:ℝ) < B^(M+1)) :
    level hB p n ≤ M := by
  have hu := (level_spec hB p n).1.trans (show ((ordProj[p] n : ℕ) : ℝ) ≤ n by
    exact_mod_cast Nat.ordProj_le p hn.ne')
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hB).mp (hu.trans_lt hm))

private theorem gcd_level (p : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (he : level hB p n = level hB p m) :
    ((ordProj[p] n : ℕ) : ℝ) ≤ B * ((ordProj[p] (Nat.gcd n m) : ℕ) : ℝ) := by
  rw [Nat.factorization_gcd hn.ne' hm.ne', Finsupp.inf_apply]
  rcases min_choice (n.factorization p) (m.factorization p) with h|h
  · rw [h]
    exact le_mul_of_one_le_left (by positivity) hB.le
  · rw [h]
    have hu := (level_spec hB p n).2
    rw [he, pow_succ'] at hu
    exact hu.le.trans (mul_le_mul_of_nonneg_left (level_spec hB p m).1 (by linarith))

/-- Zero includes all prime powers below B on either side of the fraction. -/
noncomputable def signedLevel (p a D : ℕ) : ℤ := (level hB p a : ℤ) - level hB p D

private theorem disjoint_level {p a D : ℕ} (hp : p.Prime) (h : a.Coprime D) :
    level hB p a = 0 ∨ level hB p D = 0 := by
  by_cases hd : p ∣ D
  · left
    apply level_zero hB
    intro ha
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hd)
  exact Or.inr (level_zero hB hd)

theorem signedLevel_bound {a D M : ℕ} (p : ℕ) (h : primitivePair a D)
    (hD : (D:ℝ) < B^(M+1)) : -(M:ℤ) ≤ signedLevel hB p a D ∧ signedLevel hB p a D ≤ M := by
  have ha := level_le hB p h.1 ((Nat.cast_le.mpr h.2.1).trans_lt hD)
  have hd := level_le hB p (h.1.trans_le h.2.1) hD
  unfold signedLevel
  omega

private theorem common_prime {p a D c E : ℕ} (hp : p.Prime)
    (ha : primitivePair a D) (hc : primitivePair c E)
    (h : signedLevel hB p a D = signedLevel hB p c E) :
    ((ordProj[p] a : ℕ) : ℝ) * (ordProj[p] D : ℕ) ≤
      B * (((ordProj[p] (a.gcd c) : ℕ) : ℝ) * (ordProj[p] (D.gcd E) : ℕ)) := by
  have h₁ := disjoint_level hB hp ha.2.2
  have h₂ := disjoint_level hB hp hc.2.2
  unfold signedLevel at h
  have hn := gcd_level hB p ha.1 hc.1 (by omega)
  have hd := gcd_level hB p (ha.1.trans_le ha.2.1) (hc.1.trans_le hc.2.1) (by omega)
  by_cases hpa : p ∣ a
  · have hpd : ¬ p ∣ D := fun h' ↦ hp.not_dvd_one (ha.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa h')
    rw [Nat.factorization_eq_zero_of_not_dvd hpd, pow_zero, Nat.cast_one, mul_one, ← mul_assoc]
    exact hn.trans (le_mul_of_one_le_right (le_trans (by positivity) hn) (by exact_mod_cast Nat.ordProj_pos (D.gcd E) p))
  · rw [Nat.factorization_eq_zero_of_not_dvd hpa, pow_zero, Nat.cast_one, one_mul,
      mul_comm (((ordProj[p] (a.gcd c) : ℕ) : ℝ)), ← mul_assoc]
    exact hd.trans (le_mul_of_one_le_right (le_trans (by positivity) hd)
      (by exact_mod_cast Nat.ordProj_pos (a.gcd c) p))

theorem common_smooth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {a D c E : ℕ}
    (ha : primitivePair a D) (hc : primitivePair c E)
    (h : ∀ p ∈ S, signedLevel hB p a D = signedLevel hB p c E) :
    (smoothPart S a : ℝ) * smoothPart S D ≤
      B^S.card * ((a.gcd c : ℝ) * D.gcd E) := by
  have hb : 0 ≤ B := by linarith
  have hprod := Finset.prod_le_prod₀ (s := S)
    (fun p _ ↦ by positivity) (fun p hp ↦ common_prime hB (hS p hp) ha hc (h p hp))
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_mul_distrib] at hprod
  unfold smoothPart
  rw [Nat.cast_prod, Nat.cast_prod]
  refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₁ := smoothPart_le S (Nat.gcd_pos_of_pos_left c ha.1).ne'
  have h₂ := smoothPart_le S (Nat.gcd_pos_of_pos_left E (ha.1.trans_le ha.2.1)).ne'
  unfold smoothPart at h₁ h₂
  exact_mod_cast Nat.mul_le_mul h₁ h₂

end RokickiConstant.MixedPower
