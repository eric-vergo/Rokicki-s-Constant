/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassVarianceDiagonal
import research.PrimeClassVarianceShift
import Mathlib.Tactic.GCongr

/-! # Cancellation of the mixed terms for distinct primes -/

open Finset
namespace RokickiConstant.PrimeClass

variable {w : ℕ → ℝ} {q H ℓ m R : ℕ}

/-- Translation by q times the other prime freezes its entire test and
the weights while the first prime still sees a complete progression. -/
theorem singleTest_mixed (hℓ : ℓ.Prime) (hq : 0 < q) (hl : q < ℓ)
    (hm : m.Prime) (hne : ℓ ≠ m) (hw : Function.Periodic w q) (H x : ℕ) :
    ∑ k ∈ range ℓ, singleTest w ℓ H (x+q*m*k) * singleTest w m H (x+q*m*k) = 0 := by
  have hc : ℓ.Coprime (q*m) := (hℓ.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hl)).mul_right ((Nat.coprime_primes hℓ hm).mpr hne)
  have hp := singleTest_period hw (dvd_mul_right q m) (dvd_mul_left m q) H x
  simp only [hp, ← sum_mul, singleTest_mean hℓ.pos hc hw (dvd_mul_right q m) H x, zero_mul]

theorem pair_upper (hq : 0 < q)
    (hl : ℓ.Prime ∧ q < ℓ ∧ H < ℓ ∧ ℓ ≤ R)
    (hm : m.Prime ∧ q < m ∧ H < m ∧ m ≤ R)
    (hw : Function.Periodic w q) (h : ∀ t, |w t| ≤ 1) (Z : ℕ) :
    ∑ x ∈ range Z, singleTest w ℓ H x * singleTest w m H x ≤
      (if ℓ = m then (Z:ℝ)*H*(1/ℓ) else 0) + 2*(q:ℝ)*R^2*H^2 := by
  have hb (x : ℕ) : |singleTest w ℓ H x * singleTest w m H x| ≤ (H:ℝ)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (abs_singleTest h hl.1.pos H x) (abs_singleTest h hm.1.pos H x)
      (abs_nonneg _) (by positivity)
  by_cases he : ℓ = m
  · subst m
    rw [if_pos rfl, ← div_eq_mul_one_div]
    have hc := hl.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hl.2.1)
    have hh := progression_upper _ hl.1.pos hb
      (fun x ↦ by simpa only [sq] using singleTest_second hl.2.2.1 hc hw (dvd_refl q) h x) Z
    refine hh.trans (add_le_add le_rfl ?_)
    have hr : (ℓ:ℝ) ≤ (R:ℝ)^2 := by
      exact_mod_cast hl.2.2.2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) R)
    gcongr
  · rw [if_neg he]
    have hh := progression_upper _ hl.1.pos hb
      (fun x ↦ (singleTest_mixed hl.1 hq hl.2.1 hm.1 he hw H x).le) Z
    rw [mul_zero,zero_div,Nat.cast_mul] at hh
    refine hh.trans (add_le_add le_rfl ?_)
    rw [sq (R:ℝ),← mul_assoc 2,← mul_assoc]
    have := hm.2.2.2
    have := hl.2.2.2
    gcongr

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.singleTest_mixed
#print axioms RokickiConstant.PrimeClass.pair_upper
