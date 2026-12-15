/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassVarianceTargets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single divisibility test on a complete coprime progression -/

open Finset
namespace RokickiConstant.PrimeClass

noncomputable def singleTest (w : ℕ → ℝ) (ℓ H x : ℕ) : ℝ :=
  ∑ i ∈ range H, w (x+i) * atom ℓ (x+i)

variable {w : ℕ → ℝ} {ℓ d q : ℕ}

theorem period_multiple (hw : Function.Periodic w q) (hd : q ∣ d) (x k : ℕ) :
    w (x+d*k) = w x := by
  obtain ⟨n,rfl⟩ := hd
  simpa only [Nat.cast_id, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
    hw.nat_mul (n*k) x

/-- Coprime steps permute the residues, with one hit even at the zero offset. -/
theorem one_hit (hℓ : 0 < ℓ) (hc : ℓ.Coprime d) (x i : ℕ) :
    ∑ k ∈ range ℓ, (if ℓ ∣ x+d*k+i then (1:ℝ) else 0) = 1 := by
  let f (k : ℕ) := (x+i+d*k)%ℓ
  have hin : Set.InjOn f (range ℓ) := by
    intro a ha b hb he
    have h : x+i+d*a ≡ x+i+d*b [MOD ℓ] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc (h.add_left_cancel' (x+i))).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have he : (range ℓ).image f = range ℓ := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hin).ge
    intro r hr
    obtain ⟨k,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hℓ)
  calc
    _ = ∑ k ∈ range ℓ, if f k = 0 then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro k _
      simp only [f, show x+i+d*k = x+d*k+i by omega,Nat.dvd_iff_mod_eq_zero]
    _ = ∑ a ∈ (range ℓ).image f, if a = 0 then (1:ℝ) else 0 := by
      rw [sum_image hin]
    _ = 1 := by rw [he]; simp [hℓ]

theorem singleTest_mean (hℓ : 0 < ℓ) (hc : ℓ.Coprime d) (hw : Function.Periodic w q)
    (hd : q ∣ d) (H x : ℕ) :
    ∑ k ∈ range ℓ, singleTest w ℓ H (x+d*k) = 0 := by
  unfold singleTest
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have hm (k : ℕ) : w (x+d*k+i) = w (x+i) := by
    rw [show x+d*k+i = x+i+d*k by omega, period_multiple hw hd]
  simp only [hm, ← mul_sum, atom, sum_sub_distrib, one_hit hℓ hc x i, sum_const, card_range,
    nsmul_eq_mul]
  have hl : (ℓ:ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel hl, sub_self, mul_zero]

theorem singleTest_period (hw : Function.Periodic w q) (hd : q ∣ d)
    (hl : ℓ ∣ d) (H x k : ℕ) : singleTest w ℓ H (x+d*k) = singleTest w ℓ H x := by
  apply sum_congr rfl
  intro i _
  rw [show x+d*k+i = x+i+d*k by omega,period_multiple hw hd]
  have hm := dvd_mul_of_dvd_left hl k
  simp only [atom,← Nat.dvd_add_iff_left hm]

theorem abs_singleTest (hw : ∀ t, |w t| ≤ 1) (hℓ : 0 < ℓ) (H x : ℕ) :
    |singleTest w ℓ H x| ≤ H := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← mul_one (H:ℝ),← nsmul_eq_mul,← card_range H,← sum_const]
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  have hl : 1/(ℓ:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ) (by positivity)
  have hp : 0 ≤ 1/(ℓ:ℝ) := by positivity
  have ha : |atom ℓ (x+i)| ≤ 1 := by
    unfold atom
    split <;> rw [abs_le] <;> constructor <;> linarith only [hl,hp]
  exact mul_le_one₀ (hw _) (abs_nonneg _) ha

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.singleTest_mean
#print axioms RokickiConstant.PrimeClass.singleTest_period
#print axioms RokickiConstant.PrimeClass.abs_singleTest
