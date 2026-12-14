/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePairSupport

/-! # A two-prime upper bound uniform in the entire positive shift range -/

open Finset Real Filter
namespace RokickiConstant.PrimeTupleSelberg
open PNT

private theorem pair_localCount {h : ℕ} (hh : 0 < h) {p : ℕ}
    (hp : p.Prime) (hd : ¬ p ∣ (Nat.factorial 8)*h) :
    2 * ({0,h} : Finset ℕ).card < p ∧ localCount {0,h} p p = ({0,h} : Finset ℕ).card := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : 8 < p := lt_of_not_ge fun h' ↦ hd (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos h') _)
  have hv : (h : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff h p).mp fun h' ↦ hd (dvd_mul_of_dvd_right h' _)
  rw [localCount_prime]
  simp [Ne.symm hh.ne', hv, show 4 < p by omega]

private theorem pair_finite (X N : ℕ) (hN : 0 < N) (h : ℕ) (hh : 0 < h) :
    ∃ G : ℝ, 1 ≤ G ∧ (log ((N : ℝ)+1) / Nat.factorial 8)^2 / 2 ≤ G ∧
      (primeCount (fun p ↦ (p+h).Prime) X : ℝ) / pairLoss h ≤
        (((Nat.factorial 8*N)^2:ℕ):ℝ)+1 + X/G + ((((Nat.factorial 8*N)^2:ℕ):ℝ)+1)^4 := by
  let M := Nat.factorial 8
  let Z := (M*N)^2
  have hM : 0 < M := Nat.factorial_pos _
  have hZ : 0 < Z := pow_pos (Nat.mul_pos hM hN) _
  obtain ⟨G,hG,hrough,hcount⟩ := finite_bound_of_localCount ({0,h} : Finset ℕ)
    (M := M*h) hZ (fun _ hp hd ↦ pair_localCount hh hp hd) X
  have hc : ({0,h} : Finset ℕ).card = 2 := by simp [Ne.symm hh.ne']
  rw [hc] at hrough
  have he : primeCount (fun n ↦ ∀ a ∈ ({0,h} : Finset ℕ), (n+a).Prime) X =
      primeCount (fun p ↦ (p+h).Prime) X := by
    simp [primeCount]
  rw [he] at hcount
  have hw := one_le_pairLoss hh
  refine ⟨G * pairLoss h, one_le_mul_of_one_le_of_one_le hG hw, ?_, ?_⟩
  · have ht := logarithmicDenominatorBound_proof 2 M 8 (M*N) N hM (by decide) (by decide)
      (fun p hp h ↦ Nat.dvd_factorial hp.pos h) le_rfl
    rw [mul_comm G]
    simpa only [Nat.cast_add,Nat.cast_one] using
      (ht.trans (roughDenominator_shift hh Z)).trans (mul_le_mul_of_nonneg_left hrough
        (zero_le_one.trans hw))
  · have h₁ := div_le_div_of_nonneg_right hcount (zero_le_one.trans hw)
    rw [add_div, add_div, div_div] at h₁
    refine h₁.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
    · exact div_le_self (by positivity) hw
    · exact (div_le_self (by positivity) hw).trans (div_le_self (by positivity) (one_le_pow₀ hG))

theorem uniformPairLaw_proof : uniformPairLaw := by
  let P (X : ℕ) (y : ℝ) := ∃ h : ℕ, 0 < h ∧ y =
    (primeCount (fun p ↦ (p+h).Prime) X : ℝ) / pairLoss h
  obtain ⟨C,hC⟩ := eventually_log_normalized_family (P := P) (r := 2) (M := Nat.factorial 8)
    (by decide) (Nat.factorial_pos _) (by
      rintro X N hN _ ⟨h,hh,rfl⟩
      exact pair_finite X N hN h hh)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with X hx hX h hh
  have hw := zero_lt_one.trans_le (one_le_pairLoss hh)
  have ht := (hx _ ⟨h,hh,rfl⟩).trans (le_max_right 1 C)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hw] at ht
  exact ht

end RokickiConstant.PrimeTupleSelberg
