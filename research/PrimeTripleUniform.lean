/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTripleSupport

/-! # A uniform upper bound for three translated primes -/

open Finset Real Filter
namespace RokickiConstant.PrimeTupleSelberg
open PNT

private theorem triple_localCount {h k : ℕ} (hh : 0 < h) (hk : h < k) {p : ℕ}
    (hp : p.Prime) (hd : ¬ p ∣ Nat.factorial 81*h*k*(k-h)) :
    2 * ({0,h,k} : Finset ℕ).card < p ∧
      localCount {0,h,k} p p = ({0,h,k} : Finset ℕ).card := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [hp.dvd_mul, not_or] at hd
  have ht : 81 < p := lt_of_not_ge fun h' ↦ hd.1.1.1 (Nat.dvd_factorial hp.pos h')
  have hu := mt (ZMod.natCast_eq_zero_iff h p).mp hd.1.1.2
  have hv := mt (ZMod.natCast_eq_zero_iff k p).mp hd.1.2
  have hw := mt (ZMod.natCast_eq_zero_iff (k-h) p).mp hd.2
  rw [Nat.cast_sub hk.le, sub_eq_zero] at hw
  rw [localCount_prime]
  simp [Ne.symm hh.ne', Ne.symm (hh.trans hk).ne', hk.ne, hu, hv, (Ne.symm hw), show 6 < p by omega]

private theorem triple_weight {h k : ℕ} (hh : 0 < h) (hk : h < k) :
    1 ≤ tripleLoss h * tripleLoss k * tripleLoss (k-h) :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_tripleLoss hh) (one_le_tripleLoss (hh.trans hk)))
    (one_le_tripleLoss (Nat.sub_pos_of_lt hk))

private theorem triple_finite (X N : ℕ) (hN : 0 < N) (h k : ℕ) (hh : 0 < h) (hk : h < k) :
    ∃ G : ℝ, 1 ≤ G ∧ (log ((N : ℝ)+1) / Nat.factorial 81)^3 / 2 ≤ G ∧
      (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) X : ℝ) /
        (tripleLoss h * tripleLoss k * tripleLoss (k-h)) ≤
        (((Nat.factorial 81*N)^3:ℕ):ℝ)+1 + X/G + ((((Nat.factorial 81*N)^3:ℕ):ℝ)+1)^4 := by
  let M := Nat.factorial 81
  let Z := (M*N)^3
  have hM : 0 < M := Nat.factorial_pos _
  have hZ : 0 < Z := pow_pos (Nat.mul_pos hM hN) _
  obtain ⟨G,hG,hrough,hcount⟩ := finite_bound_of_localCount ({0,h,k} : Finset ℕ)
    (M := M*h*k*(k-h)) hZ (fun _ hp hd ↦ triple_localCount hh hk hp hd) X
  have hc : ({0,h,k} : Finset ℕ).card = 3 := by
    simp [Ne.symm hh.ne', Ne.symm (hh.trans hk).ne', hk.ne]
  rw [hc] at hrough
  have he : primeCount (fun n ↦ ∀ a ∈ ({0,h,k} : Finset ℕ), (n+a).Prime) X =
      primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) X := by
    simp [primeCount]
  rw [he] at hcount
  have hw := triple_weight hh hk
  refine ⟨G * _, one_le_mul_of_one_le_of_one_le hG hw, ?_, ?_⟩
  · have ht := logarithmicDenominatorBound_proof 3 M 81 (M*N) N hM (by decide) (by decide)
      (fun p hp h ↦ Nat.dvd_factorial hp.pos h) le_rfl
    have h₁ := triple_shift (M := M) dvd_rfl hh Z
    have h₂ := triple_shift (M := M*h) (dvd_mul_right _ _) (hh.trans hk) Z
    have h₃ := triple_shift (M := M*h*k) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (Nat.sub_pos_of_lt hk) Z
    rw [mul_comm G, mul_assoc (tripleLoss h), mul_assoc, mul_assoc]
    push_cast at ht
    exact ht.trans (h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
      (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left hrough
        (zero_le_one.trans (one_le_tripleLoss (Nat.sub_pos_of_lt hk)))))
          (zero_le_one.trans (one_le_tripleLoss (hh.trans hk)))))
            (zero_le_one.trans (one_le_tripleLoss hh))))
  · have h₁ := div_le_div_of_nonneg_right hcount (zero_le_one.trans hw)
    rw [add_div, add_div, div_div] at h₁
    refine h₁.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
    · exact div_le_self (by positivity) hw
    · exact (div_le_self (by positivity) hw).trans (div_le_self (by positivity) (one_le_pow₀ hG))

theorem uniformTripleLaw_proof : uniformTripleLaw := by
  let P (X : ℕ) (y : ℝ) := ∃ h k : ℕ, 0 < h ∧ h < k ∧ y =
    (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) X : ℝ) /
      (tripleLoss h * tripleLoss k * tripleLoss (k-h))
  obtain ⟨C,hC⟩ := eventually_log_normalized_family (P := P) (r := 3) (M := Nat.factorial 81)
    (by decide) (Nat.factorial_pos _) (by
      rintro X N hN _ ⟨h,k,hh,hk,rfl⟩
      exact triple_finite X N hN h k hh hk)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with X hx hX h k hh hk
  have hw := zero_lt_one.trans_le (triple_weight hh hk)
  have ht := (hx _ ⟨h,k,hh,hk,rfl⟩).trans (le_max_right 1 C)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hw] at ht
  exact ht

end RokickiConstant.PrimeTupleSelberg
