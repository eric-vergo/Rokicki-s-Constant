/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapJointTargets

/-! # Selecting a rational target outside an arbitrary translated dyadic grid -/

open Filter Finset
namespace RokickiConstant.GapModel

theorem dyadic_sub {u v : ℝ} (hu : dyadic u) (hv : dyadic v) : dyadic (u-v) := by
  obtain ⟨k,z,hz⟩ := hu
  obtain ⟨j,w,hw⟩ := hv
  refine ⟨k+j, 2^j*z - 2^k*w, ?_⟩
  push_cast
  rw [← hz, ← hw, pow_add]
  ring

theorem not_dyadic_third (n : ℕ) : ¬dyadic (1/(3*2^n)) := by
  rintro ⟨k,z,hz⟩
  rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity)] at hz
  have hd : (3:ℤ) ∣ 2^k := by
    refine ⟨z*2^n, ?_⟩
    exact_mod_cast (show (2:ℝ)^k = 3*(z*2^n) by rw [hz]; ring)
  exact (by decide : ¬(3:ℤ) ∣ 2)
    ((Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (3:ℤ)).dvd_of_dvd_pow hd)

theorem exists_rat_off_grid {a b : ℝ} (hab : a < b) (u : ℝ) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo a b ∧ ¬dyadic (q-u) := by
  obtain ⟨r, hl, hu⟩ := exists_rat_btwn hab
  by_cases hr : dyadic (r-u)
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) (by norm_num : (1/2:ℝ) < 1)
    rw [div_pow, one_pow] at hn
    have ht : (1:ℝ)/(3*2^n) < b-r := (one_div_le_one_div_of_le (by positivity)
      (show (2:ℝ)^n ≤ 3*2^n by linarith [show 0 < (2:ℝ)^n by positivity])).trans_lt hn
    refine ⟨r + 1/(3*2^n), ?_, ?_⟩
    · push_cast
      exact ⟨lt_add_of_lt_of_nonneg hl (by positivity), by linarith⟩
    · push_cast
      intro h
      have hd := dyadic_sub h hr
      rw [show (r : ℝ)+1/(3*2^n)-u-(r-u) = 1/(3*2^n) by ring] at hd
      exact not_dyadic_third n hd
  exact ⟨r, ⟨hl,hu⟩, hr⟩

theorem dyadic_of_eventuallyEq {x y : ℕ → ℕ} {u v : ℝ} (hx : HasSum (term x) u)
    (hy : HasSum (term y) v) (he : x =ᶠ[atTop] y) : dyadic (u-v) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have ht : (∑' n, term x (n+N)) = ∑' n, term y (n+N) :=
    tsum_congr fun n ↦ by rw [term, term, hN _ (by omega)]
  have hs (z : ℕ → ℕ) : ∑ n ∈ range N, term z n = (code N z : ℝ) / 2^N := by
    simpa using code_sum 0 N z
  refine ⟨N, (code N x : ℤ) - code N y, ?_⟩
  rw [← hx.tsum_eq, ← hy.tsum_eq, ← hx.summable.sum_add_tsum_nat_add N,
    ← hy.summable.sum_add_tsum_nat_add N, ht, add_sub_add_right_eq_sub, hs, hs]
  push_cast
  field_simp

end RokickiConstant.GapModel
