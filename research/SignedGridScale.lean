/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ProportionalDensity

/-! # Stability of the order cutoff over proportional index ranges -/

open Filter Real Topology
namespace RokickiConstant.Stammer

private theorem index_upper :
    ∀ᶠ k : ℕ in atTop, k * log (oddPrime k) ≤ 2 * (oddPrime k:ℝ) := by
  have hp : Tendsto (fun x : ℕ ↦ (Nat.count Nat.Prime x : ℝ) * log x / x) atTop
      (𝓝 1) := by
    have h := PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl (by decide) one_pos
    simpa [PNT.classCount, Nat.count_eq_card_filter_range, Nat.mod_one] using h
  filter_upwards [(hp.comp oddPrime_strictMono.tendsto_atTop).eventually_le_const
      (by norm_num : (1:ℝ) < 2)] with k h
  have ht : (1:ℝ) < oddPrime k := by exact_mod_cast (prime_oddPrime k).one_lt
  dsimp only [Function.comp_apply] at h
  rw [show Nat.count Nat.Prime (oddPrime k) = k+1 from
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _, Nat.cast_add, Nat.cast_one,
      div_le_iff₀ (by linarith)] at h
  linarith [log_pos ht]

private theorem ratio_control {X Y n k c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hy : 1 < Y) (hyx : Y ≤ X) (hn : X / (2 * log X) ≤ n)
    (hk : k * log Y ≤ 2*Y) (hs : c * n ≤ 2 * k) :
    X ^ (1/6 : ℝ) * log Y ^ 8 ≤ (8/c) * Y ^ (1/6 : ℝ) * log X ^ 8 := by
  have hl := log_pos hy
  have ht := log_le_log (by linarith) hyx
  have hx := hl.trans_le ht
  have h1 : 1 ≤ (8/c) * (log X/log Y) := one_le_mul_of_one_le_of_one_le
    ((one_le_div hc).mpr (by linarith)) ((one_le_div hl).mpr ht)
  have hu : X ≤ (8/c) * (log X/log Y) * Y := by
    rw [div_le_iff₀ (by positivity)] at hn
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ c * log Y by positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ log X * log Y by positivity),
      mul_le_mul_of_nonneg_right hk hx.le]
  have hu' := rpow_le_rpow (by linarith : 0 ≤ X) hu (by norm_num : (0:ℝ) ≤ 1/6)
  rw [mul_rpow (by positivity) (by linarith)] at hu'
  refine (mul_le_mul_of_nonneg_right (hu'.trans (mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le h1 (by norm_num)) (by positivity))) (pow_nonneg hl.le 8)).trans ?_
  rw [show 8 = 7+1 from rfl, pow_succ, pow_succ]
  field_simp
  rw [pow_succ (log X) 7, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le ht _) hx.le

theorem eventual_moving_cutoff {P : ℕ → ℕ}
    (ht : Tendsto (fun n ↦ log (oddPrime n)^8 * P n / (oddPrime n : ℝ) ^ (1/6 : ℝ))
      atTop (𝓝 0)) {c C : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ⌊c*n⌋₊ ≤ k → k ≤ n →
      C * log (oddPrime k)^8 * P n < (oddPrime k : ℝ) ^ (1/6 : ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp index_upper
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [proportional_index_lower, hm.eventually_ge_atTop (max (K:ℝ) 2),
    ht.eventually (gt_mem_nhds (by positivity : 0 < 1/((8/c)*C)))] with n hn he h k hk hkn
  have h₁ : K ≤ k := (Nat.le_floor ((le_max_left _ _).trans he)).trans hk
  have h₂ : c*n ≤ 2 * (k:ℝ) := by
    have hl : 2 ≤ c*n := (le_max_right _ _).trans he
    linarith [Nat.lt_floor_add_one (c*n), (Nat.cast_le (α := ℝ)).mpr hk]
  have hy : (1:ℝ) < oddPrime k := by exact_mod_cast (prime_oddPrime k).one_lt
  have hyx := Nat.cast_le (α := ℝ) |>.mpr (oddPrime_strictMono.monotone hkn)
  have hu := ratio_control hc hc' hy hyx hn (hK k h₁) h₂
  have hx : (0:ℝ) < oddPrime n := by linarith
  have hly := log_pos hy
  have hlx := log_pos (hy.trans_le hyx)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (8/c) * log (oddPrime n)^8 by positivity)
  linarith only [hu, mul_lt_mul_of_pos_right h (show 0 < log (oddPrime k)^8 by positivity)]

end RokickiConstant.Stammer
