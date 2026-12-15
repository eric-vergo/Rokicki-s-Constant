/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagScale

/-! # Uniform logarithmic majorants for the progression and lattice costs -/

open Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag

private theorem cost_bound {n H R : ℕ} {T V : ℝ} (hn : 0 < n) (hr : 0 < R)
    (ht : 1 ≤ T) (hv : 0 ≤ V) (hL : exp 2 * (1 + log R) ≤ T)
    (hh : 1 + 2 * (H:ℝ) ≤ T) (hr' : (R:ℝ)^2 * T^8 ≤ n) (hv' : T^8 * V ≤ n) :
    logErrorCost n H R V ≤ 3 / T := by
  have ht' : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have hp : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hlog := log_nonneg hp
  have hh' : 1 + (H:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hR : (R:ℝ)^2 / n ≤ 1 / T^8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hr'
  have hr₁ : (R:ℝ) / n ≤ 1 / T^8 :=
    (div_le_div_of_nonneg_right (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0))
      (Nat.cast_nonneg _)).trans hR
  have hV : V / n ≤ 1 / T^8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm V]
    exact hv'
  unfold logErrorCost
  dsimp only
  rw [add_div, mul_div_right_comm (R:ℝ), ← mul_div_assoc ((R:ℝ)^2),
    mul_div_right_comm ((R:ℝ)^2)]
  calc
    _ ≤ T * (T^2 * (1 / T^8 + 1 / T^8 * T) + T^4 * (1 / T^8 * T)) := by gcongr
    _ ≤ 3 / T := by
      field_simp
      nlinarith only [one_le_pow₀ ht (n:=4),pow_le_pow_right₀ ht (by decide : 1 ≤ 4),
        pow_le_pow_right₀ ht (by decide : 3 ≤ 4)]

theorem error_limit {A : ℕ} {H : ℕ → ℕ} {V : ℕ → ℝ}
    (hh : ∀ᶠ n : ℕ in atTop, 0 < H n ∧ (H n : ℝ) ≤ (log n)^A)
    (hv : ∀ᶠ n : ℕ in atTop, 0 ≤ V n)
    (hs : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (log n)^k * V n / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ logErrorCost n (H n) (cutoff n) (V n)) atTop (𝓝 0) := by
  let T := fun n : ℕ ↦ (log n)^(A+2)
  have ht : Tendsto T atTop atTop :=
    (tendsto_pow_atTop (by omega : A+2 ≠ 0)).comp log_top
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (3:ℝ))).div_atTop ht)
  · filter_upwards [hv] with n hn
    unfold logErrorCost
    dsimp only
    positivity
  filter_upwards [hh,hv,cutoff_top.eventually_gt_atTop 0,eventually_gt_atTop 1,
    log_top.eventually_ge_atTop (2 * exp 2), log_top.eventually_ge_atTop 3,
    cutoff_ratio.eventually_le_const (by norm_num : (1:ℝ)/3 < 1),
    (hs ((A+2)*8)).eventually_le_const zero_lt_one,
    (log_power_ratio ((A+2)*8) (by norm_num : (0:ℝ)<1/3)).eventually_le_const zero_lt_one]
      with n hn h₀ hr hn' hL hl hc hV hR
  have hl' : 1 ≤ log n := by linarith
  have hp : 0 < log n := by linarith
  have hT : 1 ≤ T n := one_le_pow₀ hl'
  apply cost_bound (by omega) hr hT h₀
  · have hu := (div_le_iff₀ hp).mp hc
    have he : (log n)^2 ≤ T n := pow_le_pow_right₀ hl' (by omega : 2 ≤ A+2)
    refine le_trans ?_ he
    nlinarith only [mul_le_mul_of_nonneg_right hL hp.le,
      mul_le_mul_of_nonneg_left (show 1 + log (cutoff n) ≤ 2 * log n by linarith) (exp_pos 2).le]
  · have he : (log n)^(A+1) ≤ T n := pow_le_pow_right₀ hl' (by omega : A+1 ≤ A+2)
    refine le_trans ?_ he
    rw [pow_succ]
    nlinarith only [hn.2,one_le_pow₀ hl' (n:=A),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ (log n)^A by positivity)]
  · let r := (n:ℝ)^((1:ℝ)/3)
    have hc' : (cutoff n:ℝ) ≤ r := Nat.floor_le (by positivity)
    have hr' : T n ^ 8 ≤ r := by
      unfold T
      rw [← pow_mul]
      exact (div_le_iff₀ (by positivity)).mp hR |>.trans (one_mul _).le
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hc' 2) hr' (by positivity)
      (sq_nonneg _)).trans_eq ?_
    rw [← pow_succ]
    unfold r
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show (1:ℝ)/3 * ((2+1:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
  · unfold T
    rw [← pow_mul]
    simpa using (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hV

end RokickiConstant.MarkedMoments.Lag
