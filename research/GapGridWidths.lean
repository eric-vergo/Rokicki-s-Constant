/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridCharge

/-! # Rounded lengths and the asymptotic cost of two kinds of windows -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod

noncomputable def afterWidth (θ C : ℝ) (n : ℕ) :=
  ⌊((1-θ)*log (log n)+C)/log 2⌋₊ + 2

lemma depth_lower (θ : ℝ) (n : ℕ) :
    θ*log (log n) < (depthAt θ n:ℝ)*log 2 + log 2 := by
  have h := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp
    (Nat.lt_floor_add_one (θ*log (log n)/log 2))
  simpa [depthAt,add_mul] using h

lemma afterWidth_lower (θ C : ℝ) (n : ℕ) :
    (1-θ)*log (log n)+C + log 2 < (afterWidth θ C n:ℝ)*log 2 := by
  have h := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp
    (Nat.lt_floor_add_one (((1-θ)*log (log n)+C)/log 2))
  unfold afterWidth
  push_cast
  linarith

lemma cost_bound {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ log n) :
    0 < a*(log (2*n)+1) ∧ log (a*(log (2*n)+1)) ≤ log (log n)+log (a*3) := by
  have h : 0 < (n:ℝ) := by
    by_contra! he
    rw [he.antisymm (Nat.cast_nonneg _),log_zero] at hn
    norm_num at hn
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) h.ne']
  have hp : 0 < a*(log 2+log n+1) :=
    mul_pos ha (by linarith [log_pos (by norm_num : (1:ℝ)<2)])
  refine ⟨hp,?_⟩
  rw [← log_mul (by linarith : log n ≠ 0) (by positivity)]
  apply log_le_log hp
  rw [show log n * (a*3) = a*(3*log n) by ring]
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma charge_rate {E B : ℕ → ℕ} {θ C : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < 1) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, n ≤ afterWidth θ C n*(E n+1) + depthAt θ n*(B n+1))
    (t : ℝ) (ht : t < log 2) : ∀ᶠ n : ℕ in atTop,
      t*n ≤ ((1-θ)*E n + θ*B n)*log (log n) := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hd := sub_pos.mpr h₁
  let K := (C+2*log 2)/(1-θ)
  have hk : 0 < K := by unfold K; positivity
  apply rate_of_cost (K := K) _ t ht
  filter_upwards [h,loglog_grows.eventually_ge_atTop 0] with n hn hy
  change 0 ≤ log (log n) at hy
  have he : (depthAt θ n:ℝ)*log 2 ≤ θ*log (log n) :=
    (le_div_iff₀ h₂).mp (Nat.floor_le (by positivity))
  have hl : (afterWidth θ C n:ℝ)*log 2 ≤ (1-θ)*log (log n)+C+2*log 2 := by
    unfold afterWidth
    rw [Nat.cast_add, Nat.cast_ofNat,add_mul]
    exact add_le_add_left ((le_div_iff₀ h₂).mp (Nat.floor_le (by positivity))) _
  have hc : (n:ℝ) ≤ afterWidth θ C n*((E n:ℝ)+1)+depthAt θ n*((B n:ℝ)+1) := by
    exact_mod_cast hn
  have hu : (E n+1:ℝ)*(C+2*log 2) ≤ ((1-θ)*E n+θ*B n+1)*K := by
    rw [show C+2*log 2 = (1-θ)*K by exact (mul_div_cancel₀ _ hd.ne').symm,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hk.le
    nlinarith [mul_nonneg h₀ (Nat.cast_nonneg (α := ℝ) (B n))]
  linarith only [mul_le_mul_of_nonneg_right hc h₂.le,
    mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ E n + 1),
    mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ B n + 1), hu]

end RokickiConstant.GapModel.MovingMod
