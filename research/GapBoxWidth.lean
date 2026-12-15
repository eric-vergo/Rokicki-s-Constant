/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxTargets
import research.GapLiftChargeRate

/-! # Matching the binary cap to the product of the bases -/

open Filter Real
namespace RokickiConstant.GapModel
namespace Box

noncomputable def width (B i : ℕ) := Nat.log B (2 ^ criticalWidth i) + 1

noncomputable def aim (B i : ℕ) := i + width B i - 1

variable {B : ℕ}

lemma width_mono (B : ℕ) : Monotone (width B) := fun _ _ h ↦
  Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (critical_mono h)))

lemma width_pos (B i : ℕ) : 0 < width B i := Nat.succ_pos _

lemma width_le (hB : 2 < B) (i : ℕ) : width B i ≤ criticalWidth i :=
  Nat.log_lt_of_lt_pow (by positivity) (Nat.pow_lt_pow_left hB (critical_pos i).ne')

lemma width_pow (B i : ℕ) : B^width B i ≤ B * 2^criticalWidth i := by
  rw [width,pow_succ']
  exact Nat.mul_le_mul_left B (Nat.pow_log_le_self _ (by positivity))

lemma width_lower (hB : 2 < B) {d : ℝ} (hd : log B < d) :
    ∀ᶠ n : ℕ in atTop, log (log n) ≤ d*width B n := by
  have hb : (2:ℝ) < B := by exact_mod_cast hB
  have hl := log_pos (by linarith : (1:ℝ) < B)
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hd' : log 2 < d*log 2/log B := by
    rw [lt_div_iff₀ hl]
    nlinarith
  filter_upwards [critical_lower hd'] with n hn
  refine hn.trans ?_
  have he : (2:ℝ)^criticalWidth n < (B:ℝ)^width B n := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < B by omega) (2^criticalWidth n)
  have hs := log_lt_log (by positivity) he
  rw [log_pow,log_pow] at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hl]
  nlinarith only [mul_le_mul_of_nonneg_left hs.le (hl.trans hd).le]

lemma aim_ge (B i : ℕ) : i ≤ aim B i := by
  have := width_pos B i
  unfold aim
  omega

lemma aim_mono (B : ℕ) : StrictMono (aim B) := by
  intro i j hij
  have := width_mono B hij.le
  have := width_pos B i
  unfold aim
  omega

lemma tiny_aim (hB : 2 < B) {H : ℕ → ℕ} (ht : tinyCap H) :
    tinyCap (fun i ↦ H i + 2*H (aim B i)) := by
  intro ε he
  have hδ : 0 < ε/5 := by positivity
  filter_upwards [width_le_shell, ht _ hδ,(aim_mono B).tendsto_atTop.eventually (ht _ hδ),
    eventually_ge_atTop 2] with i hi hh hh' hp
  have ha := aim_ge B i
  have hu : aim B i ≤ 2*i := by
    have := (width_le hB i).trans (critical_mono (show i ≤ 2*i by omega))
    unfold aim
    omega
  have h₂ : (2:ℝ) ≤ i := by exact_mod_cast hp
  have hl := log_le_log (by linarith : (0:ℝ) < i) (Nat.cast_le.mpr ha)
  have hg : log (aim B i) ≤ 2*log i := by
    refine (log_le_log (Nat.cast_pos.mpr (show 0 < aim B i by omega)) (Nat.cast_le.mpr hu)).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num) h₂]
  have hm := log_le_log (log_pos (by linarith : (1:ℝ) < i)) hl
  push_cast
  linarith only [hh,hh',mul_le_mul_of_nonneg_left hg he.le,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (H (aim B i)))]

end Box

end RokickiConstant.GapModel
