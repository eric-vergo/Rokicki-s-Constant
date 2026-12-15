/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModTargets

/-! # Binary block capacity with growing amplitude -/

open Filter Real Topology
namespace RokickiConstant.GapModel
namespace MovingMod

noncomputable def width (θ : ℝ) (i : ℕ) := ⌈(1-θ)*criticalWidth i⌉₊

lemma width_pos {θ : ℝ} (h : θ < 1) (i : ℕ) : 0 < width θ i :=
  Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr h) (Nat.cast_pos.mpr (critical_pos i)))

lemma width_mono {θ : ℝ} (h : θ < 1) : Monotone (width θ) :=
  fun _ _ hij ↦ Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (critical_mono hij)) (sub_nonneg.mpr h.le))

lemma width_cap {θ : ℝ} (h : 0 ≤ θ) (i : ℕ) : width θ i ≤ criticalWidth i :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))

lemma width_lower {θ d : ℝ} (h : θ < 1) (hd : log 2 / (1-θ) < d) :
    ∀ᶠ i : ℕ in atTop, log (log i) ≤ d*width θ i := by
  have hp := sub_pos.mpr h
  have hd' : 0 < d := (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity :
    0 < log 2/(1-θ)).trans hd
  filter_upwards [critical_lower ((div_lt_iff₀ hp).mp hd)] with i hi
  rw [mul_assoc] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hd'.le)

private lemma width_upper {i : ℕ} (hi : 1 ≤ log (log i)) {θ : ℝ} (h : 0 ≤ θ) (ht : θ < 1) :
    (2:ℝ)^width θ i ≤ 4 * exp ((1-θ)*((√(log (log i))-1)*√(log (log i)))) := by
  let u := √(log (log i))
  let y := (u-1)*u
  have hh : 1 ≤ u := by simpa [u] using sqrt_le_sqrt hi
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have he : criticalWidth i = ⌊y/log 2⌋₊+1 := by
    change ⌊(√(max 1 (log (log i)))-1)*√(max 1 (log (log i)))/log 2⌋₊+1 = _
    rw [max_eq_right hi]
  have h₁ : (criticalWidth i:ℝ) ≤ y/log 2 + 1 := by
    rw [he,Nat.cast_add,Nat.cast_one]
    have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hh) (zero_le_one.trans hh)
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hw : (width θ i:ℝ) ≤ (1-θ)*(y/log 2)+2 := by
    have hp := sub_pos.mpr ht
    have hu := Nat.ceil_lt_add_one (show 0 ≤ (1-θ)*criticalWidth i by positivity)
    unfold width
    linarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  have hu := mul_le_mul_of_nonneg_right hw h₂.le
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ h₂.ne'] at hu
  have hv := exp_le_exp.mpr hu
  rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),
    two_mul,exp_add,exp_log (by norm_num : (0:ℝ) < 2)] at hv
  exact hv.trans_eq (by dsimp [y,u]; ring)

theorem width_budget {θ C : ℝ} (h : 0 ≤ θ) (ht : θ < 1) (hc : 0 < C)
    {Q : ℕ → ℕ} (hh : ∀ᶠ i : ℕ in atTop, (Q i:ℝ) ≤ C*log (log i)*exp (θ*log (log i))) :
    tinyCap (fun i ↦ Q i * 2^width θ i) := by
  intro ε hε
  let a := 1-θ
  have ha : 0 < a := sub_pos.mpr ht
  have hg : Tendsto (fun i : ℕ ↦ a * √(log (log i))) atTop atTop :=
    (tendsto_sqrt_atTop.comp loglog_grows).const_mul_atTop ha
  have hv := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hg).const_mul (4*C/a^4)
  rw [mul_zero] at hv
  filter_upwards [hh,hv.eventually (gt_mem_nhds hε),loglog_grows.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with i hi hl hu hn
  let u := √(log (log i))
  have hs : u^2 = log (log i) := sq_sqrt (zero_le_one.trans hu)
  have hx : exp (u^2) = log i := by rw [hs,exp_log (log_pos (by exact_mod_cast hn))]
  have hw : (2:ℝ)^width θ i ≤ 4*exp (a*((u-1)*u)) := width_upper hu h ht
  change 4*C/a^4*((a*u)^4*exp (-(a*u))) < ε at hl
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← hs] at hi ⊢
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hi hw (by positivity) (by positivity))
    (sq_nonneg u)).trans ?_
  rw [← hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl.le (exp_pos _).le)
  apply le_of_eq
  calc
    _ = 4*C*u^4*exp (θ*u^2+a*((u-1)*u)) := by rw [exp_add]; ring
    _ = _ := by
      rw [show θ*u^2+a*((u-1)*u) = -(a*u)+u^2 by unfold a; ring, exp_add]
      field_simp

end MovingMod

end RokickiConstant.GapModel
