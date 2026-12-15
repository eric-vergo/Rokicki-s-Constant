/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftCriticalTargets
import research.GapDenseLift

/-! # Critical upper edit rate with one schedule for all tolerances -/

open Filter Real Topology
namespace RokickiConstant.GapModel

private noncomputable def root (n : ℕ) := √(max 1 (log (log n)))
noncomputable def criticalWidth (n : ℕ) := ⌊(root n - 1)*root n / log 2⌋₊ + 1

private theorem root_ge (n : ℕ) : 1 ≤ root n := by
  simpa only [root,sqrt_one] using sqrt_le_sqrt (le_max_left (1:ℝ) (log (log n)))

private theorem root_grows : Tendsto root atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun _ ↦ le_max_right ..) loglog_grows)

private theorem width_mono : Monotone criticalWidth := by
  intro i j h
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hm : root i ≤ root j := by
    unfold root
    apply sqrt_le_sqrt
    by_cases hi : 1 < i
    · have hii : 1 < (i:ℝ) := by exact_mod_cast hi
      exact max_le_max le_rfl (log_le_log (log_pos hii)
        (log_le_log (by positivity) (Nat.cast_le.mpr h)))
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul (sub_le_sub hm le_rfl) hm (zero_le_one.trans (root_ge i))
      (sub_nonneg.mpr (root_ge j))) hl.le))

private theorem root_sq {n : ℕ} (h : 1 ≤ log (log n)) : root n ^ 2 = log (log n) := by
  rw [root,max_eq_right h,sq_sqrt (zero_le_one.trans h)]

theorem critical_budget : liftBudget criticalWidth := by
  intro B M δ hδ
  have hv := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp root_grows).const_mul
    ((B:ℝ)+2*M)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hδ),loglog_grows.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with n h hn hn'
  let u := root n
  let y := (u-1)*u
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hu : 1 ≤ u := root_ge n
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hu) (zero_le_one.trans hu)
  have hs : u^2 = log (log n) := root_sq hn
  have hx : exp (u^2) = log n := by rw [hs,exp_log (log_pos (by exact_mod_cast hn'))]
  have hp : (2:ℝ)^⌊y/log 2⌋₊ ≤ exp y := by
    conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr ((le_div_iff₀ ht).mp (Nat.floor_le (by positivity : 0 ≤ y/log 2)))
  change (B+2*(M:ℝ))*(u^2*exp (-u)) < δ at h
  change ((B+M*2^(⌊y/log 2⌋₊+1) : ℕ):ℝ)*log (log n) ≤ δ*log n
  push_cast
  rw [pow_succ,← hs,← hx]
  calc
    _ ≤ ((B:ℝ)+2*M)*exp y*u^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) M),
        mul_le_mul_of_nonneg_left (one_le_exp hy) (Nat.cast_nonneg (α := ℝ) B)]
    _ = ((B:ℝ)+2*M)*(u^2*exp (-u))*exp (u^2) := by
      rw [show y = -u+u^2 by unfold y; ring,exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.le (exp_pos _).le

theorem critical_lower {d : ℝ} (hd : log 2 < d) :
    ∀ᶠ n : ℕ in atTop, log (log n) ≤ d*criticalWidth n := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hp := ht.trans hd
  filter_upwards [root_grows.eventually_ge_atTop (d/(d-log 2)),
    loglog_grows.eventually_ge_atTop 1] with n h hn
  have hu := (div_le_iff₀ (sub_pos.mpr hd)).mp h
  rw [← root_sq hn]
  calc
    _ ≤ d*((root n - 1)*root n / log 2) := by
      rw [← mul_div_assoc, le_div_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans (root_ge n))]
    _ ≤ _ := by
      rw [criticalWidth,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hp.le

/-- One plan works throughout the interval of targets, independent of tolerance. -/
theorem critical_plan (M N : ℕ) (hm : 0 < M) :
    ∃ P : LiftPlan M N, P.L = criticalWidth :=
  plan_of_budget M N hm width_mono (fun _ ↦ Nat.succ_pos _) critical_budget

theorem criticalLiftLaw_proof : criticalLiftLaw := by
  intro M N hm
  obtain ⟨P,he⟩ := critical_plan M N hm
  obtain ⟨a,b,hab,ht⟩ := P.interval
  refine ⟨a,b,hab,fun y hy ↦ ?_⟩
  obtain ⟨x,⟨w,hw,rfl⟩,hs⟩ := ht y hy
  obtain ⟨hu,hv,hp,hq⟩ := P.properties hw
  refine ⟨_,hu,hv,hp,hq,hs,fun c hc ↦ ?_⟩
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  exact P.rate_of_budget hd' (by rw [he]; exact critical_budget) (by rw [he]; exact critical_lower hd) w

end RokickiConstant.GapModel
