/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftScale
import research.GapLiftSieve

/-! # A full interval with a quantitative edit bound -/

open Filter Real
namespace RokickiConstant.GapModel

private theorem double_scale {M N : ℕ} (P : LiftPlan M N)
    (hs : liftBudget P.L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (P.cap (2*n):ℝ)*log (log n) ≤ 2*δ*log n := by
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  filter_upwards [ht.eventually (hs P.B M δ hδ),eventually_gt_atTop 1] with n h hn
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < log n := log_pos (by linarith)
  have hh := log_le_log (by norm_num) hx
  have hl := log_le_log hp (log_le_log (by positivity)
    (Nat.cast_le.mpr (show n ≤ 2*n by omega)))
  unfold LiftPlan.cap
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans (h.trans ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  nlinarith

theorem LiftPlan.rate_of_budget {M N : ℕ} (P : LiftPlan M N) {d c : ℝ}
    (hc : d < c) (hs : liftBudget P.L)
    (hw : ∀ᶠ n : ℕ in atTop, log (log n) ≤ d*P.L n) (w : ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, edits (P.output w) primes n * log (log n) ≤ c*n := by
  obtain ⟨C,hC,hr⟩ := retries
  let δ := min (1/2:ℝ) ((c-d)/(2+4*C))
  have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr hc; positivity
  have hl : δ ≤ 1/2 := min_le_left ..
  have hu : δ*(2+4*C) ≤ c-d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  filter_upwards [double_scale P hs hδ,hr,loglog_grows.eventually_ge_atTop 1,
    eventually_gt_atTop 1,hw] with n h h₁ h₂ hn hw
  let b := P.cap (2*n)
  have hb : P.L (2*n) ≤ b := by
    refine (Nat.lt_two_pow_self (n := P.L (2*n))).le.trans ?_
    exact (Nat.le_mul_of_pos_left _ P.pos).trans (Nat.le_add_left ..)
  have hb' := (P.width _).trans_le hb
  have hx : 0 < log n := log_pos (by exact_mod_cast hn)
  have ht := log_le_self (show 0 ≤ (n:ℝ) by positivity)
  have hy : 1 ≤ log (log n) := h₂
  have hg : (b:ℝ)*log (log n) ≤ 2*δ*n :=
    h.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hl' : P.L (2*n) ≤ n := by
    apply hb.trans
    have hl : 2*δ*n ≤ (n:ℝ) := by nlinarith
    exact Nat.cast_le.mp ((le_mul_of_one_le_right (by positivity) hy).trans (hg.trans hl))
  have hsmall : log (log n) ≤ 2*δ*n :=
    (le_mul_of_one_le_left (by linarith) (show (1:ℝ) ≤ b by exact_mod_cast hb')).trans hg
  have hs : (shortCount b (3*n):ℝ)*log (log n) ≤ 2*C*δ*n := by
    apply le_of_mul_le_mul_right _ hx
    calc
      _ = (shortCount b (3*n):ℝ)*log n * log (log n) := by ring
      _ ≤ (C*n*b)*log (log n) :=
        mul_le_mul_of_nonneg_right (h₁ b hb') (by linarith)
      _ = C*n*(b*log (log n)) := by ring
      _ ≤ C*n*(2*δ*log n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  let E := edits (P.output w) primes n
  have hec : (E:ℝ)*P.L n ≤ n + (P.L n:ℝ) + 2*shortCount b (3*n)*P.L n := by
    exact_mod_cast P.edit_count w (by omega : 0 < n) hl'
  apply le_of_mul_le_mul_right _ (show 0 < (P.L n:ℝ) by exact_mod_cast P.width n)
  calc
    _ = (E:ℝ)*P.L n * log (log n) := by ring
    _ ≤ (n + (P.L n:ℝ) + 2*shortCount b (3*n)*P.L n)*log (log n) :=
      mul_le_mul_of_nonneg_right hec (by linarith)
    _ = n*log (log n) + P.L n*(log (log n) + 2*(shortCount b (3*n)*log (log n))) := by ring
    _ ≤ n*(d*P.L n) + P.L n*(2*δ*n+2*(2*C*δ*n)) :=
      add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ c*n*P.L n := by
      linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)*P.L n)]

private theorem rate {M N : ℕ} (P : LiftPlan M N) {d c : ℝ} (hd : log 2 < d)
    (hc : d < c) (he : P.L = liftWidth d) (w : ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, edits (P.output w) primes n * log (log n) ≤ c*n := by
  apply P.rate_of_budget hc _ _ w
  · rw [he]
    exact fun B M _ ↦ lift_scale B M hd
  · filter_upwards with n
    have hd' : 0 < d := (log_pos (by norm_num)).trans hd
    rw [mul_comm,← div_le_iff₀ hd',he,liftWidth,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le

theorem fastLiftLaw_proof : fastLiftLaw := by
  intro M N hm c hc
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨P,he⟩ := lift_plan M N hm hd
  obtain ⟨a,b,hab,ht⟩ := P.interval
  refine ⟨a,b,hab,fun y hy ↦ ?_⟩
  obtain ⟨x,⟨w,hw,rfl⟩,hs⟩ := ht y hy
  obtain ⟨hu,hv,hp,hq⟩ := P.properties hw
  exact ⟨_,hu,hv,hp,hq,hs,rate P hd hd' he w⟩

end RokickiConstant.GapModel
