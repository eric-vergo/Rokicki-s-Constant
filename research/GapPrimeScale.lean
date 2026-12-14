/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapMeanScaleTargets
import RokickiConstantPNT.DigitDensity

/-! # Inverting the prime number theorem at the zero-based all-prime index -/

open Filter Real Topology
namespace RokickiConstant.GapCarry

noncomputable abbrev allPrime (n : ℕ) := Nat.nth Nat.Prime n

theorem prime_scale :
    Tendsto (fun n : ℕ ↦ (allPrime n : ℝ) / (n * log n)) atTop (𝓝 1) := by
  have hp := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp' : Tendsto (fun n ↦ (allPrime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hL := tendsto_log_atTop.comp hp'
  have hc : Tendsto (fun n : ℕ ↦ n * log (allPrime n) / allPrime n) atTop (𝓝 1) := by
    have ht : Tendsto (fun x : ℕ ↦ (Nat.count Nat.Prime x : ℝ) * log x / x) atTop (𝓝 1) := by
      simpa [PNT.classCount, Nat.count_eq_card_filter_range, Nat.mod_one] using
        PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl (by decide) one_pos
    simpa [Function.comp_def, allPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
      using ht.comp hp
  have hr : Tendsto (fun n : ℕ ↦ log n / log (allPrime n)) atTop (𝓝 1) := by
    have h₁ := (hc.log one_ne_zero).div_atTop hL
    have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
    have h₃ := ((h₁.sub h₂).add_const 1)
    rw [sub_zero, zero_add] at h₃
    refine h₃.congr' ?_
    filter_upwards [hp'.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with n hn hn'
    have h : 0 < (allPrime n : ℝ) := by linarith
    have hh := log_pos hn
    simp only [Function.comp_apply, id_eq]
    rw [log_div (by positivity) h.ne', log_mul (by positivity) hh.ne']
    field_simp
    ring
  have hf := (hc.mul hr).inv₀ (by norm_num)
  rw [one_mul, inv_one] at hf
  refine hf.congr' ?_
  filter_upwards [hp'.eventually (eventually_gt_atTop 1)] with n hn
  have hh := log_pos hn
  rw [div_mul_div_comm]
  field_simp

theorem index_scale {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (m n : ℝ) * log (m n) / (n * log n)) atTop (𝓝 c) := by
  have ht := (hm.log hc.ne').div_atTop (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hu := hm.mul (ht.add_const 1)
  rw [zero_add, mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hm.eventually (lt_mem_nhds hc), eventually_gt_atTop 1] with n h hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := log_pos hn'
  have h₀ : 0 < (n : ℝ) := by linarith
  have h' : 0 < (m n : ℝ) := by simpa using (lt_div_iff₀ h₀).mp h
  simp only [Function.comp_apply]
  rw [log_div h'.ne' h₀.ne']
  field_simp
  ring

theorem scale_transport {f : ℕ → ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / (n * log n)) atTop (𝓝 1))
    {m : ℕ → ℕ} (ht : Tendsto m atTop atTop) {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ f (m n) / (n * log n)) atTop (𝓝 c) := by
  have hg := (hf.comp ht).mul (index_scale hc hm)
  rw [one_mul] at hg
  refine hg.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  have hp : 1 < (m n : ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  have h₀ : 0 < (m n : ℝ) := by linarith
  simp only [Function.comp_apply]
  field_simp

end RokickiConstant.GapCarry
