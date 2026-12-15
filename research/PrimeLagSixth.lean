/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagShift
import research.PrimeLagCost

/-! # A signed test with all products of moduli within the progression range -/

open Filter Real Topology
namespace RokickiConstant.MarkedMoments.Lag

noncomputable def sixth (n : ℕ) := ⌊(n:ℝ)^((1:ℝ)/6)⌋₊

theorem sixth_sq (n : ℕ) : sixth n ^ 2 ≤ cutoff n := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem sixth_le (n : ℕ) : sixth n ≤ cutoff n :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) (sixth n)).trans (sixth_sq n)

theorem sixth_top : Tendsto sixth atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop)

private theorem sixth_limit :
    Tendsto (fun n ↦ density n * log (sixth n)) atTop (𝓝 (1/6)) := by
  have ht := tendsto_nat_floor_div_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop)
  have hh := ((ht.log one_ne_zero).div_atTop log_top).add_const (1/6)
  rw [zero_add] at hh
  have hl := density_limit.mul hh
  rw [one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1,sixth_top.eventually_gt_atTop 0] with n hn hr
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  change density n * log n * (log ((sixth n:ℝ) / (n:ℝ)^((1:ℝ)/6)) / log n + 1/6) = _
  rw [log_div (by positivity) (by positivity),log_rpow (by positivity)]
  field_simp
  ring

private theorem error_mono {R S n H : ℕ} {V : ℝ} (hr : 0 < R) (hs : R ≤ S) (hv : 0 ≤ V) :
    logErrorCost n H R V ≤ logErrorCost n H S V := by
  have hl := log_nonneg (show 1 ≤ (R:ℝ) by exact_mod_cast hr)
  have hu := log_nonneg (show 1 ≤ (S:ℝ) by exact_mod_cast hr.trans_le hs)
  unfold logErrorCost
  dsimp only
  gcongr

private theorem signed_choice (hv : lagProgressions) {A : ℕ} {H : ℕ → ℕ}
    (hh : ∀ᶠ n : ℕ in atTop, 0 < H n ∧ (H n:ℝ) ≤ (log n)^A) :
    ∀ᶠ n : ℕ in atTop, ∃ R : ℕ, 0 < R ∧ R ≤ sixth n ∧
      H n * (n:ℝ) / 8 ≤ signedProjection n (H n) R := by
  obtain ⟨V,hv,hs⟩ := hv
  have hp : ∀ᶠ n : ℕ in atTop, 0 ≤ V n := by
    filter_upwards [hv] with n h
    obtain ⟨E,he,_,h⟩ := h
    exact (Finset.sum_nonneg fun i _ ↦ he i).trans h
  have hi : raceLogInput H sixth (fun _ ↦ 1) oddPrime (fun n ↦ oddPrime (2*n)) V (1/6) := by
    refine ⟨?_,by simp,sixth_limit,width_limit hh,?_⟩
    · filter_upwards [hv,hh,sixth_top.eventually_gt_atTop 0,log_power_le A] with n he h hr hn
      have h₁ : H n ≤ n := by exact_mod_cast h.2.trans hn
      have h₂ : n ≤ oddPrime n := oddPrime_strictMono.id_le _
      have h₃ : oddPrime n + n ≤ oddPrime (2*n) := by
        simpa [two_mul,add_comm] using oddPrime_strictMono.add_le_nat n n
      exact ⟨h.1,h₁.trans h₂,le_rfl,by omega,le_rfl,primeMeanError_mono he (sixth_le n),
        hr,Or.inl rfl⟩
    refine squeeze_zero' ?_ ?_ (error_limit hh hp hs)
    · filter_upwards [hp] with n hn
      unfold logErrorCost
      dsimp only
      positivity
    filter_upwards [hp,sixth_top.eventually_gt_atTop 0] with n hn hr
    exact error_mono hr (sixth_le n) hn
  obtain ⟨r,hr,hb⟩ := (raceLogLaw_proof _ _ _ _ _ _ _ hi).1
  have ht := projection_of_shift H r (hh.mono fun _ h ↦ h.1) (shift_of_bv _ _ _ _ _ _ hb)
  exact ht.mono fun n hn ↦ ⟨r n,hn.1,hr n,hn.2⟩

theorem projection_of_progressions (hv : lagProgressions) : sixthProjection := by
  intro A
  let good (n H : ℕ) := ∃ R : ℕ, 0 < R ∧ R ≤ sixth n ∧ H * (n:ℝ) / 8 ≤ signedProjection n H R
  let bad (n H : ℕ) := 0 < H ∧ (H:ℝ) ≤ (log n)^A ∧ ¬ good n H
  have hc (n : ℕ) : ∃ H : ℕ, (H = 1 ∨ bad n H) ∧ ((∃ k, bad n k) → bad n H) := by
    by_cases h : ∃ k, bad n k
    · obtain ⟨k,hk⟩ := h
      exact ⟨k, Or.inr hk, fun _ ↦ hk⟩
    · exact ⟨1,Or.inl rfl, fun hk ↦ (h hk).elim⟩
  choose H hH using hc
  have hh : ∀ᶠ n : ℕ in atTop, 0 < H n ∧ (H n:ℝ) ≤ (log n)^A := by
    filter_upwards [log_top.eventually_ge_atTop 1] with n hn
    rcases (hH n).1 with he|he
    · rw [he,Nat.cast_one]
      exact ⟨by decide,one_le_pow₀ hn⟩
    · exact ⟨he.1,he.2.1⟩
  filter_upwards [signed_choice hv hh] with n hn k hk h
  by_contra h'
  exact ((hH n).2 ⟨k,hk,h,h'⟩).2.2 hn

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.projection_of_progressions
