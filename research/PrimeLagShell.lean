/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagShellTargets
import research.PrimeLagCost
import research.RaceLog

/-! # Lower bounds for the entire range of short races -/

open Filter Real Topology
namespace RokickiConstant.MarkedMoments
namespace Lag

private theorem shell_choice (hv : lagProgressions) {A : ℕ} {H : ℕ → ℕ}
    (hh : ∀ᶠ n : ℕ in atTop, 0 < H n ∧ (H n:ℝ) ≤ (log n)^A) :
    ∀ᶠ n : ℕ in atTop, (H n:ℝ) * n / 4 ≤ shellEnergy n (H n) := by
  obtain ⟨V,hv,hs⟩ := hv
  have hp : ∀ᶠ n : ℕ in atTop, 0 ≤ V n := by
    filter_upwards [hv] with n h
    obtain ⟨E,he,_,h⟩ := h
    exact (Finset.sum_nonneg fun i _ ↦ he i).trans h
  have hi : raceLogInput H cutoff (fun _ ↦ 1) oddPrime
      (fun n ↦ oddPrime (2*n)) V (1/3) := by
    refine ⟨?_,by simp,
      main_limit, width_limit hh, error_limit hh hp hs⟩
    filter_upwards [hv,hh,cutoff_top.eventually_gt_atTop 0,log_power_le A] with n he h hr hn
    have h₁ : H n ≤ n := by exact_mod_cast h.2.trans hn
    have h₂ : n ≤ oddPrime n := oddPrime_strictMono.id_le _
    have h₃ : oddPrime n + n ≤ oddPrime (2*n) := by
      simpa [two_mul,add_comm] using oddPrime_strictMono.add_le_nat n n
    exact ⟨h.1,h₁.trans h₂,le_rfl,by omega,le_rfl,he,hr,Or.inl rfl⟩
  have h := (raceLogLaw_proof _ _ _ _ _ _ _ hi).2 _ (by norm_num : (1:ℝ)/4 < 1/3)
  filter_upwards [h,hh,eventually_gt_atTop 0] with n hn h₁ h₂
  have hh' := h₁.1
  exact (by linarith only [(lt_div_iff₀ (by positivity)).mp hn])

theorem uniform_of_progressions (hv : lagProgressions) : uniformShellLaw := by
  intro A
  let bad (n H : ℕ) := 0 < H ∧ (H:ℝ) ≤ (log n)^A ∧ shellEnergy n H < (H:ℝ) * n / 4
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
  filter_upwards [shell_choice hv hh] with n hn k hk h
  exact le_of_not_gt (fun h' ↦ ((hH n).2 ⟨k,hk,h,h'⟩).2.2.not_ge hn)

end Lag
end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.uniform_of_progressions
