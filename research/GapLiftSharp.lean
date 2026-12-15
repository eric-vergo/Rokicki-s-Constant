/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftSharpTargets
import research.GapLiftConverse
import research.GapLiftCritical
import research.GapModelDigits

/-! # Almost-everywhere sharpness and exact rational replacements -/

open Filter Real MeasureTheory
namespace RokickiConstant.GapModel

theorem typicalLowerLaw_proof : typicalLowerLaw := by
  have ht : ∀ᵐ y : ℝ ∂volume, ∀ r : ℚ, 0 ≤ (r:ℝ) → (r:ℝ) < log 2 →
      y ∉ liftReadings r := by
    rw [ae_all_iff]
    intro r
    by_cases hr : 0 ≤ (r:ℝ) ∧ (r:ℝ) < log 2
    · have he : ∀ᵐ y : ℝ ∂volume, y ∉ liftReadings r := by
        rw [ae_iff]
        simpa using liftConverseLaw_proof _ hr.1 hr.2
      exact he.mono fun _ hy _ _ ↦ hy
    exact Eventually.of_forall fun _ h₁ h₂ ↦ (hr ⟨h₁,h₂⟩).elim
  filter_upwards [ht] with y hy x hx hA c hc
  obtain ⟨r,hr,h₂⟩ := exists_rat_btwn (max_lt hc (log_pos (by norm_num)))
  obtain ⟨h₁,h₀⟩ := max_lt_iff.mp hr
  intro he
  apply hy r h₀.le h₂
  refine ⟨x,hx,hA,?_⟩
  filter_upwards [he] with n hn
  exact (not_lt.mp hn).trans (mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg n))

theorem criticalRationalLaw_proof : criticalRationalLaw := by
  intro M N hM
  obtain ⟨a,b,hab,hs⟩ := criticalLiftLaw_proof (4*M) (N+1) (by positivity)
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hab
  obtain ⟨x,hx,hp,hm,he,hy,hr⟩ := hs q ⟨h₁.le,h₂.le⟩
  exact ⟨q,x,hx,(hp 0 (by omega)).trans Nat.nth_prime_zero_eq_two,
    fun i hi ↦ hp i (by omega),hm,he,hy,
    reading_eq (fun n ↦ (hm n).2.of_dvd (dvd_mul_right ..)),hr⟩

end RokickiConstant.GapModel
