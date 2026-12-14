/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapScales

/-! # Scheduling late stages at large prime gaps -/

open Filter Finset
namespace RokickiConstant.GapModel

variable {M : ℕ} {h : ℕ → ℕ}

theorem Scales.eventually_ready (S : Scales M) (hh : Tendsto h atTop atTop) (i : ℕ) :
    ∀ᶠ n in atTop, S.ready h i n := by
  have hl : Tendsto (fun n : ℕ ↦ Real.log (n+2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (S.J i ^ 2), hh.eventually_ge_atTop (2^(S.J i)),
    primes_mono.tendsto_atTop.eventually_ge_atTop (2^(S.J i)),
    hl.eventually_ge_atTop ((2 : ℝ)^(2*S.J i)),
    primes_mono.tendsto_atTop.eventually (eventually_gt_atTop (2 * (S.level i).Q)),
    stageInputLaw_proof (2 * 2^(S.J i)) (S.J i ^ 2), (S.level i).ends] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

theorem Scales.boundary (S : Scales M) (hh : Tendsto h atTop atTop) (i a : ℕ) :
    ∃ n : ℕ, a < n ∧ 2 * 2^(S.J i) < step primes (n-1) ∧
      ∀ m ≥ n, S.ready h i m := by
  obtain ⟨k, _, hk⟩ := boundedChainLaw_proof (2 * 2^(S.J i))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (S.eventually_ready hh i)
  obtain ⟨t, ht, u, hu, hv⟩ := ((eventually_ge_atTop (a+m)).and hk).exists
  have := mem_Ico.mp hu
  exact ⟨u+1, by omega, hv, fun _ hle ↦ hm _ (by omega)⟩

theorem scheduleLaw_proof : scheduleLaw := by
  intro M N h hM hh
  obtain ⟨S⟩ := scales_nonempty hM
  choose f hf hs hv using S.boundary hh
  let c := Nat.rec (motive := fun _ ↦ ℕ) (f 0 N) (fun i n ↦ f (i+1) (4*n))
  refine ⟨⟨S, c, hf 0 N, fun i ↦ (hf (i+1) (4*c i)).le, ?_, ?_⟩⟩
  · rintro (_|i)
    · exact hs 0 N
    · exact hs (i+1) (4*c i)
  · rintro (_|i)
    · exact hv 0 N
    · exact hv (i+1) (4*c i)

end RokickiConstant.GapModel
