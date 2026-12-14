/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLogCost
import research.RaceBV

/-! # Recovering the shell estimate without a diagonal asymptotic -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

private theorem cutoff_choice (R B : ℕ) (u : ℝ) :
    ∃ r ≤ R, 0 < R → B = 1 ∨ Nat.Prime B →
      u = 1 - Real.exp 2 / ((B : ℝ) - 1) → 0 ≤ u →
      u * Real.log R ≤ ramanujanMain r B 0 ∧ ramanujanMain r B 0 ≤ u * Real.log R + 1 := by
  by_cases h : 0 < R ∧ (B = 1 ∨ Nat.Prime B) ∧
      u = 1 - Real.exp 2 / ((B : ℝ) - 1) ∧ 0 ≤ u
  · obtain ⟨hr, hb, rfl, hu⟩ := h
    have hl : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hr)
    have hh : Real.log R ≤ (harmonic R : ℝ) := by
      simpa using log_le_harmonic_floor (R : ℝ) (Nat.cast_nonneg _)
    obtain ⟨r,hr',he⟩ := controlled_cutoff R B _ (mul_nonneg hu hl)
      ((mul_le_mul_of_nonneg_left hh hu).trans (massFloorLaw_proof.2.1 _ _ hb))
    exact ⟨r,hr',fun _ _ _ _ ↦ he⟩
  · exact ⟨0,Nat.zero_le _,fun hr hb he hu ↦ (h ⟨hr,hb,he,hu⟩).elim⟩

theorem raceLogLaw_proof : raceLogLaw := by
  intro H R B Y Z V θ h
  obtain ⟨hp, hb, hd, hw, ht⟩ := h
  let u (n : ℕ) := 1 - Real.exp 2 / ((B n : ℝ) - 1)
  let w (n : ℕ) := mainScale n (Y n) (Z n)
  have hw₀ (n : ℕ) : 0 ≤ w n := by unfold w mainScale testScale; positivity
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa [u,div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hb.const_mul (Real.exp 2))
  have hw' : Tendsto w atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hw₀) _ hw
    filter_upwards [hp] with n hn
    have hl : 0 ≤ Real.log ((4 * H n : ℕ) : ℝ) := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ 4 * H n from by have := hn.1; omega))
    exact le_mul_of_one_le_right (hw₀ n) (by linarith)
  choose r hr he using fun n ↦ cutoff_choice (R n) (B n) (u n)
  have hs : ∀ᶠ n in atTop, u n * Real.log (R n) ≤ ramanujanMain (r n) (B n) 0 ∧
      ramanujanMain (r n) (B n) 0 ≤ u n * Real.log (R n) + 1 := by
    filter_upwards [hp,hu.eventually (lt_mem_nhds zero_lt_one)] with n hn hn'
    obtain ⟨_,_,_,_,_,_,hR,hB⟩ := hn
    exact he n hR hB rfl (le_of_lt hn')
  have hmain : Tendsto (fun n ↦ w n * (u n * Real.log (R n))) atTop (𝓝 θ) := by
    simpa only [one_mul, mul_left_comm, w] using hu.mul hd
  have hdiag : Tendsto (fun n ↦ w n * ramanujanMain (r n) (B n) 0) atTop (𝓝 θ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain
      (show Tendsto (fun n ↦ w n * (u n * Real.log (R n)) + w n) atTop (𝓝 θ)
        from by simpa using hmain.add hw') ?_ ?_
    · exact hs.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn.1 (hw₀ _)
    · filter_upwards [hs] with n hn
      simpa [mul_add] using mul_le_mul_of_nonneg_left hn.2 (hw₀ n)
  have hcost : ∀ᶠ n in atTop,
      0 ≤ (1 + 2 * (H n : ℝ)) * primeErrorCost n (H n) (r n) (Y n) (Z n) (V n) ∧
      (1 + 2 * (H n : ℝ)) * primeErrorCost n (H n) (r n) (Y n) (Z n) (V n) ≤
        logErrorCost n (H n) (R n) (V n) := by
    filter_upwards [hp] with n hn
    obtain ⟨_,_,_,_,_,⟨E,hE,_,hv⟩,hR,_⟩ := hn
    exact primeErrorCost_bounds _ _ _ _ _ _ ((sum_nonneg fun _ _ ↦ hE _).trans hv) hR (hr n)
  have hv : raceBVInput H r B Y Z V θ := by
    refine ⟨?_, hdiag, foldedScaleLaw_proof _ _ _ _ _ hw,
      squeeze_zero' (hcost.mono fun _ hn ↦ hn.1) (hcost.mono fun _ hn ↦ hn.2) ht⟩
    filter_upwards [hp] with n hn
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hn
    exact ⟨h₁,h₂,h₃,h₄,h₅,primeMeanError_mono h₆ (hr n)⟩
  exact ⟨⟨r,hr,hv⟩, raceBVLaw_proof _ _ _ _ _ _ _ hv⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceLogLaw_proof
