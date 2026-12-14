/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapScheduleTargets
import research.GapLevels

/-! # Thresholds growing slowly enough for the available dyadic capacity -/

open Filter
namespace RokickiConstant.GapModel

def Level.fits {M B : ℕ} (L : Level M B) (j : ℕ) : Prop :=
  L.K ≤ j/2 ∧ L.lift ≤ 2^(j/2) ∧ 2*L.Q ≤ 2^j

theorem Level.fits_mono {M B j k : ℕ} {L : Level M B} (h : L.fits j) (hj : j ≤ k) :
    L.fits k := by
  exact ⟨h.1.trans (Nat.div_le_div_right hj),
    h.2.1.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hj)),
    h.2.2.trans (Nat.pow_le_pow_right (by decide) hj)⟩

theorem Level.fits_eventually {M B : ℕ} (L : Level M B) :
    ∀ᶠ j in atTop, L.fits j := by
  filter_upwards [eventually_ge_atTop (2*(L.K + L.lift + L.Q))] with j hj
  exact ⟨by omega, (show L.lift ≤ j/2 by omega).trans Nat.lt_two_pow_self.le,
    (show 2*L.Q ≤ j by omega).trans Nat.lt_two_pow_self.le⟩

theorem scales_nonempty {M : ℕ} (hm : 0 < M) : Nonempty (Scales M) := by
  classical
  obtain ⟨L, hmono⟩ := levelsLaw_proof M hm
  obtain ⟨j, hj, hf⟩ := ((eventually_ge_atTop 4).and (L 0).fits_eventually).exists
  let J := fun i : ℕ ↦ j+i
  let B := fun i : ℕ ↦ Nat.findGreatest (fun b ↦ (L b).fits (J i)) (J i)
  have hJ : Monotone J := fun _ _ h ↦ Nat.add_le_add_left h j
  have hb : Monotone B := fun _ _ h ↦ Nat.findGreatest_mono
    (fun _ hx ↦ Level.fits_mono hx (hJ h)) (hJ h)
  have ht : Tendsto B atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b, (L b).fits_eventually] with i hi hfit
    exact Nat.le_findGreatest (hi.trans (Nat.le_add_left i j))
      (Level.fits_mono hfit (Nat.le_add_left i j))
  have hs (i : ℕ) : (L (B i)).fits (J i) := Nat.findGreatest_spec
    (P := fun b ↦ (L b).fits (J i)) (Nat.zero_le _) (Level.fits_mono hf (Nat.le_add_right ..))
  exact ⟨⟨J, B, fun i ↦ L (B i), hj, fun i ↦ rfl, ht, hmono.comp hb,
    fun i ↦ (hs i).1, fun i ↦ (hs i).2.1, fun i ↦ (hs i).2.2⟩⟩

end RokickiConstant.GapModel
