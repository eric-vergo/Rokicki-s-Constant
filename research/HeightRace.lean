/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.HeightRaceCost
import research.LocalRace

/-! # A prime-height discrepancy estimate suffices for denominator growth -/

open Filter Real Topology
namespace RokickiConstant.Stammer

open MarkedMoments

private theorem height_scale (f : ℕ → ℝ) {a : ℝ}
    (h : Tendsto (fun x : ℕ ↦ f x / log x) atTop (𝓝 a)) :
    Tendsto (fun n ↦ mainScale n (oddPrime n) (2 * oddPrime n) * f (oddPrime n))
      atTop (𝓝 a) := by
  have ht := height_mainScale.mul (h.comp oddPrime_strictMono.tendsto_atTop)
  rw [one_mul] at ht
  refine ht.congr fun n ↦ ?_
  have hp := log_pos (show (1 : ℝ) < oddPrime n by exact_mod_cast (prime_oddPrime n).one_lt)
  dsimp
  field_simp

theorem heightRaceLaw_proof : heightRaceLaw := by
  intro hd b B h
  obtain ⟨hb,hB,he⟩ := h
  let H := fun n ↦ ⌈raceWidth b (oddPrime n)⌉₊
  have hlog : raceLogInput H (fun n ↦ raceCutoff (oddPrime n)) B oddPrime
      (fun n ↦ 2 * oddPrime n) (fun n ↦ oddPrime n / (raceWidth b (oddPrime n))^8) (1/4) := by
    refine ⟨?_,hB,height_scale _ log_cutoff_ratio,height_scale _ (log_width_ratio hb),
      height_error_limit hb⟩
    filter_upwards [he,height_contained hd,
      oddPrime_strictMono.tendsto_atTop.eventually (race_scale_bounds hb)] with n hn hz hs
    obtain ⟨h₁,h₂⟩ := hn
    have hh : H n ≤ oddPrime n := hs.2.2.2.2.1
    exact ⟨Nat.ceil_pos.mpr (exp_pos _),hh,le_rfl,by omega,hz,h₂,raceCutoff_pos _,h₁⟩
  refine ⟨hlog,localRaceLaw_proof _ _ _ _ _ _ _ hlog (by norm_num) ⟨b,hb,?_⟩⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine le_trans ?_ (Nat.le_ceil (raceWidth b (oddPrime n)))
  exact exp_monotone (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_le_log
    (by exact_mod_cast (show 0 < n from hn)) (Nat.cast_le.mpr (oddPrime_strictMono.id_le n)))) hb.le)

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.heightRaceLaw_proof
