/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLag
import research.PrimeLagCycleShell
import research.PrimeLagCyclePrefix

/-! # Two-lag bounds with leading coefficient 1/2 for the actual odd-prime digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

theorem weightedShell {η : ℝ} (hη : 0 < η) : weighted lagCount (1/2-η) :=
  shell_of_progressions lagProgressions_proof hη

theorem weightedPrefix {η : ℝ} (hη : 0 < η) : weighted prefixCount (1/2-η) := by
  apply prefix_of_shell (b := 1/2-min (η/2) (1/4))
  · linarith only [min_le_right (η/2) ((1:ℝ)/4)]
  · linarith only [min_le_left (η/2) ((1:ℝ)/4),hη]
  exact weightedShell (lt_min (by positivity) (by norm_num))

private theorem common {f : ℕ → ℕ → ℕ → ℕ} {n d e : ℕ} {c : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (h : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → c * Nat.gcd d e * n ≤ weight f n d e a b) :
    ∃ j ∈ ({d,e} : Finset ℕ), ∀ a : ℕ, a ≤ 1 →
      c * Nat.gcd d e * n ≤ ((d:ℝ)+e) * f n j a := by
  by_cases h₀ : ∀ a : ℕ, a ≤ 1 → c * Nat.gcd d e * n ≤ ((d:ℝ)+e) * f n d a
  · exact ⟨d,by simp,h₀⟩
  push Not at h₀
  obtain ⟨a,ha,ha'⟩ := h₀
  refine ⟨e,by simp,fun b hb ↦ ?_⟩
  by_contra! hh
  have h₁ := h a b ha hb
  unfold weight at h₁
  linarith only [mul_lt_mul_of_pos_left ha' (by positivity : 0 < (e:ℝ)),
    mul_lt_mul_of_pos_left hh (by positivity : 0 < (d:ℝ)),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d:ℝ)+e)]

theorem primeLaw_proof : primeLaw := by
  intro η hη A hA
  filter_upwards [weightedShell hη A hA] with n hn d e hd he h₁ h₂ ho
  exact common hd he (hn d e hd he h₁ h₂ ho)

theorem prefixLaw_proof : prefixLaw := by
  intro η hη A hA
  filter_upwards [weightedPrefix hη A hA] with n hn d e hd he h₁ h₂ ho
  exact common hd he (hn d e hd he h₁ h₂ ho)

#print finiteLaw
#print primeLaw
#print prefixLaw
#print weighted
#print weight

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.weightedShell
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.weightedPrefix
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.primeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.prefixLaw_proof
