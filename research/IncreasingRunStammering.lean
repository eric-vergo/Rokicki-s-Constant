/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.IncreasingRunExact

/-! # Bounded-preperiod stammering fails for the increasing-run word -/

namespace RokickiConstant.IncreasingRun

/-- With bounded preperiod - to - period ratio and fixed positive fractional overlap,
every matching period in the increasing-run word has an explicit upper bound. -/
def boundedStammerPeriods : Prop :=
  ∀ C D U P L : ℕ, 0 < P → U ≤ C * P → P ≤ D * L →
    BinarySeq.factor digit L U = BinarySeq.factor digit L (U + P) →
    P ≤ 64 * (C + 1) * (D + 1) ^ 2

/-- A block that occurs again has length at most four times the square root
of its first position plus four. A longer block contains two switches. -/
theorem overlap_le_sqrt_of_repeat {U P L : ℕ} (hP : 0 < P)
    (hw : BinarySeq.factor digit L U = BinarySeq.factor digit L (U + P)) :
    L ≤ 4 * U.sqrt + 4 := by
  by_contra! hL
  let j := U.sqrt + 1
  have hstart : U < j * j := Nat.lt_succ_sqrt U
  have hstop : (j + 1) * (j + 1) < U + L := by
    have hs := Nat.sqrt_le U
    dsimp [j]
    nlinarith
  have hmid : j * j < j * (j + 1) := by dsimp [j]; nlinarith
  have hend : j * (j + 1) < (j + 1) * (j + 1) := by nlinarith
  let i₀ : Fin L := ⟨j * j - U, by omega⟩
  let i₁ : Fin L := ⟨j * (j + 1) - U, by omega⟩
  let i₂ : Fin L := ⟨(j + 1) * (j + 1) - U, by omega⟩
  have h₀ : digit (U + i₀) = 1 := by
    rw [show U + i₀ = j * j by dsimp [i₀]; omega]
    simpa using digit_one_run (j := j) (i := 0) (by dsimp [j]; omega)
  have h₁ : digit (U + i₁) = 0 := by
    rw [show U + i₁ = j * (j + 1) by dsimp [i₁]; omega]
    simpa using digit_zero_run (j := j) (i := 0) (Nat.zero_le _)
  have h₂ : digit (U + i₂) = 1 := by
    rw [show U + i₂ = (j + 1) * (j + 1) by dsimp [i₂]; omega]
    simpa using digit_one_run (j := j + 1) (i := 0) (by omega)
  have he := start_eq_of_two_switches hw ⟨i₀, i₁, i₂,
    by change i₀.val < i₁.val; dsimp [i₀, i₁]; omega,
    by change i₁.val < i₂.val; dsimp [i₁, i₂]; omega,
    by rw [h₀, h₁]; decide, by rw [h₁, h₂]; decide⟩
  omega

/-- Integer bounds on both ratios suffice to rule out any unbounded family of
Adamczewski–Bugeaud stammering prefixes in this word. -/
theorem boundedStammerPeriods_proof : boundedStammerPeriods := by
  intro C D U P L hP hU hL hw
  have hlen := overlap_le_sqrt_of_repeat hP hw
  by_cases hz : U.sqrt = 0
  · rw [hz] at hlen
    have hle := hL.trans (Nat.mul_le_mul_left D hlen)
    nlinarith
  · have hq : 4 * U.sqrt + 4 ≤ 8 * U.sqrt := by omega
    have hb : P ≤ 8 * D * U.sqrt := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        hL.trans (Nat.mul_le_mul_left D (hlen.trans hq))
    have hs : P * P ≤ 64 * D ^ 2 * (U.sqrt * U.sqrt) := by
      have h := Nat.mul_le_mul hb hb
      nlinarith only [h]
    have hz := (hs.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le U))).trans (Nat.mul_le_mul_left _ hU)
    have hfinal : P ≤ 64 * D ^ 2 * C :=
      Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using hz) hP
    nlinarith

end RokickiConstant.IncreasingRun

#print axioms RokickiConstant.IncreasingRun.overlap_le_sqrt_of_repeat
#print axioms RokickiConstant.IncreasingRun.boundedStammerPeriods_proof
