/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapLevelTargets

/-! # Sparse stage requirements with two independent scales -/

open Filter Finset
namespace RokickiConstant.GapModel

/-- One threshold B per stage. Exponents grow by one, while the preserved threshold
may increase arbitrarily slowly. -/
structure Scales (M : ℕ) where
  J : ℕ → ℕ
  B : ℕ → ℕ
  level : ∀ i, Level M (B i)
  start : 4 ≤ J 0
  succ : ∀ i, J (i+1) = J i + 1
  grow : Tendsto B atTop atTop
  lift_mono : Monotone fun i ↦ (level i).lift
  length_le : ∀ i, (level i).K ≤ J i / 2
  lift_le : ∀ i, (level i).lift ≤ 2^(J i / 2)
  window_le : ∀ i, 2 * (level i).Q ≤ 2^(J i)

/-- Stage requirements persist at every later index. -/
def Scales.ready {M : ℕ} (S : Scales M) (h : ℕ → ℕ) (i n : ℕ) : Prop :=
  S.J i ^ 2 ≤ n ∧ 2^(S.J i) ≤ h n ∧ 2^(S.J i) ≤ primes n ∧
  (2 : ℝ)^(2*S.J i) ≤ Real.log (n+2) ∧ 2 * (S.level i).Q < primes n ∧
  S.J i ^ 2 * shortCount (2 * 2^(S.J i)) n ≤ n ∧
  ∃ k ∈ Ico n (n+(S.level i).K), S.B i < step primes k

/-- A seam into stage i has a gap larger than twice the new ceiling. -/
structure Schedule (M N : ℕ) (h : ℕ → ℕ) extends Scales M where
  cut : ℕ → ℕ
  protected : N < cut 0
  spread : ∀ i, 4*cut i ≤ cut (i+1)
  seam : ∀ i, 2 * 2^(J i) < step primes (cut i - 1)
  valid : ∀ i n, cut i ≤ n → toScales.ready h i n

def scheduleLaw : Prop :=
  ∀ (M N : ℕ) (h : ℕ → ℕ), 0 < M → Tendsto h atTop atTop → Nonempty (Schedule M N h)

end RokickiConstant.GapModel
