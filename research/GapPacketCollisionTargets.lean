/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapMovingPhaseTargets

/-! # A finite prime-only collision statistic at each shell -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- One more than the twice iterated floor binary logarithm. -/
def precisionBits (N : ℕ) := Nat.log 2 (Nat.log 2 N)+1

def packetBase (N : ℕ) := 2^precisionBits N

def packetDepth (N : ℕ) := 4*precisionBits N

/-- Read the integer tail with a positive bias 1/B to protect integer endpoints. -/
noncomputable def roundedPacket (N i : ℕ) : ℕ :=
  (blockNumerator i (packetDepth N) + packetBase N ^ 3) / packetBase N ^ 4

/-- Uses only primes through index 2N−1+4m on a nonempty shell. -/
noncomputable def packetCollision (N : ℕ) : ℝ :=
  let t := collisionPeriod N
  (∑ r ∈ range t, classCollision ((Ico N (2*N)).filter fun i ↦ i%t = r)
    (roundedPacket N)) / N

/-- Under rationality the two statistics differ by at most 4/log N after scaling. -/
def packetTransferLaw : Prop :=
  ¬Irrational primeSeries → ∀ᶠ N : ℕ in atTop,
    log N * |packetCollision N - phaseCollision N (collisionPeriod N)| ≤ 4 / log N

/-- One open estimate with no infinite tails in the statistic. -/
def packetCollisionCriterion : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
    log N * packetCollision N ≤ 8/9 + ε) → Irrational primeSeries

end RokickiConstant.GapCarry
