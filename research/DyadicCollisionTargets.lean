/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CollisionDiagonal

/-! # Testing a single word length at each dyadic sample size -/

open Filter Real Topology

namespace RokickiConstant.GapWords

/-- Compare length j using exactly the first 2^j starts. The logarithm is natural. -/
def dyadicCollision (d : ℕ → Bit) : Prop :=
  Tendsto (fun j : ℕ ↦ log (collisionRatio d j (2 ^ j)) / j) atTop (𝓝 0)

/-- The logarithmic collision rate on only these samples suffices for normality. -/
def dyadicCollisionLaw : Prop :=
  ∀ d : ℕ → Bit, dyadicCollision d → Normal d

end RokickiConstant.GapWords
