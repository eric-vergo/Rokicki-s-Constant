/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModInterval

/-! # The largest affordable simultaneous congruence cutoff -/

open Filter Finset Real
namespace RokickiConstant.GapModel
namespace MovingMod

/-- lcm(1,...,m), equal to 1 at m=0. -/
def wheel (m : ℕ) := (range m).lcm (fun i ↦ i+1)

def wheelLaw : Prop :=
  ∃ (a b : ℝ) (Q : ℕ → ℕ), 0 < a ∧ Monotone Q ∧ (∀ i, 0 < Q i ∧ 4 ∣ Q i) ∧
    (∀ᶠ i : ℕ in atTop,
      a*log (log i) ≤ Q i ∧ (Q i:ℝ) ≤ b*log (log i) ∧
        ∀ m : ℕ, 0 < m → (wheel m:ℝ) ≤ a*log (log i) → m ∣ Q i) ∧
    interval Q (log 2) ∧
      ∀ N : ℕ, ∃ (q : ℚ) (x : ℕ → ℕ), output Q N (log 2) x q ∧
        ErdosPrimeSeries.primeSeries < q ∧ ¬dyadic (q-ErdosPrimeSeries.primeSeries) ∧
        reading x = Real.rokickiConstant ∧ Box.stable x ∧
        ∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime

end MovingMod

end RokickiConstant.GapModel
