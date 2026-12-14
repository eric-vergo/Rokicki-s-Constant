/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeKernelTargets

/-! # Left endpoints of centered prime windows -/

open Finset
namespace RokickiConstant.MarkedMoments

/-- Center the signs of precisely those primes in [X,Z) that lie in [x,x+H). -/
noncomputable def primeSegment (X Z H x : ℕ) (m : ℝ) : ℝ :=
  ∑ p ∈ Ico X Z with p.Prime, if x ≤ p ∧ p < x + H then (ZMod.χ₄ p : ℝ) - m else 0

/-- Real test value, equal to −1 on multiples and 1/(ℓ−1) elsewhere. -/
noncomputable def primeWeight (ℓ k : ℕ) : ℝ :=
  if ℓ ∣ k then -1 else 1 / (ℓ - 1 : ℝ)

/-- Removing the common unit phase at the left endpoint preserves the test norm. -/
noncomputable def primeProbe (H x : ℕ) : ℂ :=
  ∑ ℓ ∈ testPrimes H, ∑ j ∈ range H, Complex.I^j * primeWeight ℓ (x + j)

/-- Every prime in the shell occurs once at each offset, including the boundary primes. -/
def primeWindowLaw : Prop :=
  ∀ X Z H : ℕ, ∀ m : ℝ, 3 ≤ X → H ≤ X →
    ∑ x ∈ range Z, primeSegment X Z H x m * (Complex.I^x * primeProbe H x).im =
      ∑ ℓ ∈ testPrimes H, primeKernel X Z H ℓ m

/-- Square bound with a uniform lattice-count error per ordered pair of offsets and moduli. -/
def primeProbeLaw : Prop :=
  ∀ Z H : ℕ, 2 ≤ H →
    ∑ x ∈ range Z, ‖primeProbe H x‖^2 ≤
      2 * Z * H * (∑ ℓ ∈ testPrimes H, 1 / (ℓ - 1 : ℝ)) +
        8 * (H : ℝ)^2 * (#(testPrimes H) : ℝ)^2

end RokickiConstant.MarkedMoments
