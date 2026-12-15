/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SparseWalshTargets
import research.DampedRaceProducts
import RokickiConstant.General.GeneratingSeries
import research.DigitTurnTargets

/-! # Signed angular product tests for full normality -/

open Filter Topology Finset Real
open scoped ComplexConjugate
namespace RokickiConstant.Angular
open GapWords DampedRace

noncomputable def signedSeries (x : ℕ → Bit) (z : ℂ) : ℂ :=
  ∑' n, (sign (x n) : ℂ) * z^(n+1)

noncomputable def primeSigned (z : ℂ) : ℂ := z / (1-z) - 2 * digitSeries z

def vanishes (S : Set ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ J : Finset ℕ, 0 ∈ J → 2 ≤ J.card → J.card ∈ S →
    Tendsto (productMode F J) (𝓝[<] 1) (𝓝 0)

def signedProductLaw : Prop :=
  ∀ (x : ℕ → Bit) (J : Finset ℕ), 0 ∈ J → ∀ r : ℝ, 0 ≤ r → r < 1 →
    productMode (signedSeries x) J r =
      (((1-r^J.card) * r^(J.card + ∑ u ∈ J, u) *
        ∑' n, character x J n * (r^J.card)^n : ℝ) : ℂ)

def signedOrderLaw : Prop :=
  ∀ S : Set ℕ, meetsMultiples S ↔
    ∀ x : ℕ → Bit, Normal x ↔ vanishes S (signedSeries x)

def primeSignedLaw : Prop :=
  ∀ S : Set ℕ, meetsMultiples S →
    (rokickiConstant.IsNormal 2 ↔ vanishes S primeSigned)

end RokickiConstant.Angular
