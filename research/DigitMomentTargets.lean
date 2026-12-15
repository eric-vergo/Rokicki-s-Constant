/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Curry

/-! # Descending moment orders by averaging over remote offsets -/

open Filter Topology Finset
namespace RokickiConstant.Angular.Raw

def moment (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ J : Finset ℕ, J.card = m →
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, ∏ u ∈ J, a (n+u)) / N) atTop (𝓝 1)

/-- For normalized bits a∈{0,2}, two sufficiently separated orders pin
all smaller moments. The same holds throughout [0,2]. -/
def twoOrderLaw : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, a n ∈ Set.Icc (0:ℝ) 2) →
    ∀ m ℓ : ℕ, 0 < m → 2*m ≤ ℓ → moment a m → moment a ℓ →
      ∀ j : ℕ, j ≤ m → moment a j

/-- Once the density is known, one higher order suffices. -/
def oneOrderLaw : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, a n ∈ Set.Icc (0:ℝ) 2) →
    ∀ m : ℕ, 2 ≤ m → moment a 1 → moment a m →
      ∀ j : ℕ, j ≤ m → moment a j

end RokickiConstant.Angular.Raw
