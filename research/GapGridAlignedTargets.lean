/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridExact

/-! # The cost of imposing divisibility on individual edits -/

open Filter Real Finset
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

/-- The last e places of a prefix can be arbitrary when e is zero. -/
noncomputable def failures (x : ℕ → ℕ) (n e : ℕ) : ℕ :=
  ((Ico n (2*n)).filter fun i ↦ ¬ x i ≡ primes i [MOD 2^e]).card

noncomputable def depthAt (θ : ℝ) (n : ℕ) := ⌊θ*log (log n)/log 2⌋₊

/-- A condition only on scaled prefixes. The same q need not work twice. -/
def prefixScale (x : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∃ q : ℕ, q ∣ 2^j ∧
    code j x ≡ code j primes [MOD q] ∧ c * exp (θ*log (log j)) ≤ q

def windowChargeLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → ∀ r : ℚ, u-primeSeries = r →
    ∀ A : ℝ, 0 < A → ∀ n L e : ℕ, 0 < n →
    (∀ i ≥ n, primes i ≤ x i ∧ |(x i:ℝ)-primes i| ≤ A*log i) →
    (∃ᶠ i in atTop, primes i < x i) →
    r.den*A*(log (2*n)+1) < (2:ℝ)^(e+L) →
    n ≤ L*(edits x primes n+1) + e*(failures x n e+1)

def prefixRateLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → logarithmicRaises x →
    ∀ r : ℚ, u-primeSeries = r → ∀ θ : ℝ, 0 ≤ θ → θ < 1 → prefixScale x θ →
      ∀ t : ℝ, t < log 2/(1-θ) →
        ∀ᶠ n : ℕ in atTop, t*n ≤ (edits x primes n:ℝ)*log (log n)

/-- A failure costs a full unit, a compliant edit only 1−θ. -/
def tradeoffLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → logarithmicRaises x →
    ∀ r : ℚ, u-primeSeries = r → ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ t : ℝ, t < log 2 → ∀ᶠ n : ℕ in atTop,
        t*n ≤ ((1-θ)*edits x primes n + θ*failures x n (depthAt θ n))*log (log n)

def failureRatioLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → logarithmicRaises x →
    ∀ r : ℚ, u-primeSeries = r →
    (∀ t : ℝ, log 2 < t → ∀ᶠ n : ℕ in atTop, (edits x primes n:ℝ)*log (log n) ≤ t*n) →
    ∀ θ : ℝ, 0 < θ → ∀ e : ℕ → ℕ, (∀ᶠ n in atTop, depthAt θ n ≤ e n) →
      Tendsto (fun n ↦ (failures x n (e n):ℝ)/edits x primes n) atTop (nhds 1)

end RokickiConstant.GapModel.MovingMod
