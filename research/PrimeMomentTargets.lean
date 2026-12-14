/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MarkedMomentGeometric
import research.PrimeStripHeight

/-! # Marked prime selections in logarithmic windows -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

/-- A logarithmic window measured from the starting prime, including
its right endpoint. -/
def width (B N : ℕ) := B * (Nat.log 2 N + 1)

/-- A start and endpoint with r interior selections and d unselected
primes between them. The increasing map chooses the interior positions. -/
noncomputable def selection {r d : ℕ} (m : ℕ) (f : Fin r ↪o Fin (r + d)) : Word (r + 2) :=
  fun i ↦ if i.val = 0 then rokickiDigit m
    else if h : i.val - 1 < r then rokickiDigit (m + 1 + (f ⟨i.val - 1, h⟩).val)
    else rokickiDigit (m + (r + 1 + d))

/-- Signed word excess, averaged over the first N odd-prime starts.
No exclusion is imposed on the other primes inside the selected word. -/
noncomputable def excess {r : ℕ} (w : Word (r + 2)) (B N d : ℕ) : ℝ :=
  (∑ m ∈ range N, if oddPrime (m + (r + 1 + d)) ≤ oddPrime m + width B N then
    ∑ f : Fin r ↪o Fin (r + d),
      ((if selection m f = w then (1 : ℝ) else 0) - 1 / 2 ^ (r + 2))
    else 0) / N

/-- Each fixed binomial moment of the signed excess vanishes. -/
def balancedSelections {r : ℕ} (w : Word (r + 2)) (B : ℕ) : Prop :=
  ∀ k, Tendsto (fun N ↦ moment (width B N + 1) (excess w B N) 1 k) atTop (𝓝 0)

/-- A geometric envelope only for fixed-order moments. Its onset can
depend on the order. -/
def geometricEnvelope {r : ℕ} (w : Word (r + 2)) (B : ℕ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ k, ∀ᶠ N in atTop,
    moment (width B N + 1) (fun d ↦ |excess w B N d|) 1 k ≤ C * A ^ k

/-- A single sufficiently wide logarithmic window for each word suffices. -/
def primeMomentLaw : Prop :=
  (∀ r (w : Word (r + 2)), ∃ B, 32 * (r + 1) * 2 ^ (r + 2) ≤ B ∧
    balancedSelections w B ∧ geometricEnvelope w B) → rokickiConstant.IsNormal 2

end RokickiConstant.MarkedMoments
