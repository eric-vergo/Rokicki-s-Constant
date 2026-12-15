/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSignTargets

/-! # Edge contraction for higher signed moments -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Parallel edges and isolated vertices are allowed. No loops remain after merging slots. -/
def twoEnds {V E : Type} (B : V → Finset E) :=
  ∀ e : E, ∃ a b : V, a ≠ b ∧ ∀ v, e ∈ B v ↔ v = a ∨ v = b

/-- Counting measures on both sides. An isolated vertex has one local assignment. -/
def contractionLaw : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (B : V → Finset E), twoEnds B →
    ∀ (q : E → ℕ) (f : ∀ v : V, (∀ e : ↥(B v), Fin (q e.val)) → ℝ),
      (∑ r : ∀ e : E, Fin (q e), ∏ v, f v (fun e ↦ r e.val)) ^ 2 ≤
        ∏ v, ∑ s : ∀ e : ↥(B v), Fin (q e.val), (f v s)^2

/-- Local tensor at one vertex of positive multiplicity t. -/
noncomputable def vertexSum {E : Type} (D : Finset E) (q : E → ℕ)
    (H t : ℕ) (A : ℕ → Prop) (s : ∀ e : ↥D, Fin (q e.val)) :=
  ∑ x ∈ Ioc 0 H, if A x ∧ ∀ e : ↥D, x ≡ (s e).val [MOD q e.val] then (turnRe x)^t else 0

/-- Odd rows have absolute sum at most H and sup norm at most 6.
Even rows need only the absolute sum bound. The assertion includes empty D. -/
def vertexLaw : Prop :=
  ∀ (E : Type) (D : Finset E) (q : E → ℕ), (∀ e ∈ D, Squarefree (q e)) →
    ∀ H t : ℕ, 0 < t → ∀ A : ℕ → Prop, Progression A →
      ∑ s, (vertexSum D q H t A s)^2 ≤ if Odd t then 6*(H:ℝ) else (H:ℝ)^2

/-- Repeated slots are merged, with multiplicities added. Different vertices may
still take equal offsets. Enforcing distinctness requires a further finite sieve. -/
def graphMomentLaw : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (B : V → Finset E), twoEnds B →
    ∀ q : E → ℕ, (∀ e, Squarefree (q e)) →
    ∀ H : ℕ, ∀ t : V → ℕ, (∀ v, 0 < t v) → ∀ A : V → ℕ → Prop, (∀ v, Progression (A v)) →
      (∑ x ∈ Fintype.piFinset (fun _ : V ↦ Ioc 0 H),
        if (∀ v, A v (x v)) ∧ (∀ v w, ∀ e ∈ B v, e ∈ B w → x v ≡ x w [MOD q e])
        then ∏ v, (turnRe (x v))^(t v) else 0)^2 ≤
          ∏ v, if Odd (t v) then 6*(H:ℝ) else (H:ℝ)^2

end RokickiConstant.MarkedMoments.Lag.Band
