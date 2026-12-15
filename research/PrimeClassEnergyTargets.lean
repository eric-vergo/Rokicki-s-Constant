/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryTargets

/-! # Window energy and shifted pairings from a rank discrepancy budget -/

open Finset
namespace RokickiConstant.PrimeClass

open MarkedMoments.Lag

/-- The signs in the rank shell whose positions lie in a rightward window. -/
noncomputable def race (p : ℕ → ℕ) (z : ℕ → Fin 2) (n H x : ℕ) : ℝ :=
  ∑ k ∈ Ico n (2*n), if p k ∈ Ico x (x+H) then Binary.sign z k else 0

def energyLaw : Prop :=
  ∀ (p : ℕ → ℕ) (z : ℕ → Fin 2) (n H : ℕ), StrictMono p → H ≤ p n →
    ∀ P f, Binary.budget z n P f →
      ∑ x ∈ range (p (2*n)), race p z n H x ^ 2 ≤
        32 * (p (2*n):ℝ) * P^2 + 4 * (H:ℝ)^2 * ∑ i ∈ Ico n (2*n), f i

def pairingLaw : Prop :=
  ∀ (p : ℕ → ℕ) (z : ℕ → Fin 2) (n H : ℕ), StrictMono p → H ≤ p n →
    ∀ T : ℕ → ℝ, ∑ x ∈ range (p (2*n)), race p z n H x * T x =
      ∑ i ∈ range H, ∑ k ∈ Ico n (2*n), Binary.sign z k * T (p k-i)

end RokickiConstant.PrimeClass
