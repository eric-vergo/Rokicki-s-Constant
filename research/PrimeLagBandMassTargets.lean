/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCRT

/-! # Harmonic mass and support of the band test -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

def allPrimes (y : ℕ) := (Icc 2 y).filter Nat.Prime

/-- Choose one admissible subset from each band. -/
def selections (y b : ℕ) :=
  Fintype.piFinset (fun j : Fin (y+1) ↦
    (primes y j).powerset.filter (fun s ↦ s.card ≤ b+j.val))

def selected {y : ℕ} (s : Fin (y+1) → Finset ℕ) := univ.biUnion s

def bandHarmonicLaw : Prop :=
  ∀ y j : ℕ, ∑ p ∈ primes y j, 1/(p:ℝ) ≤ 4

def supportLaw : Prop :=
  ∀ y b : ℕ, 1 ≤ y →
    (∀ s ∈ selections y b, selected s ⊆ allPrimes y ∧ period (selected s) ≤ y^(2*b+2)) ∧
    Set.InjOn (fun s ↦ period (selected (y := y) s)) (↑(selections y b) : Set _) ∧
    ∀ i : ℕ, test y b i = ∑ s ∈ selections y b, ∏ p ∈ selected s, localTerm p i

/-- At a prime exceeding y, all local terms equal 1/(p-1).
The same value is obtained at the integer 1. -/
def primeTestMassLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y →
    log y / 2 ≤ test y 20 1 ∧
      (∏ p ∈ allPrimes y, (p:ℝ)/(p-1)) ≤ C * log y

end RokickiConstant.MarkedMoments.Lag.Band
