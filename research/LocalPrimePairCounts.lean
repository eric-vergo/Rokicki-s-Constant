/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThirdGridPrimeClusters
import RokickiConstant.General.BitCoordinates

/-! # Counting distinct equal prime-digit pairs from translated prime clusters -/

open Finset Real
namespace RokickiConstant.ThirdGrid

/-- Starting primes of consecutive pairs of odd primes in [P,Q] that are both one modulo
four, with gap at most H. -/
noncomputable def zeroPairStarts (P Q H : ℕ) : Finset ℕ := by
  classical
  exact (Icc P Q).filter fun p ↦ ∃ i, oddPrime i = p ∧ oddPrime (i + 1) ≤ Q ∧
    oddPrime (i + 1) - p ≤ H ∧ rokickiDigit i = 0 ∧ rokickiDigit (i + 1) = 0

/-- The lower candidate in a masked two-prime cluster starts a genuine consecutive pair.
Both primes lie inside the chosen window. -/
private theorem lower_mem_zeroPairStarts {P Q B H U V : ℕ} (hP : 3 ≤ P)
    (hB : P ≤ B) (hH : B + H ≤ Q) (hbu : B ≤ U) (huv : U < V) (hvb : V ≤ B + H)
    (hu : U.Prime) (hv : V.Prime) (hm : ∀ x ≤ H, (B + x).Prime → (B + x) % 4 = 1) :
    U ∈ zeroPairStarts P Q H := by
  classical
  obtain ⟨i, hi⟩ := exists_oddPrime_eq hu (by omega)
  obtain ⟨j, hj⟩ := exists_oddPrime_eq hv (by omega)
  have hij : i < j := oddPrime_strictMono.lt_iff_lt.mp (by rwa [hi, hj])
  have hn : oddPrime (i + 1) ≤ V := hj ▸ oddPrime_strictMono.monotone hij
  have hnext : U < oddPrime (i + 1) := hi ▸ oddPrime_strictMono (Nat.lt_succ_self _)
  have hz (u : ℕ) (hl : B ≤ oddPrime u) (hh : oddPrime u ≤ B + H) : rokickiDigit u = 0 := by
    apply rokickiDigit_eq_zero_iff.mpr
    change oddPrime u % 4 = 1
    have he : B + (oddPrime u - B) = oddPrime u := by omega
    simpa only [he] using hm (oddPrime u - B) (by omega) (by rw [he]; exact Nat.prime_nth_prime _)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, i, hi, by omega, by omega,
    hz i (by omega) (by omega), hz (i + 1) (by omega) (by omega)⟩

/-- A starting prime can be reported by at most k translated clusters: its candidate
index and its value uniquely determine the translation parameter. -/
theorem card_le_mul_zeroPairStarts {P Q W c H k : ℕ} (S : Finset ℕ) (b : Fin k → ℕ)
    (hP : 3 ≤ P) (hW : 0 < W) (hb : ∀ i, b i ≤ H)
    (hl : ∀ t ∈ S, P ≤ W * t + c) (hu : ∀ t ∈ S, W * t + c + H ≤ Q)
    (hm : ∀ t ∈ S, ∀ x ≤ H, (W * t + c + x).Prime → (W * t + c + x) % 4 = 1)
    (hc : ∀ t ∈ S, ∃ i j, b i < b j ∧ (W * t + c + b i).Prime ∧ (W * t + c + b j).Prime) :
    S.card ≤ k * (zeroPairStarts P Q H).card := by
  classical
  have hs (t : S) : ∃ i, W * t.val + c + b i ∈ zeroPairStarts P Q H := by
    obtain ⟨i, j, hij, hi, hj⟩ := hc t t.property
    exact ⟨i, lower_mem_zeroPairStarts hP (hl t t.property) (hu t t.property)
      (Nat.le_add_right _ _) (Nat.add_lt_add_left hij _) (Nat.add_le_add_left (hb j) _)
      hi hj (hm t t.property)⟩
  choose idx hidx using hs
  let f (t : S) : Fin k × (zeroPairStarts P Q H) :=
    (idx t, ⟨W * t.val + c + b (idx t), hidx t⟩)
  have hf : Function.Injective f := by
    intro t u he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg (fun v : Fin k × (zeroPairStarts P Q H) ↦ v.2.val) he
    change idx t = idx u at he₁
    change W * t.val + c + b (idx t) = W * u.val + c + b (idx u) at he₂
    rw [he₁] at he₂
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel (Nat.add_right_cancel he₂)))
  simpa using Fintype.card_le_of_injective f hf

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.card_le_mul_zeroPairStarts
