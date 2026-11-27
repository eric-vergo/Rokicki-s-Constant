/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.PrimeBlocks

/-!
# Recurrent prime words


At each fixed length, a sufficiently late suffix has exactly the recurrent words.
Shiu's runs therefore give a lower bound for recurrent words of the actual odd primes.
-/

open Filter
namespace RokickiConstant.BinarySeq

/-- The words starting arbitrarily late in the original sequence. -/
def recurrentFactors (a : ℕ → Fin 2) (L : ℕ) : Set (Fin L → Fin 2) :=
  {w | ∃ᶠ n in atTop, factor a L n = w}

/-- Removing a finite prefix leaves precisely the recurrent length-`L` words. -/
theorem exists_range_suffix_eq_recurrentFactors (a : ℕ → Fin 2) (L : ℕ) :
    ∃ N, Set.range (factor (fun n ↦ a (N + n)) L) = recurrentFactors a L := by
  classical
  have h : ∀ w : Fin L → Fin 2, ∀ᶠ n : ℕ in atTop,
      factor a L n = w → w ∈ recurrentFactors a L := by
    intro w
    by_cases hw : w ∈ recurrentFactors a L
    · exact Eventually.of_forall fun _ _ ↦ hw
    · exact (not_frequently.mp hw).mono fun _ hn he ↦ (hn he).elim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 h)
  refine ⟨N, Set.ext fun w ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    apply hN (N + n) (by omega)
    funext t
    simp [factor, Nat.add_assoc]
  · intro hw
    obtain ⟨n, hn, he⟩ := frequently_atTop.1 hw N
    refine ⟨n - N, ?_⟩
    rw [← he]
    funext t
    simp only [factor]
    congr 1
    omega

/-- Long constant runs of each symbol force at least `2L` recurrent words. -/
theorem two_mul_le_card_recurrentFactors {a : ℕ → Fin 2}
    (hrun : ∀ c : Fin 2, ∀ L, ∃ s, ∀ i < L, a (s + i) = c) {L : ℕ} (hL : 1 ≤ L) :
    2 * L ≤ Nat.card (recurrentFactors a L) := by
  obtain ⟨N, hN⟩ := exists_range_suffix_eq_recurrentFactors a L
  rw [← hN]
  apply two_mul_le_complexity (a := fun n ↦ a (N + n)) _ hL
  intro c l
  obtain ⟨s, hs, h⟩ := exists_le_forall_lt_eq hrun c N l
  exact ⟨s - N, fun i hi ↦ by simpa only [show N + (s - N + i) = s + i by omega] using h i hi⟩

end RokickiConstant.BinarySeq

/-- Under Shiu modulo four, at least `2L` length-`L` prime words recur arbitrarily late. -/
theorem RokickiConstant.ShiuHypothesis.two_mul_le_card_recurrentPrimeBlocks
    (h : RokickiConstant.ShiuHypothesis 4) {L : ℕ} (hL : 1 ≤ L) :
    2 * L ≤ Nat.card {w : Fin L → Fin 2 | ∃ᶠ n in atTop, RokickiConstant.primeBlock L n = w} :=
  RokickiConstant.BinarySeq.two_mul_le_card_recurrentFactors
    (a := fun n ↦ RokickiConstant.primeBlock 1 n 0) h.exists_forall_lt_primeBlock_eq hL

#print axioms RokickiConstant.ShiuHypothesis.two_mul_le_card_recurrentPrimeBlocks
