/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GeneratingSeries

/-! # Factor complexity of the binary expansion of Rokicki's constant -/

namespace RokickiConstant

/-- A block beginning at position `n` of the prime digit sequence. -/
noncomputable def primeBlock (L n : ℕ) (t : Fin L) : Fin 2 :=
  ⟨Real.rokickiDigit (n + t), Nat.lt_succ_of_le (Real.rokickiDigit_le_one _)⟩

/-- The number of distinct words of length `L` that occur among the odd prime residues. -/
noncomputable def primeBlockComplexity (L : ℕ) : ℕ := Nat.card (Set.range (primeBlock L))

/-- Deleting the last digit maps the occurring words onto all shorter occurring words.
If two consecutive complexities agreed, every block would determine its next digit. -/
theorem primeBlockComplexity_lt_succ (L : ℕ) :
    primeBlockComplexity L < primeBlockComplexity (L + 1) := by
  classical
  let dropLast : Set.range (primeBlock (L + 1)) → Set.range (primeBlock L) :=
    fun w ↦ ⟨fun t ↦ w.val t.castSucc, by
      obtain ⟨n, hn⟩ := w.property
      exact ⟨n, by rw [← hn]; rfl⟩⟩
  have hs : Function.Surjective dropLast := by
    rintro ⟨_, n, rfl⟩
    exact ⟨⟨_, n, rfl⟩, rfl⟩
  by_contra! h
  simp only [primeBlockComplexity, Nat.card_eq_fintype_card] at h
  have hi := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (le_antisymm h (Fintype.card_le_of_surjective dropLast hs)))).2 hs
  apply (show ¬ ∃ p > 0, Function.EventuallyPeriodic Real.rokickiDigit p from
    fun ⟨_, hp, hper⟩ ↦ Real.not_eventuallyPeriodic_rokickiDigit hp hper)
  apply periodic_of_predictable_block _ Real.rokickiDigit_le_one 0 L
  intro i j _ _ he
  let word (n : ℕ) : Set.range (primeBlock (L + 1)) := ⟨_, n, rfl⟩
  have eq : dropLast (word i) = dropLast (word j) := by
    apply Subtype.ext
    funext t
    exact Fin.ext (he t t.isLt)
  exact congrArg Fin.val (congrFun (congrArg Subtype.val (hi eq)) (Fin.last L))

/-- The digits of the original constant have at least `L + 1` distinct words of length `L`. -/
theorem add_one_le_primeBlockComplexity (L : ℕ) : L + 1 ≤ primeBlockComplexity L := by
  induction L with
  | zero =>
    classical
    exact Nat.card_pos (α := Set.range (primeBlock 0))
  | succ L ih =>
    have := primeBlockComplexity_lt_succ L
    omega

end RokickiConstant
