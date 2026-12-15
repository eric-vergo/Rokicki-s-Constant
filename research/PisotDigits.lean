/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotDigitTargets
import research.Pisot

/-! # Applying the classification to the two prime digits -/

open Real
namespace RokickiConstant.Pisot

theorem digitLaw_of_runs {K : Type*} [Field K] [NumberField K]
    {ι : K →+* ℝ} {β : K} (hb : contracts ι β)
    (hr : ∀ c : ℕ, c ≤ 1 → ∀ L : ℕ, ∃ n, ∀ i < L, rokickiDigit (n+i) = c) :
    digitLaw ι β := by
  let s (n : ℕ) : Fin 2 := ⟨rokickiDigit n, Nat.lt_succ_of_le (rokickiDigit_le_one n)⟩
  have hs (a : Fin 2) (L : ℕ) : ∃ n, ∀ i < L, s (n+i) = a := by
    obtain ⟨n,hn⟩ := hr a.val (by omega) L
    exact ⟨n,fun i hi ↦ Fin.ext (hn i hi)⟩
  intro x hx
  have he := (runLaw_proof hb s hs (fun a ↦ (a.val : K))).mp
    ⟨x,by simpa [s] using hx⟩ 0 1
  simp at he

end RokickiConstant.Pisot
