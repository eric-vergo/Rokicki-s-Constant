/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelPattern

/-! # Rational, algebraic and all-rational controls for the same witness -/

open Filter
namespace RokickiConstant.GapModel
namespace Channel

/-- The two arithmetic predicates agree at every base of the witness. -/
theorem exact_profile {x : ℕ → ℕ} {A : Set ℕ} {K : Subfield ℝ}
    (h : profile A K x) {b : ℕ} (hb : 2 ≤ b) :
    ((∃ q : ℚ, total x b = q) ↔ b ∈ A) ∧ (IsAlgebraic ℚ (total x b) ↔ b ∈ A) := by
  have ha : b ∈ A → ∃ q : ℚ, total x b = q := by
    intro hh
    obtain ⟨q,hq,_⟩ := h.1 b hb hh
    exact ⟨q,hq.tsum_eq⟩
  have hr : (∃ q : ℚ, total x b = q) → IsAlgebraic ℚ (total x b) := by
    rintro ⟨q,hq⟩
    rw [hq]
    simpa using (isAlgebraic_algebraMap (A := ℝ) q)
  have hp : IsAlgebraic ℚ (total x b) → b ∈ A := by
    intro hu
    by_contra hn
    exact h.2.transcendental ⟨b,hb,hn⟩ (hu.tower_top K)
  exact ⟨⟨hp ∘ hr,ha⟩,⟨hp,hr ∘ ha⟩⟩

theorem all_rational (M N : ℕ) (hm : 0 < M) :
    ∃ x : ℕ → ℕ, admissible M N x ∧ containsReadings (sourceField ∅) x ∧
      (∀ b : ℕ, 2 ≤ b → ∃ q : ℚ, HasSum (Box.entry b x) q ∧ Box.offGrid b q) ∧
      (∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime) := by
  obtain ⟨x,hx,hc,hp,hi⟩ := patternLaw_proof M N hm Set.univ ∅ Set.countable_empty
  exact ⟨x,hx,hc,fun b hb ↦ hp.1 b hb (Set.mem_univ b),hi⟩

/-- The pulse with coefficients (1,−5,6) preserves the first two bases. -/
theorem four_control :
    response 2 2 = 0 ∧ response 3 2 = 0 ∧ response 4 2 = 1/8 := by
  norm_num [response_eq,Finset.prod_range_succ]

end Channel

end RokickiConstant.GapModel
