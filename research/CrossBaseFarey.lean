/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFareyCertificate

/-! # Denominator bounds at three shifts of the original prime readings -/

namespace RokickiConstant.CrossBase.Farey

variable {C N t Q : ℕ} {x : ℝ} {A : ℤ}

/-- Moving a power of two into the numerator preserves the residual
denominator even when the original fraction was not reduced. -/
theorem shifted (h : bounds C (2 ^ N) x) (he : x = A / (2 ^ t * Q))
    (e k : ℕ) (ht : t ≤ e) (hn : k + e = N) :
    ∃ B : ℤ, bounds C (2 ^ k) ((B : ℝ) / Q) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨2 ^ m * A, ?_⟩
  have hx : (2 : ℝ) ^ e * x = (2 ^ m * A : ℝ) / Q := by
    rw [he, hm, pow_add, mul_comm ((2 : ℝ) ^ t), mul_assoc, ← mul_div_assoc ((2 : ℝ) ^ t),
      mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ t ≠ 0), mul_div_assoc]
  unfold bounds at *
  push_cast at h ⊢
  rw [← hn, pow_add, ← mul_assoc, mul_assoc _ _ x, hx] at h
  exact h

set_option exponentiation.threshold 12288 in
private theorem apply_tests (h : bounds C (2 ^ 12288) x)
    (hc : bracket C (2 ^ 12288) (2 ^ 6140) ∧ bracket C (2 ^ 256) (2 ^ 120) ∧
      gap C (2 ^ 8) 15)
    (hq : 0 < Q) (he : x = A / (2 ^ t * Q)) :
    2 ^ 6140 < 2 ^ t * Q ∧ (t ≤ 12032 → 2 ^ 120 < Q) ∧ (Q = 15 → 12280 < t) := by
  refine ⟨test (A := A) h (by positivity) (by positivity) (by push_cast; exact he) hc.1, ?_, ?_⟩
  · intro ht
    obtain ⟨B, hb⟩ := shifted h he 12032 256 ht rfl
    exact test (A := B) hb (by positivity) hq rfl hc.2.1
  · rintro rfl
    by_contra! ht
    obtain ⟨B, hb⟩ := shifted h he 12280 8 ht rfl
    exact test_gap (A := B) hb (by positivity) hq rfl hc.2.2

/-- These finite tests apply unconditionally to both actual prime readings. -/
theorem fareyRestriction_proof : fareyRestriction := by
  intro Q t A hq he
  rcases he with he | he
  · exact apply_tests (prime_bounds true) (certificates true) hq he
  · exact apply_tests (prime_bounds false) (certificates false) hq he

end RokickiConstant.CrossBase.Farey

#print axioms RokickiConstant.CrossBase.Farey.fareyRestriction_proof
