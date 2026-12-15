/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSyncTail

/-! # Synchronizing left boundaries of constant and alternating runs -/

namespace RokickiConstant.CrossBase.Sync

variable {d : ℕ → ℕ} {a t n l : ℕ} {s : ℤ}

/-- The local phase test after the dyadic denominator is cleared. -/
def Windows (d : ℕ → ℕ) (s : ℤ) (a t : ℕ) : Prop :=
  ∀ i, t ≤ 2 * i →
    Allowed (normBit s (bit a i)) (normBit s (d i)) (d (2 * i)) (d (2 * i + 1))
      (d (2 * i + 2)) (d (2 * i + 3)) (d (2 * i + 4))

private theorem norm_le {b : ℕ} (hb : b ≤ 1) : normBit s b ≤ 1 := by
  unfold normBit
  split <;> omega

private theorem basic (hd : ∀ i, d i ≤ 1) (hw : Windows d s a t) (i : ℕ) (hi : t ≤ 2 * i) :
    (d (2 * i) ≠ d (2 * i + 2) → d (2 * i + 1) ≠ d (2 * i + 3)) ∧
    (d (2 * i + 1) ≠ d (2 * i + 3) → d (2 * i + 2) = d (2 * i + 4) → d i ≠ bit a i) ∧
    (d (2 * i) = d (2 * i + 2) → d (2 * i + 1) = d (2 * i + 3) →
      d (2 * i + 2) = d (2 * i + 4) → d i = bit a i) := by
  have hb : bit a i ≤ 1 := by unfold bit; omega
  obtain ⟨h₀, h₁, h₂⟩ := rules (norm_le hb) (norm_le (hd i))
    (hd _) (hd _) (hd _) (hd _) (hd _) (hw i hi)
  refine ⟨fun h ↦ (h₀ h).1, fun h h' he ↦ h₁ h h' (by rw [he]), ?_⟩
  intro h h' h''
  have he := h₂ h h' h''
  have := hd i
  unfold normBit at he
  split at he <;> omega

theorem even_start (hd : ∀ i, d i ≤ 1) (hw : Windows d s a t) (ht : t + 1 ≤ n)
    (h : runTwo d n l) : 2 ∣ n := by
  obtain ⟨hn, hl, hb, hm⟩ := h
  by_contra he
  have hf : n = 2 * (n / 2) + 1 := by omega
  have h₀ := (basic hd hw (n / 2) (by omega)).1
  have h₁ := hm 0 (by omega)
  simp only [add_zero] at h₁
  apply h₀
  · rwa [show 2 * (n / 2) = n - 1 by omega, show n - 1 + 2 = n + 1 by omega]
  · rwa [← hf, show 2 * (n / 2) + 3 = n + 2 by omega]

/-- A long enough left-maximal constant or alternating run pulls back
to a left-maximal alternating run at half the starting index. -/
theorem pullback (hd : ∀ i, d i ≤ 1) (hw : Windows d s a t)
    (ht : t + 2 ≤ 2 * n) (hl : 9 ≤ l) (h : runTwo d (2 * n) l) :
    runTwo d n ((l - 3) / 2) ∧ ∀ j < (l - 3) / 2, d (n + j) = bit a (n + j) := by
  obtain ⟨hn, -, hb, hm⟩ := h
  have ha (j : ℕ) (hj : j < (l - 3) / 2) : d (n + j) = bit a (n + j) := by
    apply (basic hd hw _ (by omega)).2.2
    · rw [mul_add]
      exact hm _ (by omega)
    · rw [mul_add, add_assoc, show 2 * n + 2 * j + 3 = 2 * n + (2 * j + 1) + 2 by omega]
      exact hm _ (by omega)
    · rw [mul_add, add_assoc, show 2 * n + 2 * j + 4 = 2 * n + (2 * j + 2) + 2 by omega]
      exact hm _ (by omega)
  have hh : d (n - 1) ≠ bit a (n - 1) := by
    apply (basic hd hw _ (by omega)).2.1
    · rwa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show 2 * (n - 1) + 3 = 2 * n + 1 by omega]
    · rw [show 2 * (n - 1) + 2 = 2 * n + 0 by omega,
        show 2 * (n - 1) + 4 = 2 * n + 0 + 2 by omega]
      exact hm 0 (by omega)
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, ha⟩
  · rw [ha 1 (by omega)]
    unfold bit at *
    omega
  · intro j hj
    rw [add_assoc, ha j (by omega), ha (j + 2) (by omega)]
    unfold bit
    omega

theorem fifteenthsSync_proof : fifteenthsSync := by
  intro d s A t hd hs hr hc k
  obtain ⟨a, ha, h⟩ : ∃ a : ℕ, a ≤ 1 ∧ (15 : ℤ) ∣ A + s * 2 ^ t * (1 + 3 * a) := by
    rcases hc with h | h
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by norm_num; exact h⟩
  have hw : Windows d s a t := fun _ ht ↦ window hd hs hr ha h ht
  induction k with
  | zero => simp
  | succ k ih =>
    intro n l h hl ht
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ] at ht hl ⊢
    obtain ⟨n, rfl⟩ := even_start hd hw (by nlinarith) h
    by_cases he : k = 0
    · simp [he]
    have hk' : 2 ≤ 2 ^ k := Nat.le_self_pow he _
    have hh := (pullback hd hw (by nlinarith) (by omega) h).1
    rw [mul_comm (2 ^ k)]
    exact mul_dvd_mul (dvd_refl 2) (ih _ _ hh (by omega) (by nlinarith))

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.pullback
#print axioms RokickiConstant.CrossBase.Sync.fifteenthsSync_proof
