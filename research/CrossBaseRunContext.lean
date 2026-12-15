/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSync
import research.CrossBaseRunContextTargets

/-! # Backward recovery of a block before the start of a run -/

namespace RokickiConstant.CrossBase.Sync

variable {d : ℕ → ℕ} {t n m a l : ℕ} {s : ℤ}

/-- Once the input bit and phase are fixed, the following three
output bits uniquely determine the preceding pair. -/
theorem backward_pair {e b x y x' y' u v w : ℕ}
    (hx : x ≤ 1) (hy : y ≤ 1) (hx' : x' ≤ 1) (hy' : y' ≤ 1)
    (h : Allowed e b x y u v w) (h' : Allowed e b x' y' u v w) :
    x = x' ∧ y = y' := by
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨r, hr, hr'⟩ := h'
  have h₁ : 3 * (2 * (x : ℤ) + y - (2 * x' + (y' : ℤ))) = 4 * (z - r) := by omega
  have h₂ : 2 * (x : ℤ) + y - (2 * x' + (y' : ℤ)) =
      4 * ((2 * (x : ℤ) + y - (2 * x' + (y' : ℤ))) - (z - r)) := by linarith
  have h₃ : 2 * (x : ℤ) + y - (2 * x' + (y' : ℤ)) - (z - r) = 0 := by omega
  rw [h₃] at h₂
  omega

private theorem left_block (hd : ∀ i, d i ≤ 1) (hw : Windows d s a t)
    (hn : 2 ∣ n) (hm : 2 ∣ m) (ht : t + 2 * l ≤ 2 * min n m)
    (hsrc : ∀ j ≤ l, d (n - j) = d (m - j))
    (htrip : ∀ r ≤ 2, d (2 * n + r) = d (2 * m + r)) :
    ∀ j ≤ 2 * l, d (2 * n - j) = d (2 * m - j) := by
  have block (j : ℕ) (hj : j ≤ l) :
      ∀ r ≤ 2 * j + 2, d (2 * (n - j) + r) = d (2 * (m - j) + r) := by
    induction j with
    | zero => simpa using htrip
    | succ j ih =>
      let N := n - (j + 1)
      let M := m - (j + 1)
      have hN : 2 * N + 2 = 2 * (n - j) := by dsimp [N]; omega
      have hM : 2 * M + 2 = 2 * (m - j) := by dsimp [M]; omega
      have hi := ih (by omega)
      have H (r : ℕ) (hr : r ≤ 2 * j + 2) :
          d (2 * N + 2 + r) = d (2 * M + 2 + r) := by rw [hN, hM]; exact hi r hr
      have h₀ := hw N (by dsimp [N]; omega)
      have h₁ := hw M (by dsimp [M]; omega)
      have he : bit a N = bit a M := by dsimp [bit, N, M]; omega
      have h₂ : d N = d M := hsrc _ hj
      rw [he, h₂, H 0 (by omega), H 1 (by omega), H 2 (by omega)] at h₀
      obtain ⟨hx, hy⟩ := backward_pair (hd _) (hd _) (hd _) (hd _) h₀ h₁
      rintro (_ | _ | r) hr
      · exact hx
      · exact hy
      · rw [show 2 * (n - (j + 1)) + (r + 1 + 1) = 2 * N + 2 + r by dsimp [N]; omega,
          show 2 * (m - (j + 1)) + (r + 1 + 1) = 2 * M + 2 + r by dsimp [M]; omega]
        exact H r (by omega)
  intro j hj
  have h := block l le_rfl (2 * l - j) (by omega)
  rwa [show 2 * (n - l) + (2 * l - j) = 2 * n - j by omega,
    show 2 * (m - l) + (2 * l - j) = 2 * m - j by omega] at h

set_option maxHeartbeats 450000 in
/-- Left contexts grow by a factor of two with each additional
dyadic level of synchronization. -/
theorem runContext_proof : runContext := by
  intro d s A t hd hs hr hc k
  obtain ⟨a, ha, h⟩ : ∃ a : ℕ, a ≤ 1 ∧ (15 : ℤ) ∣ A + s * 2 ^ t * (1 + 3 * a) := by
    rcases hc with h | h
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by norm_num; exact h⟩
  have hw : Windows d s a t := fun _ ht ↦ window hd hs hr ha h ht
  induction k with
  | zero =>
    intro n m l hn hm h₀ h₁ _ _ j hj
    have h₂ := hn.2.2.1
    have h₃ := hm.2.2.1
    have := hd (n - 1)
    have := hd (m - 1)
    have := hd (n + 1)
    norm_num at hj
    interval_cases j <;> first | exact h₀ | omega
  | succ k ih =>
    intro n m l hn hm h₀ h₁ hl ht
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ] at hl
    rw [pow_succ, pow_succ] at ht
    rw [le_min_iff] at ht
    obtain ⟨n, rfl⟩ := even_start hd hw (by nlinarith [ht.1]) hn
    obtain ⟨m, rfl⟩ := even_start hd hw (by nlinarith [ht.2]) hm
    obtain ⟨hn', hna⟩ := pullback hd hw (by nlinarith [ht.1]) (by omega) hn
    obtain ⟨hm', hma⟩ := pullback hd hw (by nlinarith [ht.2]) (by omega) hm
    have hne := even_start hd hw (by nlinarith [ht.1]) hn'
    have hme := even_start hd hw (by nlinarith [ht.2]) hm'
    have hbit (r : ℕ) (hr : r ≤ 1) : d (n + r) = d (m + r) := by
      rw [hna _ (by omega), hma _ (by omega)]
      unfold bit
      omega
    rw [pow_succ']
    apply left_block hd hw hne hme
    · rw [mul_min_of_nonneg _ _ (by decide : (0 : ℕ) ≤ 2), le_min_iff]
      constructor <;> nlinarith [ht.1, ht.2]
    · exact ih n m _ hn' hm' (hbit 0 (by decide)) (hbit 1 (by decide))
        (by omega) (by rw [pow_succ, le_min_iff]; constructor <;> nlinarith [ht.1, ht.2])
    · intro r hr
      have hn₀ := hn.2.2.2 0 (by omega)
      have hm₀ := hm.2.2.2 0 (by omega)
      interval_cases r <;> first | exact h₀ | exact h₁ | exact hn₀.symm.trans (h₀.trans hm₀)

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.runContext_proof
