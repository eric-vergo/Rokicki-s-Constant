/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseThirdMachine
import research.CrossBaseThirdDivision

/-! # No periodic collision with the first predecessor -/

namespace RokickiConstant.CrossBase.Third

private def state (p k : ℤ) : ℤ := if p = 0 then k else (1 - k) % 3

private def mismatch (r e : ℤ) : ℤ := if r = e then 0 else 1

private theorem table {p b k l m : ℤ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hk : 0 ≤ k ∧ k ≤ 2)
    (hl : l = (2 * k + b) % 3) (hm : m = (2 * l + p) % 3) :
    state (1 - p) m = (1 - state p k + mismatch b p) % 3 ∧
    (state p k = 2 ↔ k = 2) ∧ (state p k = mismatch b p ↔ l = 0) := by
  subst m l
  obtain ⟨_, _⟩ := hp
  obtain ⟨_, _⟩ := hb
  obtain ⟨_, _⟩ := hk
  interval_cases p <;> interval_cases b <;> interval_cases k <;> decide

variable {u v : ℕ → ℕ} {s : ℤ}

private theorem machine_of_pair (h : Pair u v) (hs : s = 1 ∨ s = -1)
    (he : IntCongr (3 * binaryTail u 0) (s * (expansionTail 4 v 0 - expansionTail 4 u 0))) :
    Machine (fun i ↦ state (orient s (bit i)) (carry u (2 * i)))
      (fun i ↦ mismatch (wrap u v i) (bit i)) := by
  have ht (i : ℕ) :
      state (orient s (bit (i + 1))) (carry u (2 * (i + 1))) =
        (1 - state (orient s (bit i)) (carry u (2 * i)) + mismatch (wrap u v i) (bit i)) % 3 ∧
      (state (orient s (bit i)) (carry u (2 * i)) = 2 ↔ carry u (2 * i) = 2) ∧
      (state (orient s (bit i)) (carry u (2 * i)) = mismatch (wrap u v i) (bit i) ↔
        carry u (2 * i + 1) = 0) := by
    obtain ⟨h₁, h₂⟩ := h.division hs he i
    have hb : 0 ≤ orient s (wrap u v i) ∧ orient s (wrap u v i) ≤ 1 := by
      have := wrap_bound u v i
      unfold orient
      split <;> omega
    have hp : 0 ≤ orient s (bit i) ∧ orient s (bit i) ≤ 1 := by
      unfold orient bit
      split <;> omega
    have hr := table hp hb (h.carry_range (2 * i)) h₁ h₂
    rw [show mismatch (orient s (wrap u v i)) (orient s (bit i)) =
        mismatch (wrap u v i) (bit i) by unfold mismatch orient; split_ifs <;> omega] at hr
    rw [bit_succ, show orient s (1 - bit i) = 1 - orient s (bit i) by unfold orient; split <;> ring]
    exact hr
  refine ⟨?_, ?_, fun i ↦ (ht i).1, ?_, ?_⟩
  · intro i
    dsimp [state]
    have := h.carry_range (2 * i)
    split <;> omega
  · intro i
    dsimp [mismatch]
    split <;> omega
  · intro i
    have hr := h.wrap_iff (2 * i)
    have hc := h.carry_range (2 * i)
    have hw := wrap_bound u v (2 * i)
    rw [show bit (2 * i) = 0 by unfold bit; omega] at hr
    dsimp [mismatch]
    simp only [show bit (2 * i) = 0 by unfold bit; omega, (ht i).2.1]
    split_ifs <;> omega
  · intro i
    have hr := h.wrap_iff (2 * i + 1)
    have hc := h.carry_range (2 * i + 1)
    have hw := wrap_bound u v (2 * i + 1)
    rw [show bit (2 * i + 1) = 1 by unfold bit; omega] at hr
    simp only [(ht i).2.2, show bit (2 * i + 1) = 1 by unfold bit; omega]
    unfold mismatch
    split_ifs <;> omega

private theorem oriented {P : ℕ} (hP : 0 < P) (hs : s = 1 ∨ s = -1)
    (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (hi : binaryTail u 0 ∈ Set.Ioo 0 1) (hj : binaryTail v 0 ∈ Set.Ioo 0 1)
    (h : 3 * (binaryTail v 0 - binaryTail u 0) = 1 ∨
      3 * (binaryTail v 0 - binaryTail u 0) = -2)
    (he : IntCongr (3 * binaryTail u 0) (s * (expansionTail 4 v 0 - expansionTail 4 u 0))) :
    False := by
  have hh := pair_of_start hu hv (binaryTail_mem_Ioo_of_periodic hP hu pu hi)
    (binaryTail_mem_Ioo_of_periodic hP hv pv hj) h
  apply (machine_of_pair hh hs he).not_periodic (2 * P) (by omega)
  intro i
  have htail {w : ℕ → ℕ} (hw : Function.Periodic w P) :
      binaryTail w (i + 2 * P) = binaryTail w i := by
    apply tsum_congr
    intro j
    rw [show i + 2 * P + j = i + j + P + P by omega, hw, hw]
  dsimp only [wrap]
  rw [htail pu, htail pv, show bit (i + 2 * P) = bit i by unfold bit; omega]

/-- Nontrivial collisions of the prescribed form force a periodic solution of
the three-state rule, which is impossible. -/
theorem thirdCollisionImpossible_proof : thirdCollisionImpossible := by
  intro u v P s hP hs hu hv pu pv hi hj h₁ h₂
  obtain ⟨n, hn⟩ := h₁
  have hlo : -3 < n := by exact_mod_cast (show (-3 : ℝ) < n by linarith [hi.1, hj.2])
  have hhi : n < 3 := by exact_mod_cast (show (n : ℝ) < 3 by linarith [hi.2, hj.1])
  rcases (show n = 0 ∨ (n = -1 ∨ n = 2) ∨ (n = 1 ∨ n = -2) by omega) with h | h | h
  · rw [h] at hn
    push_cast at hn
    linarith
  · exact (oriented hP hs hu hv pu pv hi hj (by
      rcases h with rfl | rfl <;> norm_num at hn <;>
        first | left; linarith | right; linarith) h₂).elim
  · obtain ⟨m, hm⟩ := h₂
    have hs' : -s = 1 ∨ -s = -1 := by omega
    exact (oriented hP hs' hv hu pv pu hj hi (by
      rcases h with rfl | rfl <;> norm_num at hn <;> first | left; linarith | right; linarith)
      ⟨m - n, by push_cast; linarith⟩).elim

end RokickiConstant.CrossBase.Third

#print axioms RokickiConstant.CrossBase.Third.thirdCollisionImpossible_proof
