/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseDeepPredecessor

/-! # A bilateral lift at the full width of the circle -/

namespace RokickiConstant.CrossBase

/-- At width one, every target outside the common endpoints of the integer translates
still has a unique lift in the open interval, common to all depths. -/
theorem bilateral_full_width_lift {T : ℕ → Set ℝ} {a x : ℝ}
    (hT : ∀ j, T j ⊆ Set.Icc a (a + 1)) (hx : ¬ IntCongr x a)
    (h : ∀ j, Bilateral {z | ∃ n : ℤ, z - n ∈ T j} x) :
    ∃ n : ℤ, ∀ j, Bilateral (T j) (x - n) := by
  let n := ⌊x - a⌋
  have hn : (n : ℝ) ≤ x - a := Int.floor_le _
  have h₁ : a < x - n := by
    have hh : (n : ℝ) ≠ x - a := fun he ↦ hx ⟨n, he.symm⟩
    linarith [lt_of_le_of_ne hn hh]
  have h₂ : x - n < a + 1 := by
    have := Int.lt_floor_add_one (x - a)
    dsimp [n]
    linarith
  refine ⟨n, fun j e he ↦ ?_⟩
  let t := min e (min (x - n - a) (a + 1 - (x - n)))
  have ht : 0 < t := lt_min he (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂))
  have hte : t ≤ e := min_le_left _ _
  have ht₁ : t ≤ x - n - a := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ a + 1 - (x - n) := (min_le_right _ _).trans (min_le_right _ _)
  have pin {z : ℝ} {m : ℤ} (hz : z - m ∈ T j) (hl : x - t < z) (hr : z < x + t) : m = n := by
    obtain ⟨ha, hb⟩ := hT j hz
    have hmn : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
    have hnm : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
    omega
  obtain ⟨⟨l, ⟨m, hl⟩, hll, hlr⟩, ⟨r, ⟨q, hr⟩, hrl, hrr⟩⟩ := h j t ht
  have hmn := pin hl hll (by linarith)
  have hqn := pin hr (by linarith) hrr
  rw [hmn] at hl
  rw [hqn] at hr
  exact ⟨⟨_, hl, by linarith, by linarith⟩, ⟨_, hr, by linarith, by linarith⟩⟩

/-- At the full alphabet width, a state different from the common endpoint still has a
bilateral sparse predecessor at every depth. -/
theorem exists_full_width_predecessor {d : ℕ → ℕ} {k H : ℕ} {r : ℚ} {s : ℤ} {c x : ℝ}
    (hd : ∀ i, d i ≤ 1) (hk : 2 ≤ k) (hs : s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1))
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : deepBilateral d k H x) (hne : ¬IntCongr x c) :
    ∃ y : ℝ, IntCongr x (c + s * y) ∧
      ∀ j : ℕ, Bilateral (expansionTail (2 ^ k) d '' positivePhase (k ^ j * H)) y := by
  let S (j : ℕ) := expansionTail (2 ^ k) d '' positivePhase (k ^ j * H)
  let T (j : ℕ) := (fun y : ℝ ↦ c + s * y) '' S j
  have hcircle (j : ℕ) : Bilateral {z | ∃ n : ℤ, z - n ∈ T j} x :=
    deep_affine_witnesses hd hk hr hc hx j
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  have hb' : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hS {y : ℝ} {j : ℕ} (hy : y ∈ S j) : ((2 : ℝ) ^ k - 1) * y ∈ Set.Icc 0 1 := by
    obtain ⟨n, -, rfl⟩ := hy
    obtain ⟨hl, hu⟩ := expansionTail_binary_mem_Icc hb hd n
    push_cast at hu
    exact ⟨mul_nonneg hb'.le hl, (le_div_iff₀' hb').mp hu⟩
  have hcommon : ∃ n : ℤ, ∀ j, Bilateral (T j) (x - n) := by
    rcases hs with he | he
    · apply bilateral_full_width_lift (a := c) _ hne hcircle
      rintro j _ ⟨y, hy, rfl⟩
      obtain ⟨hl, hu⟩ := hS hy
      rw [he]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · apply bilateral_full_width_lift (a := c - 1) _ _ hcircle
      · rintro j _ ⟨y, hy, rfl⟩
        obtain ⟨hl, hu⟩ := hS hy
        rw [he]
        push_cast
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨u, hu⟩
        exact hne ⟨u - 1, by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := hcommon
  have hsr : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> push_cast <;> linarith
  let y := (x - n - c) / s
  have hy : c + s * y = x - n := by dsimp [y]; field_simp [hsr]; ring
  refine ⟨y, ⟨n, by rw [hy]; ring⟩, ?_⟩
  intro j
  apply bilateral_affine_inverse (c := c) hsr
  rw [hy]
  exact hn j

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.bilateral_full_width_lift

#print axioms RokickiConstant.CrossBase.exists_full_width_predecessor
