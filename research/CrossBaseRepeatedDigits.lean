/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseTransientCoding
import research.CrossBaseBilateralCompression

/-! # Periods after repeating every binary digit -/

namespace RokickiConstant.CrossBase

/-- Repetition of each digit stretches a nonconstant periodic digit sequence. Every period
of the stretched reading is divisible by the repetition length. -/
def repeatedDigitGrid : Prop := ∀ (k N : ℕ), 2 ≤ k → 0 < N → ∀ w : ℕ → ℕ,
  (∀ j, w j ≤ 1) → (∀ j, binaryTail w j ∈ Set.Ioo 0 1) →
  (∃ a : ℤ, (2 ^ N - 1) * ((2 ^ k - 1) * expansionTail (2 ^ k) w 0) = a) →
    k ∣ N ∧ ∃ u : ℤ, (2 ^ (N / k) - 1) * binaryTail w 0 = u

private theorem block_const {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (i L c : ℕ)
    (h : ∀ j < L, d (i + j) = c) :
    2 ^ L * binaryTail d i = (2 ^ L - 1) * c + binaryTail d (i + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have he := ih fun j hj ↦ h j (by omega)
    have hn := binaryTail_succ hd (i + L)
    rw [h L (by omega)] at hn
    rw [pow_succ, Nat.add_succ]
    linear_combination 2 * he - hn

/-- The normalized sparse reading repeats each digit in `k` consecutive binary positions. -/
theorem normalized_sparse_eq_repeated {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1) :
    ((2 : ℝ) ^ k - 1) * expansionTail (2 ^ k) w 0 = binaryTail (fun j ↦ w (j / k)) 0 := by
  let d (j : ℕ) := w (j / k)
  let b : ℕ := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  have hb' : (b : ℝ) = 2 ^ k := by simp [b]
  have hd (j : ℕ) : d j ≤ 1 := hw _
  let E (n : ℕ) := binaryTail d (n * k) - (b - 1 : ℝ) * expansionTail b w n
  have hs (n : ℕ) : E (n + 1) = (b : ℝ) * E n := by
    have hblock := block_const hd (n * k) k (w n) fun j hj ↦ by
      dsimp [d]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hj, zero_add]
    have hsy := expansionTail_succ hb (fun j ↦ (hw j).trans_lt hb) n
    dsimp [E]
    rw [Nat.add_mul, Nat.one_mul, ← hb'] at *
    linear_combination -hblock - ((b : ℝ) - 1) * hsy
  have hscale (n : ℕ) : E n = (b : ℝ) ^ n * E 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hs, ih, pow_succ]; ring
  have hbound (n : ℕ) : |E n| ≤ 1 := by
    have hx := binaryTail_mem_Icc hd (n * k)
    obtain ⟨hyl, hyr⟩ := expansionTail_binary_mem_Icc hb hw n
    have hbpos : 0 < (b : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < b by omega))
    have hmul := (le_div_iff₀' hbpos).mp hyr
    dsimp [E]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, mul_nonneg hbpos.le hyl]⟩
  have he : E 0 = 0 := by
    by_contra hn
    have hpos := abs_pos.mpr hn
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (1 / |E 0|) (show 1 < (b : ℝ) by exact_mod_cast (show 1 < b by omega))
    have hlt := (div_lt_iff₀ hpos).mp hn'
    have hh := hbound n
    rw [hscale, abs_mul, abs_of_pos (by positivity : 0 < (b : ℝ) ^ n)] at hh
    linarith
  simpa only [E, Nat.zero_mul, sub_eq_zero, hb', d] using (sub_eq_zero.mp he).symm

private theorem periodic_of_binary_grid {d : ℕ → ℕ} {H : ℕ} (hd : ∀ n, d n ≤ 1)
    (hx : binaryTail d 0 ∈ Set.Ioo 0 1) (hH : 0 < H)
    (hg : ∃ a : ℤ, (2 ^ H - 1) * binaryTail d 0 = a) : Function.Periodic d H := by
  obtain ⟨a, ha⟩ := hg
  have hp := two_pow_mul_tsum_sub_binaryTail hd H
  rw [← binaryTail_zero] at hp
  let P : ℤ := ∑ j ∈ Finset.range H, (d j : ℤ) * 2 ^ (H - 1 - j)
  have he : binaryTail d H - binaryTail d 0 = (a - P : ℤ) := by
    dsimp [P]; push_cast; linarith
  have hb := binaryTail_mem_Icc hd H
  have hl : (-1 : ℤ) < a - P := by
    exact_mod_cast (show (-1 : ℝ) < ((a - P : ℤ) : ℝ) by rw [← he]; linarith [hx.2, hb.1])
  have hu : a - P < (1 : ℤ) := by
    exact_mod_cast (show ((a - P : ℤ) : ℝ) < 1 by rw [← he]; linarith [hx.1, hb.2])
  have hz : a - P = 0 := by omega
  rw [hz, Int.cast_zero, sub_eq_zero] at he
  have htail (n : ℕ) : binaryTail d n = binaryTail d (H + n) := by
    induction n with
    | zero => simpa using he.symm
    | succ n ih => exact binaryTail_succ_eq_of_binaryTail_eq hd (i := n) (j := H + n) (by omega) ih
  intro n
  rw [Nat.add_comm]
  exact (apply_eq_of_binaryTail_eq hd (i := n) (j := H + n) (by omega) (htail n)).symm

/-- The only possible transition in a stretched word is at a block boundary. -/
theorem repeatedDigitGrid_proof : repeatedDigitGrid := by
  intro k N hk hN w hw hi ⟨a, ha⟩
  let f (n : ℕ) := w (n / k)
  have hf (n : ℕ) : f n ≤ 1 := hw _
  have hread := normalized_sparse_eq_repeated hk hw
  have hfx : binaryTail f 0 ∈ Set.Ioo 0 1 := by
    have hone {c : ℕ} (hh : ∀ j, f j = c) (n : ℕ) : w n = c := by
      simpa [f, Nat.mul_div_cancel _ (by omega : 0 < k)] using hh (n * k)
    have hb := binaryTail_mem_Icc hf 0
    constructor
    · refine lt_of_le_of_ne hb.1 fun he ↦ (hi 0).1.ne' ?_
      apply (binaryTail_eq_zero_iff hw).mpr
      intro n
      exact hone (by simpa using (binaryTail_eq_zero_iff hf).mp he.symm) _
    · refine lt_of_le_of_ne hb.2 fun he ↦ (hi 0).2.ne ?_
      apply (binaryTail_eq_one_iff hw).mpr
      intro n
      exact hone (by simpa using (binaryTail_eq_one_iff hf).mp he) _
  have hp : Function.Periodic f N := periodic_of_binary_grid hf hfx hN ⟨a, by rwa [← hread]⟩
  have htrans : ∃ n, f n ≠ f (n + 1) := by
    by_contra! he
    have hall (n : ℕ) : f n = f 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← he n, ih]
    have hc := Nat.le_one_iff_eq_zero_or_eq_one.mp (hf 0)
    rcases hc with hc | hc
    · exact hfx.1.ne' ((binaryTail_eq_zero_iff hf).mpr (fun j ↦ (hall _).trans hc))
    · exact hfx.2.ne ((binaryTail_eq_one_iff hf).mpr (fun j ↦ (hall _).trans hc))
  have boundary (n : ℕ) (hdiff : f n ≠ f (n + 1)) : k ∣ n + 1 := by
    by_contra hh
    exact hdiff (by simp [f, Nat.succ_div_of_not_dvd hh])
  obtain ⟨n, hdiff⟩ := htrans
  have hdiv₁ := boundary n hdiff
  have hdiff' : f (n + N) ≠ f (n + N + 1) := by
    rwa [hp n, show n + N + 1 = n + 1 + N by omega, hp]
  have hdiv₂ := boundary (n + N) hdiff'
  rw [show n + N + 1 = n + 1 + N by omega] at hdiv₂
  have hdiv : k ∣ N := (Nat.dvd_add_right hdiv₁).mp hdiv₂
  obtain ⟨q, hq⟩ := hdiv
  have hq' : N / k = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  have hper : Function.Periodic w q := by
    intro n
    have hh := hp (n * k)
    rw [hq, Nat.mul_comm k q, ← Nat.add_mul] at hh
    simpa only [f, Nat.mul_div_cancel _ (by omega : 0 < k)] using hh
  obtain ⟨u, hu⟩ := binaryTail_grid_of_periodic hw hper
  exact ⟨⟨q, hq⟩, u, by rw [hq']; exact_mod_cast hu⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.repeatedDigitGrid_proof
