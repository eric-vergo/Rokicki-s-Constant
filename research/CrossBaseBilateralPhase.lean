/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateral
import RokickiConstant.General.ErrorDistribution

/-! # Refining a phase for bilateral limits of binary tails -/

namespace RokickiConstant.CrossBase

/-- Real representatives modulo one of binary tails starting at eligible indices. -/
def phaseTails (d : ℕ → ℕ) (H N : ℕ) : Set ℝ :=
  {z | ∃ i ≥ N, H ∣ i ∧ ∃ n : ℤ, z = binaryTail d i + n}

/-- A two-sided limit on the period grid persists when the index modulus doubles. -/
def bilateralPhaseRefinement : Prop := ∀ (d : ℕ → ℕ) (H N : ℕ) (x : ℝ),
  (∀ i, d i ≤ 1) → (∃ a : ℤ, (2 ^ H - 1) * x = a) →
    Bilateral (phaseTails d H N) x → Bilateral (phaseTails d (2 * H) N) x

/-- A deterministic image of a proper subset of a finite set cannot cover that set. -/
theorem not_subset_image_of_ssubset {α : Type*} {s t : Set α}
    (ht : t.Finite) (h : s ⊂ t) (f : α → α) : ¬ t ⊆ f '' s := by
  intro hsub
  have hs := ht.subset h.le
  exact (Set.ncard_lt_ncard h ht).not_ge
    ((Set.ncard_le_ncard hsub (hs.image f)).trans (Set.ncard_image_le hs))

private theorem refine_witness {d : ℕ → ℕ} {H N : ℕ} {x y : ℝ} {a : ℤ}
    (hd : ∀ i, d i ≤ 1) (ha : (2 ^ H - 1) * x = a) (hy : y ∈ phaseTails d H N) :
    ∃ z ∈ phaseTails d (2 * H) N, z - x = y - x ∨ z - x = 2 ^ H * (y - x) := by
  obtain ⟨i, hi, ⟨k, hk⟩, n, rfl⟩ := hy
  by_cases he : 2 ∣ k
  · obtain ⟨j, hj⟩ := he
    exact ⟨_, ⟨i, hi, ⟨j, by rw [hk, hj]; ring⟩, n, rfl⟩, Or.inl rfl⟩
  · let p := ∑ j ∈ Finset.range H, d (i + j) * 2 ^ (H - 1 - j)
    have hp : 2 ^ H * binaryTail d i = (p : ℝ) + binaryTail d (i + H) :=
      two_pow_mul_binaryTail hd i H
    let m : ℤ := p + 2 ^ H * n - a
    refine ⟨binaryTail d (i + H) + m, ⟨i + H, by omega, ?_, m, rfl⟩, Or.inr ?_⟩
    · obtain ⟨j, hj⟩ : 2 ∣ k + 1 := by omega
      exact ⟨j, by rw [hk]; linear_combination H * hj⟩
    · dsimp [m]
      push_cast
      linear_combination ha - hp

/-- Refinement uses either the original index or the index one period later. In the
second case the signed error is multiplied by exactly `2 ^ H`, even at zero. -/
theorem bilateralPhaseRefinement_proof : bilateralPhaseRefinement := by
  intro d H N x hd ⟨a, ha⟩ hx e he
  have hD : 1 ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
  have hp : 0 < (2 : ℝ) ^ H := by positivity
  have het : e / 2 ^ H ≤ e := div_le_self he.le hD
  obtain ⟨⟨l, hl, hll, hlr⟩, ⟨r, hr, hrl, hrr⟩⟩ := hx (e / 2 ^ H) (div_pos he hp)
  obtain ⟨u, hu, hul⟩ := refine_witness hd ha hl
  obtain ⟨v, hv, hvr⟩ := refine_witness hd ha hr
  have h₁ : -e < (2 : ℝ) ^ H * (l - x) := by
    have := (div_lt_iff₀' hp).mp (show -e / 2 ^ H < l - x by rw [neg_div]; linarith)
    linarith
  have h₂ : (2 : ℝ) ^ H * (r - x) < e :=
    (lt_div_iff₀' hp).mp (by linarith)
  refine ⟨⟨u, hu, ?_, ?_⟩, ⟨v, hv, ?_, ?_⟩⟩
  · rcases hul with h | h <;> linarith
  · rcases hul with h | h <;> linarith [mul_neg_of_pos_of_neg hp (sub_neg.mpr hlr)]
  · rcases hvr with h | h <;> linarith [mul_pos hp (sub_pos.mpr hrl)]
  · rcases hvr with h | h <;> linarith

private theorem exists_aligned_run {d : ℕ → ℕ} {c H : ℕ}
    (hr : ∀ L, ∃ i, ∀ j < L, d (i + j) = c) (hH : 0 < H) (N L : ℕ) :
    ∃ i ≥ N, H ∣ i ∧ ∀ j < L, d (i + j) = c := by
  obtain ⟨i, hi, h⟩ := (frequently_forall_lt_of_forall_exists
    (P := fun j ↦ d j = c) hr (H + L)).forall_exists_of_atTop N
  let s := H - i % H
  have hs : s ≤ H := Nat.sub_le _ _
  have hdiv : H ∣ i + s := by
    refine ⟨i / H + 1, ?_⟩
    have := Nat.mod_add_div i H
    have := Nat.mod_lt i hH
    dsimp [s]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨i + s, by omega, hdiv, fun j hj ↦ by simpa [Nat.add_assoc] using h (s + j) (by omega)⟩

/-- Prime runs of both residues give a bilateral zero on every index grid, after any cutoff. -/
theorem bilateral_zero_phaseTails_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) {H : ℕ} (hH : 0 < H) (N : ℕ) :
    Bilateral (phaseTails Real.rokickiDigit H N) 0 := by
  intro e he
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow, ← one_div] at hL
  obtain ⟨l, hl, hd, h⟩ := exists_aligned_run
    (h₁.exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_one_iff) hH N L
  obtain ⟨r, hr, hd', h'⟩ := exists_aligned_run
    (h₀.exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_zero_iff) hH N L
  have h₁' := one_sub_one_div_two_pow_le_binaryTail Real.rokickiDigit_le_one h
  have h₀' := binaryTail_le_one_div_two_pow Real.rokickiDigit_le_one h'
  refine ⟨⟨_, ⟨l, hl, hd, (-1 : ℤ), rfl⟩, ?_, ?_⟩, ⟨_, ⟨r, hr, hd', (0 : ℤ), rfl⟩, ?_, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith [Real.binaryTail_rokickiDigit_lt_one l]
  · simpa using Real.binaryTail_rokickiDigit_pos r
  · push_cast; linarith

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.bilateralPhaseRefinement_proof
#print axioms RokickiConstant.CrossBase.not_subset_image_of_ssubset

#print axioms RokickiConstant.CrossBase.bilateral_zero_phaseTails_of_runs
