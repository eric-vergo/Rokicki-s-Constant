/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateral
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.Decoding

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

/-- Integer grid membership persists after every whole multiple of the period. -/
theorem grid_mul_period {H : ℕ} {x : ℝ} {a : ℤ} (ha : (2 ^ H - 1) * x = a) (j : ℕ) :
    ∃ z : ℤ, (2 ^ (H * j) - 1) * x = z := by
  obtain ⟨m, hm⟩ := pow_one_sub_dvd_pow_mul_sub_one (2 : ℤ) H j
  have hm' : (2 : ℝ) ^ (H * j) - 1 = (2 ^ H - 1) * m := by exact_mod_cast hm
  exact ⟨m * a, by push_cast; rw [hm', ← ha]; ring⟩

private theorem refine_witness {d : ℕ → ℕ} {H N k : ℕ} {x y : ℝ} {a : ℤ}
    (hk : 0 < k) (hd : ∀ i, d i ≤ 1) (ha : (2 ^ H - 1) * x = a)
    (hy : y ∈ phaseTails d H N) :
    ∃ z ∈ phaseTails d (k * H) N, ∃ D ∈ Set.Ioc (0 : ℝ) (2 ^ (H * k)), z - x = D * (y - x) := by
  obtain ⟨i, hi, ⟨j, hj⟩, n, rfl⟩ := hy
  let t := k - j % k
  let L := H * t
  have hmul : k ∣ j + t := by
    refine ⟨j / k + 1, ?_⟩
    have := Nat.mod_add_div j k
    have := Nat.mod_lt j hk
    dsimp [t]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdiv : k * H ∣ i + L := by
    obtain ⟨q, hq⟩ := hmul
    exact ⟨q, by dsimp [L]; rw [hj, ← Nat.mul_add, hq]; ring⟩
  obtain ⟨b, hb⟩ := grid_mul_period ha t
  let p := ∑ j ∈ Finset.range L, d (i + j) * 2 ^ (L - 1 - j)
  have hp : 2 ^ L * binaryTail d i = (p : ℝ) + binaryTail d (i + L) :=
    two_pow_mul_binaryTail hd i L
  let m : ℤ := p + 2 ^ L * n - b
  refine ⟨binaryTail d (i + L) + m, ⟨i + L, by omega, hdiv, m, rfl⟩, 2 ^ L,
    ⟨by positivity, pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left H (Nat.sub_le _ _))⟩, ?_⟩
  change (2 ^ L - 1) * x = b at hb
  dsimp [m]
  push_cast
  linear_combination hb - hp

/-- Refinement to a multiple of the index period preserves both sides, even at zero. -/
theorem bilateral_phase_refinement {d : ℕ → ℕ} {H N k : ℕ} {x : ℝ}
    (hk : 0 < k) (hd : ∀ i, d i ≤ 1) (hgrid : ∃ a : ℤ, (2 ^ H - 1) * x = a)
    (hx : Bilateral (phaseTails d H N) x) : Bilateral (phaseTails d (k * H) N) x := by
  intro e he
  obtain ⟨a, ha⟩ := hgrid
  let B : ℝ := 2 ^ (H * k)
  have hp : 0 < B := by dsimp [B]; positivity
  obtain ⟨⟨l, hl, hll, hlr⟩, ⟨r, hr, hrl, hrr⟩⟩ := hx (e / B) (div_pos he hp)
  obtain ⟨u, hu, D, ⟨hD, hDB⟩, hul⟩ := refine_witness hk hd ha hl
  obtain ⟨v, hv, E, ⟨hE, hEB⟩, hvr⟩ := refine_witness hk hd ha hr
  change D ≤ B at hDB
  change E ≤ B at hEB
  have h₁ : -e < B * (l - x) :=
    (div_lt_iff₀' hp).mp (by rw [neg_div]; linarith)
  have h₂ : B * (r - x) < e := (lt_div_iff₀' hp).mp (by linarith)
  exact ⟨⟨u, hu, by linarith [mul_le_mul_of_nonpos_right hDB (sub_nonpos.mpr hlr.le)],
    by linarith [mul_neg_of_pos_of_neg hD (sub_neg.mpr hlr)]⟩,
    ⟨v, hv, by linarith [mul_pos hE (sub_pos.mpr hrl)],
    by linarith [mul_le_mul_of_nonneg_right hEB (sub_nonneg.mpr hrl.le)]⟩⟩

/-- Doubling the index modulus preserves each bilateral period-grid point. -/
theorem bilateralPhaseRefinement_proof : bilateralPhaseRefinement :=
  fun _ _ _ _ hd hx hb ↦ bilateral_phase_refinement (by decide) hd hx hb

/-- Long constant runs can start on any prescribed grid of multiples after any cutoff. -/
theorem exists_aligned_run {d : ℕ → ℕ} {c H : ℕ}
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

/-- Both digits occur after every cutoff if each has arbitrarily long runs. -/
theorem binaryTail_mem_Ioo_of_runs {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ L, ∃ i, ∀ j < L, d (i + j) = 0) (h₁ : ∀ L, ∃ i, ∀ j < L, d (i + j) = 1)
    (n : ℕ) : binaryTail d n ∈ Set.Ioo 0 1 := by
  have occ {c : ℕ} (hc : ∀ L, ∃ i, ∀ j < L, d (i + j) = c) (N : ℕ) :
      ∃ k ≥ N, d k = c := by
    obtain ⟨i, hi, -, h⟩ := exists_aligned_run hc (H := 1) one_pos N 1
    exact ⟨i, hi, by simpa using h 0 one_pos⟩
  constructor
  · apply binaryTail_pos hd _ n
    intro N
    obtain ⟨i, hi, h⟩ := occ h₁ N
    exact ⟨i, hi, by omega⟩
  · apply binaryTail_lt_one hd _ n
    intro N
    obtain ⟨i, hi, h⟩ := occ h₀ N
    exact ⟨i, hi, by omega⟩

/-- Runs of both digits give a bilateral zero at positive multiples of every period. -/
theorem bilateral_zero_of_digit_runs {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ L, ∃ i, ∀ j < L, d (i + j) = 0) (h₁ : ∀ L, ∃ i, ∀ j < L, d (i + j) = 1)
    {H : ℕ} (hH : 0 < H) (N : ℕ) : Bilateral (phaseTails d H N) 0 := by
  intro e he
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow, ← one_div] at hL
  obtain ⟨l, hl, hlH, h⟩ := exists_aligned_run h₁ hH N L
  obtain ⟨r, hr, hrH, h'⟩ := exists_aligned_run h₀ hH N L
  have h₁' := one_sub_one_div_two_pow_le_binaryTail hd h
  have h₀' := binaryTail_le_one_div_two_pow hd h'
  have hint := binaryTail_mem_Ioo_of_runs hd h₀ h₁
  refine ⟨⟨_, ⟨l, hl, hlH, (-1 : ℤ), rfl⟩, ?_, ?_⟩, ⟨_, ⟨r, hr, hrH, (0 : ℤ), rfl⟩, ?_, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith [(hint l).2]
  · simpa using (hint r).1
  · push_cast; linarith

/-- Prime runs of both residues give a bilateral zero on every index grid, after any cutoff. -/
theorem bilateral_zero_phaseTails_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) {H : ℕ} (hH : 0 < H) (N : ℕ) :
    Bilateral (phaseTails Real.rokickiDigit H N) 0 :=
  bilateral_zero_of_digit_runs Real.rokickiDigit_le_one
    (h₀.exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    (h₁.exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_one_iff) hH N

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.bilateralPhaseRefinement_proof
#print axioms RokickiConstant.CrossBase.not_subset_image_of_ssubset

#print axioms RokickiConstant.CrossBase.bilateral_zero_phaseTails_of_runs
