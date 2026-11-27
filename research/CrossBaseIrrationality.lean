/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateralPredecessor
import research.CrossBaseBilateralCompression
import research.CrossBaseSparseCoding
import research.CrossBaseIrrationalityTargets

/-! # Irrationality of the sum and difference of the binary and base-four prime values -/

open Real

namespace RokickiConstant.CrossBase

private def states (d : ℕ → ℕ) (H : ℕ) : Set ℝ := {x | x ∈ Set.Ico 0 1 ∧
  (∃ a : ℤ, (2 ^ H - 1) * x = a) ∧ Bilateral (phaseTails d H H) x}

private theorem finite_states {d : ℕ → ℕ} {H : ℕ} (hH : 0 < H) : (states d H).Finite := by
  have hp : (1 : ℝ) < 2 ^ H := one_lt_pow₀ (by norm_num) hH.ne'
  refine ((Set.finite_Icc (0 : ℤ) (2 ^ H)).image (fun a : ℤ ↦ (a : ℝ) / (2 ^ H - 1))).subset ?_
  rintro x ⟨⟨hx₀, hx₁⟩, ⟨a, ha⟩, -⟩
  refine ⟨a, ⟨?_, ?_⟩, (div_eq_iff (by linarith)).mpr (by linarith)⟩
  · exact_mod_cast (show (0 : ℝ) ≤ a by rw [← ha]; positivity)
  · exact_mod_cast (show (a : ℝ) ≤ 2 ^ H by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hx₁)])

private def step (b H : ℕ) (c : ℝ) (s : ℤ) (v x : ℝ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Function.Periodic w H ∧ binaryTail w 0 = v ∧
    IntCongr x (c + s * expansionTail b w 0)

private theorem step_functional {b H : ℕ} {c v x x' : ℝ} {s : ℤ} (hb : 3 ≤ b) (hH : 0 < H)
    (hv : v ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ico 0 1) (hx' : x' ∈ Set.Ico 0 1)
    (h : step b H c s v x) (h' : step b H c s v x') : x = x' := by
  obtain ⟨w, hw, hp, he, m, hm⟩ := h
  obtain ⟨w', hw', -, he', m', hm'⟩ := h'
  have heq := sparseTail_eq_of_binaryTail_eq_of_periodic hb hH hw hw' hp
    (he ▸ hv) (he.trans he'.symm)
  rw [heq] at hm
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hx₀', hx₁'⟩ := hx'
  have ha : m < m' + 1 := by exact_mod_cast (show (m : ℝ) < m' + 1 by linarith)
  have hb : m' < m + 1 := by exact_mod_cast (show (m' : ℝ) < m + 1 by linarith)
  have hmm : m = m' := by omega
  rw [hmm] at hm
  linarith

private theorem exists_step {d : ℕ → ℕ} {k : ℕ} {r : ℚ} {s : ℤ} {H : ℕ} {c x : ℝ}
    (hdig : ∀ j, d j ≤ 1) (hint : ∀ n, binaryTail d n ∈ Set.Ioo 0 1) (hk : 2 ≤ k)
    (hH : 0 < H) (hs : s = 1 ∨ s = -1) (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hg : ∃ a : ℤ, (2 ^ H - 1) * c = a)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) (hx : x ∈ states d H) :
    ∃ v ∈ states d H, v ∈ Set.Ioo 0 1 ∧ step (2 ^ k) H c s v x := by
  have hb : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨-, ⟨a, ha⟩, hx'⟩ := hx
  obtain ⟨y, -, ⟨m, hm⟩, hy⟩ :=
    exists_bilateral_sparse_predecessor_of_digits hdig hk hs hr hc ⟨a, ha⟩ hx'
  obtain ⟨u, hu⟩ := hg
  have h₁ : (2 ^ H - 1) * ((s : ℝ) * y) = (a : ℝ) - u - (2 ^ H - 1) * m := by
    linear_combination ha - hu - ((2 : ℝ) ^ H - 1) * hm
  have hgrid : (2 ^ H - 1) * y = (s * (a - u - (2 ^ H - 1) * m) : ℤ) := by
    rcases hs with rfl | rfl <;> push_cast at * <;> linarith
  obtain ⟨z, hz⟩ := grid_mul_period hgrid k
  have hz' : (((2 ^ k : ℕ) : ℝ) ^ H - 1) * y = z := by
    push_cast
    rw [← pow_mul, Nat.mul_comm k H]
    exact hz
  obtain ⟨w, hw, hp, he, q, hq⟩ := exists_periodic_sparseWord_of_grid hb hH hdig hy.mem_closure hz'
  rw [← he] at hy
  have hbil := bilateral_binaryTail_image_of_sparseTail_image hb hdig hw hint _ hy
  obtain ⟨⟨_, ⟨l, -, rfl⟩, -, hl⟩, ⟨_, ⟨u, -, rfl⟩, hu, -⟩⟩ := hbil 1 one_pos
  have hwin : binaryTail w 0 ∈ Set.Ioo 0 1 := ⟨(hint l).1.trans hl, hu.trans (hint u).2⟩
  refine ⟨_, ⟨⟨hwin.1.le, hwin.2⟩, ⟨q, by exact_mod_cast hq⟩, hbil.mono ?_⟩,
    hwin, w, hw, hp, rfl, m, by rwa [he]⟩
  rintro _ ⟨n, ⟨hn, hdiv⟩, rfl⟩
  exact ⟨n, hn, hdiv, 0, by simp⟩

private theorem no_signed_rational {d : ℕ → ℕ} {k : ℕ} (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0) (h₁ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 1)
    (hk : 2 ≤ k) (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    binaryTail d 0 ≠ r + s * expansionTail (2 ^ k) d 0 := by
  classical
  intro hr
  obtain ⟨H, hH, c, hg, hc⟩ := rationalPhase_proof r
  let U := states d H ∩ Set.Ioo 0 1
  have hzero : (0 : ℝ) ∈ states d H :=
    ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩, bilateral_zero_of_digit_runs hd h₀ h₁ hH H⟩
  have hproper : U ⊂ states d H := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, by
    intro he
    have : (0 : ℝ) ∈ U := he ▸ hzero
    exact lt_irrefl _ this.2.1⟩
  let b := 2 ^ k
  let f (v : ℝ) : ℝ := if h : ∃ x ∈ states d H, step b H c s v x then h.choose else 0
  apply not_subset_image_of_ssubset (finite_states hH) hproper f
  intro x hx
  obtain ⟨v, hv, hin, hstep⟩ :=
    exists_step hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁) hk hH hs hr hg hc hx
  refine ⟨v, ⟨hv, hin⟩, ?_⟩
  have hex : ∃ x ∈ states d H, step b H c s v x := ⟨x, hx, hstep⟩
  dsimp only [f]
  simp only [hex, ↓reduceDIte]
  have hb : 3 ≤ b := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    dsimp [b]; omega
  exact step_functional hb hH hin hex.choose_spec.1.1 hx.1 hex.choose_spec.2 hstep

/-- Every binary word with arbitrarily long zero and one runs has irrational signed
unit-slope combinations of its base-two and base-`2 ^ k` readings, for every `k ≥ 2`. -/
theorem unitSlopeIrrationality_proof : unitSlopeIrrationality := by
  intro d k hk hd h₀ h₁
  constructor
  · rintro ⟨r, hr⟩
    apply no_signed_rational hd h₀ h₁ hk r (s := -1) (Or.inr rfl)
    push_cast
    linarith
  · rintro ⟨r, hr⟩
    apply no_signed_rational hd h₀ h₁ hk r (s := 1) (Or.inl rfl)
    push_cast
    linarith

/-- Arbitrarily long prime runs of the two odd residues modulo four suffice for
irrationality of the sum and difference at every power-of-two base above two. -/
theorem unitSlopeIrrationality_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) {k : ℕ} (hk : 2 ≤ k) :
    Irrational (rokickiConstant + rokickiConstantBase (2 ^ k)) ∧
      Irrational (rokickiConstant - rokickiConstantBase (2 ^ k)) := by
  have h := unitSlopeIrrationality_proof rokickiDigit k hk rokickiDigit_le_one
    (h₀.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_zero_iff)
    (h₁.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_one_iff)
  simpa only [binaryTail_zero, expansionTail_zero, rokickiConstant, rokickiConstantBase] using h

/-- The first power-of-two sparse base gives both signed irrationality statements. -/
theorem binaryBaseFourIrrationality_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : binaryBaseFourIrrationality :=
  unitSlopeIrrationality_of_runs h₀ h₁ (k := 2) (by decide)

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.binaryBaseFourIrrationality_of_runs

#print axioms RokickiConstant.CrossBase.unitSlopeIrrationality_proof
