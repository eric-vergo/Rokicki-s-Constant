/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseDeepPredecessor
import research.CrossBaseTransientCoding
import research.CrossBaseBilateralCompression
import research.CrossBaseShiftedSlopes

/-! # Power-of-two slopes on a finite grid allowing one transient digit -/

namespace RokickiConstant.CrossBase

private def states (d : ℕ → ℕ) (k H : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ico 0 1 ∧ (∃ a : ℤ, (2 ^ H - 1) * (2 * x) = a) ∧ deepBilateral d k H x}

private theorem finite_states {d : ℕ → ℕ} {k H : ℕ} (hH : 0 < H) : (states d k H).Finite := by
  have hp : (1 : ℝ) < 2 ^ H := one_lt_pow₀ (by norm_num) hH.ne'
  let Q : ℤ := (2 ^ H - 1) * 2
  have hQ : 0 < (Q : ℝ) := by dsimp [Q]; push_cast; linarith
  refine ((Set.finite_Icc 0 Q).image (fun a : ℤ ↦ (a : ℝ) / Q)).subset ?_
  rintro x ⟨⟨hx₀, hx₁⟩, ⟨a, ha⟩, -⟩
  have he : (Q : ℝ) * x = a := by dsimp [Q]; push_cast; linarith only [ha]
  refine ⟨a, ⟨?_, ?_⟩, (div_eq_iff hQ.ne').mpr (by linarith only [he])⟩
  · exact_mod_cast (show (0 : ℝ) ≤ a by rw [← he]; positivity)
  · exact_mod_cast (show (a : ℝ) ≤ Q by rw [← he]; exact mul_le_of_le_one_right hQ.le hx₁.le)

private def step (b : ℕ) (c : ℝ) (s : ℤ) (v x : ℝ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ (∀ j, binaryTail w j ∈ Set.Ioo 0 1) ∧
    binaryTail w 0 = v ∧ IntCongr x (c + s * expansionTail b w 0)

private theorem step_functional {b : ℕ} {c v x x' : ℝ} {s : ℤ} (hb : 3 ≤ b)
    (hx : x ∈ Set.Ico 0 1) (hx' : x' ∈ Set.Ico 0 1)
    (h : step b c s v x) (h' : step b c s v x') : x = x' := by
  obtain ⟨w, hw, hi, he, m, hm⟩ := h
  obtain ⟨w', hw', hi', he', m', hm'⟩ := h'
  have hread := he.trans he'.symm
  have heq : expansionTail b w 0 = expansionTail b w' 0 := by
    rcases lt_trichotomy (expansionTail b w 0) (expansionTail b w' 0) with hl | hh | hr
    · exact False.elim ((binaryTail_lt_of_sparseTail_lt hb hw hw' (Or.inl hi) hl).ne hread)
    · exact hh
    · exact False.elim ((binaryTail_lt_of_sparseTail_lt hb hw' hw (Or.inl hi') hr).ne hread.symm)
  rw [heq] at hm
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hx₀', hx₁'⟩ := hx'
  have ha : m < m' + 1 := by exact_mod_cast (show (m : ℝ) < m' + 1 by linarith)
  have hb : m' < m + 1 := by exact_mod_cast (show (m' : ℝ) < m + 1 by linarith)
  have hmm : m = m' := by omega
  rw [hmm] at hm
  linarith

private theorem exists_step {d : ℕ → ℕ} {k H : ℕ} {r : ℚ} {s : ℤ} {c x : ℝ}
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1)
    (hk : 2 ≤ k) (hH : 0 < H) (hs : s ≠ 0) (hsmall : |(s : ℝ)| < (2 : ℝ) ^ k - 1)
    (hdiv : 2 * s ∣ (2 : ℤ) ^ k) (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hg : ∃ a : ℤ, (2 ^ H - 1) * c = a)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) (hx : x ∈ states d k H) :
    ∃ v ∈ states d k H, v ∈ Set.Ioo 0 1 ∧ step (2 ^ k) c s v x := by
  have hb : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨-, ⟨a, ha⟩, hdeep⟩ := hx
  obtain ⟨y, ⟨m, hm⟩, hy⟩ := exists_deep_sparse_predecessor hd hk hs hsmall hr hc hdeep
  obtain ⟨w, hw, he⟩ :=
    exists_sparseWord_of_mem_closure (by omega : 2 ≤ 2 ^ k) hd (hy 0).mem_closure
  rw [← he] at hy
  have hwin := binaryTail_mem_Ioo_of_bilateral_sparseTail_image hb hd hw (hy 0)
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨u, hu⟩ := hg
  have ht' : (2 : ℝ) ^ k = 2 * s * t := by exact_mod_cast ht
  have hbase : (2 ^ H - 1) * ((2 : ℝ) ^ k * y) = (t * (a - 2 * u - 2 * (2 ^ H - 1) * m) : ℤ) := by
    push_cast
    rw [ht']
    linear_combination (t : ℝ) * (ha - 2 * hu - 2 * ((2 : ℝ) ^ H - 1) * hm)
  obtain ⟨z, hz⟩ := grid_mul_period hbase k
  have hz' : (((2 ^ k : ℕ) : ℝ) ^ H - 1) *
      (((2 ^ k : ℕ) : ℝ) ^ 1 * expansionTail (2 ^ k) w 0) = z := by
    push_cast
    rw [pow_one, ← pow_mul, Nat.mul_comm k H, he]
    exact hz
  obtain ⟨-, q, hq⟩ := sparsePreperiodGrid_proof _ H 1 hb hH w hw ⟨z, hz'⟩
  refine ⟨_, ⟨⟨(hwin 0).1.le, (hwin 0).2⟩, ⟨q, by simpa using hq⟩, ?_⟩,
    hwin 0, w, hw, hwin, rfl, m, by rwa [he]⟩
  intro j
  apply (bilateral_binaryTail_image_of_sparseTail_image hb hd hw hi _ (hy j)).mono
  rintro _ ⟨n, ⟨hn, hdiv⟩, rfl⟩
  exact ⟨n, hn, hdiv, 0, by simp⟩

private theorem no_signed_rational {d : ℕ → ℕ} {k : ℕ} (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0) (h₁ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 1)
    (hk : 2 ≤ k) (r : ℚ) {s : ℤ} (hs : s ≠ 0) (hsmall : |(s : ℝ)| < (2 : ℝ) ^ k - 1)
    (hdiv : 2 * s ∣ (2 : ℤ) ^ k) : binaryTail d 0 ≠ r + s * expansionTail (2 ^ k) d 0 := by
  classical
  intro hr
  obtain ⟨H, hH, c, hg, hc⟩ := rationalPhase_proof r
  let U := states d k H ∩ Set.Ioo 0 1
  have hzero : (0 : ℝ) ∈ states d k H :=
    ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
      fun j ↦ bilateral_zero_of_digit_runs hd h₀ h₁ (Nat.mul_pos (pow_pos (by omega) j) hH) _⟩
  have hproper : U ⊂ states d k H := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, by
    intro he
    have : (0 : ℝ) ∈ U := he ▸ hzero
    exact lt_irrefl _ this.2.1⟩
  let b := 2 ^ k
  let f (v : ℝ) : ℝ := if h : ∃ x ∈ states d k H, step b c s v x then h.choose else 0
  apply not_subset_image_of_ssubset (finite_states hH) hproper f
  intro x hx
  obtain ⟨v, hv, hin, hstep⟩ := exists_step hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
    hk hH hs hsmall hdiv hr hg hc hx
  refine ⟨v, ⟨hv, hin⟩, ?_⟩
  have hex : ∃ x ∈ states d k H, step b c s v x := ⟨x, hx, hstep⟩
  dsimp only [f]
  simp only [hex, ↓reduceDIte]
  have hb : 3 ≤ b := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    dsimp [b]; omega
  exact step_functional hb hex.choose_spec.1.1 hx.1 hex.choose_spec.2 hstep

/-- Every exponent below `k - 1` supplies both signs without a phase restriction. -/
theorem irrational_power_slope_of_lt {d : ℕ → ℕ} {k u : ℕ} (hk : 2 ≤ k) (hu : u < k - 1)
    (hd : ∀ j, d j ≤ 1) (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0)
    (h₁ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 1) :
    Irrational (binaryTail d 0 + (2 : ℝ) ^ u * expansionTail (2 ^ k) d 0) ∧
    Irrational (binaryTail d 0 - (2 : ℝ) ^ u * expansionTail (2 ^ k) d 0) := by
  have he : k = u + 1 + (k - (u + 1)) := by omega
  have hf : (2 : ℤ) ^ k = 2 * 2 ^ u * 2 ^ (k - (u + 1)) := by
    conv_lhs => rw [he, pow_add, pow_succ]
    ring
  have hsmall : (2 : ℝ) ^ u < (2 : ℝ) ^ k - 1 := by
    have hlt : 2 ^ (u + 1) < (2 : ℝ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hlt
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := u)]
  constructor
  · rintro ⟨r, hr⟩
    apply no_signed_rational hd h₀ h₁ hk r (s := -(2 ^ u)) (neg_ne_zero.mpr (by positivity))
    · simpa using hsmall
    · exact ⟨-(2 ^ (k - (u + 1))), by rw [hf]; ring⟩
    · push_cast; linarith
  · rintro ⟨r, hr⟩
    apply no_signed_rational hd h₀ h₁ hk r (s := 2 ^ u) (by positivity)
    · simpa using hsmall
    · exact ⟨2 ^ (k - (u + 1)), hf⟩
    · push_cast; linarith

/-- All signed powers of two are covered at every power-of-two sparse base. -/
theorem powerSlopeIrrationality_proof : powerSlopeIrrationality := by
  apply powerSlopeIrrationality_of_residues
  intro k hk r hr d hd h₀ h₁
  simpa using irrational_power_slope_of_lt hk hr hd h₀ h₁

/-- Arbitrarily long runs of each prime residue modulo four suffice, for every integer
exponent of the signed power-of-two slope. -/
theorem primePowerSlopeIrrationality_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) {k : ℕ} (hk : 2 ≤ k) (v : ℤ) :
    Irrational (Real.rokickiConstant + (2 : ℝ) ^ v * Real.rokickiConstantBase (2 ^ k)) ∧
      Irrational (Real.rokickiConstant - (2 : ℝ) ^ v * Real.rokickiConstantBase (2 ^ k)) := by
  have h := powerSlopeIrrationality_proof Real.rokickiDigit k hk Real.rokickiDigit_le_one
    (h₀.exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    (h₁.exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_one_iff) v
  simpa only [binaryTail_zero, expansionTail_zero, Real.rokickiConstant, Real.rokickiConstantBase]
    using h

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.irrational_power_slope_of_lt

#print axioms RokickiConstant.CrossBase.powerSlopeIrrationality_proof
