/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseWideCycle

/-! # Irrational combinations with odd integer multipliers -/

open Filter Topology

namespace RokickiConstant.CrossBase

/-- Positive density and arbitrarily long zero runs exclude every signed
odd integer slope between the binary and sparse readings of the word. -/
def oddSlopeIrrationality : Prop := ∀ (d : ℕ → ℕ) (k m : ℕ), 2 ≤ k → Odd m →
  (∀ j, d j ≤ 1) → (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) →
  ∀ δ : ℝ, 0 < δ →
  Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d j : ℝ)) / N) atTop (𝓝 δ) →
  Irrational (binaryTail d 0 + m * expansionTail (2 ^ k) d 0) ∧
    Irrational (binaryTail d 0 - m * expansionTail (2 ^ k) d 0)

/-- Extend a rational intercept phase so that an arbitrary odd multiplier divides its grid. -/
theorem rationalPhase_of_odd (r : ℚ) {m : ℕ} (hm : Odd m) : ∃ H > 0, ∃ c : ℝ,
    m ∣ 2 ^ H - 1 ∧ (∃ a : ℤ, (2 ^ H - 1) * c = a) ∧
    ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c := by
  obtain ⟨P, hP, c, ⟨a, ha⟩, hc⟩ := rationalPhase_proof r
  have htm := Nat.totient_pos.mpr (show 0 < m by obtain ⟨u, hu⟩ := hm; omega)
  have hm' : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hd : m ∣ 2 ^ m.totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp (Nat.ModEq.pow_totient hm').symm
  refine ⟨P * m.totient, Nat.mul_pos hP htm, c, ?_, grid_mul_period ha _, fun i hi hle ↦ ?_⟩
  · rw [Nat.mul_comm P]
    exact hd.trans (two_pow_sub_one_dvd_mul_period _ _)
  · exact hc i ((dvd_mul_right _ _).trans hi) ((Nat.le_mul_of_pos_right _ htm).trans hle)

/-- The finite-state cycle and the growth obstruction together rule out signed odd slopes. -/
theorem oddSlopeIrrationality_of_cycleGrowth (growth : cycleGrowthObstruction) :
    oddSlopeIrrationality := by
  intro d k m hk hm hd h₀ δ hδ hmean
  have hm' : 0 < m := by obtain ⟨u, hu⟩ := hm; omega
  have hint := interior_of_zero_runs_and_mean hd hδ h₀ hmean
  have no (r : ℚ) (s : ℤ) (hs : s = m ∨ s = -(m : ℤ))
      (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) : False := by
    obtain ⟨H, hH, c, hM, hg, hc⟩ := rationalPhase_of_odd r hm
    obtain ⟨p, hp, ⟨cycle⟩⟩ := Wide.exists_signedPrefixCycle hd hint h₀ hk hH hm' hs hM hg hc hr
    have hs' : s ≠ 0 := hs.elim (fun h ↦ by omega) (fun h ↦ by omega)
    exact growth hd hk hH hp hs' hδ h₀ hmean hc hr cycle
  constructor
  · rintro ⟨r, hr⟩
    apply no r (-m) (.inr rfl)
    push_cast
    linarith
  · rintro ⟨r, hr⟩
    apply no r m (.inl rfl)
    push_cast
    linarith

/-- Both signed combinations are irrational for every odd coefficient. -/
theorem oddSlopeIrrationality_proof : oddSlopeIrrationality :=
  oddSlopeIrrationality_of_cycleGrowth cycleGrowthObstruction_proof

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.oddSlopeIrrationality_proof
