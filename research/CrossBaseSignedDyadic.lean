/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseMeanShifts

/-! # Every nonzero signed dyadic coefficient -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

/-- For every binary sequence with positive limiting digit mean and arbitrarily long
zero runs, every nonzero dyadic rational slope gives an irrational combination. -/
def signedDyadicIrrationalityOfMean : Prop :=
  ∀ (d : ℕ → ℕ) (k m : ℕ) (v : ℤ), 2 ≤ k → 0 < m → (∀ j, d j ≤ 1) →
  (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) → ∀ δ : ℝ, 0 < δ →
  Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d j : ℝ)) / N) atTop (𝓝 δ) →
  Irrational (binaryTail d 0 + m * (2 : ℝ) ^ v * expansionTail (2 ^ k) d 0) ∧
    Irrational (binaryTail d 0 - m * (2 : ℝ) ^ v * expansionTail (2 ^ k) d 0)

/-- Splitting the exponent into its residue modulo `k - 1` and a multiple of that
integer reduces every dyadic slope to the sparse-grid criterion. -/
theorem signedDyadicIrrationalityOfMean_proof : signedDyadicIrrationalityOfMean := by
  intro d k m v hk hm hd h₀ δ hδ hmean
  obtain ⟨e, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  let a : ℤ := (k - 1 : ℕ)
  let V : ℤ := v + e
  let u := (V % a).toNat
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (by omega : 0 < k - 1)
  have hu : (u : ℤ) = V % a := Int.toNat_of_nonneg (Int.emod_nonneg _ ha.ne')
  have hu' : u < k - 1 := by
    have : (u : ℤ) < (↑(k - 1) : ℤ) := hu ▸ Int.emod_lt_of_pos V ha
    exact_mod_cast this
  let t := a * (V / a)
  have ht : (↑(k - 1) : ℤ) ∣ t := ⟨V / a, rfl⟩
  have hV : V = t + (u : ℤ) := by dsimp [t]; rw [hu, add_comm, Int.emod_add_mul_ediv]
  have hh := signedSlope_of_meanFixed (m := m * 2 ^ u) hk
    (fun f hf hrun hlim ↦ residualSlopeIrrationality_of_cycleGrowth
      cycleGrowthObstruction_proof hk hodd (by omega : u < k) hf hrun hδ hlim) hd h₀ hmean ht
  have hpow : (2 : ℝ) ^ v * 2 ^ e = 2 ^ t * 2 ^ u := by
    simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, V]
      using congrArg (fun i : ℤ ↦ (2 : ℝ) ^ i) hV
  have he : ((2 ^ e * m : ℕ) : ℝ) * 2 ^ v * expansionTail (2 ^ k) d 0 =
      (2 : ℝ) ^ t * ((m * 2 ^ u : ℕ) * expansionTail (2 ^ k) d 0) := by
    push_cast
    linear_combination (m : ℝ) * expansionTail (2 ^ k) d 0 * hpow
  rwa [he]

/-- The original integer-form target follows from the two prime-digit inputs:
zero runs of every length and positive limiting mean. -/
theorem signedDyadicIrrationality_of_mean {δ : ℝ} (hδ : 0 < δ)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (rokickiDigit j : ℝ)) / N)
      atTop (𝓝 δ)) (h₀ : ∀ L, ∃ n, ∀ j < L, rokickiDigit (n + j) = 0) :
    signedDyadicIrrationality := by
  intro k u v m hk hm
  obtain ⟨hp, hn⟩ := signedDyadicIrrationalityOfMean_proof rokickiDigit k m
    ((v : ℤ) - u) hk hm rokickiDigit_le_one h₀ δ hδ hmean
  rw [binaryTail_zero, expansionTail_zero] at hp hn
  have hpos : (2 ^ u : ℕ) ≠ 0 := by positivity
  have hp' := hp.natCast_mul hpos
  have hn' := hn.natCast_mul hpos
  push_cast at hp' hn'
  have hpow : (2 : ℝ) ^ u * 2 ^ ((v : ℤ) - u) = 2 ^ v := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    field_simp
  have he (y : ℝ) : 2 ^ u * (m * (2 : ℝ) ^ ((v : ℤ) - u) * y) = m * 2 ^ v * y := by
    linear_combination (m : ℝ) * y * hpow
  rw [mul_add, he] at hp'
  rw [mul_sub, he] at hn'
  simpa [rokickiConstant, rokickiConstantBase] using And.intro hp' hn'

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.signedDyadicIrrationalityOfMean_proof
#print axioms RokickiConstant.CrossBase.signedDyadicIrrationality_of_mean
