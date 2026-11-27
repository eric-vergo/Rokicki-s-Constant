/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRationalCluster

/-! # Residue constraints from starts of periodic blocks -/

open Filter Topology

namespace RokickiConstant.CrossBase

/-- Arbitrarily long and late copies of the template begin at phase `s`,
with a preceding digit different from the digit that would extend the template leftward. -/
def recurrentPeriodicStart (d w : ℕ → ℕ) (P k s : ℕ) : Prop :=
  ∀ L N : ℕ, ∃ m : ℕ, N < m ∧ m % k = s ∧ d (m - 1) ≠ w (P - 1) ∧
    ∀ j < L, d (m + j) = w j

private theorem periodic_grid_last {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1) {p : ℕ}
    (hp : Function.Periodic w (p + 1)) :
    ∃ U : ℤ, ((2 : ℝ) ^ (p + 1) - 1) * binaryTail w 0 = 2 * U + w p := by
  have hper : binaryTail w (p + 1) = binaryTail w 0 := by
    unfold binaryTail
    refine tsum_congr fun j ↦ ?_
    rw [Nat.zero_add, Nat.add_comm (p + 1) j, hp j]
  have hpre := two_pow_mul_binaryTail hw 0 p
  have hlast := binaryTail_succ hw p
  rw [hper] at hlast
  refine ⟨(∑ j ∈ Finset.range p, w (0 + j) * 2 ^ (p - 1 - j) : ℕ), ?_⟩
  push_cast at hpre ⊢
  rw [pow_succ]
  simp only [zero_add] at hpre ⊢
  linear_combination 2 * hpre - hlast

private theorem binaryTail_dist_of_prefix {d w : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (hw : ∀ j, w j ≤ 1) {m L : ℕ} (hcopy : ∀ j < L, d (m + j) = w j) :
    |binaryTail d m - binaryTail w 0| ≤ 1 / 2 ^ L := by
  have hx := two_pow_mul_binaryTail hd m L
  have hy := two_pow_mul_binaryTail hw 0 L
  have hsum : (∑ j ∈ Finset.range L, d (m + j) * 2 ^ (L - 1 - j) : ℕ) =
      ∑ j ∈ Finset.range L, w (0 + j) * 2 ^ (L - 1 - j) := by
    exact Finset.sum_congr rfl fun j hj ↦ by rw [zero_add, hcopy j (Finset.mem_range.mp hj)]
  rw [hsum] at hx
  have hpow : (0 : ℝ) < 2 ^ L := by positivity
  rw [le_div_iff₀ hpow, ← abs_of_pos hpow, ← abs_mul, abs_le]
  have hdiff : (binaryTail d m - binaryTail w 0) * 2 ^ L =
      binaryTail d (m + L) - binaryTail w (0 + L) := by
    linear_combination hx - hy
  rw [hdiff]
  have h₁ := binaryTail_mem_Icc hd (m + L)
  have h₂ := binaryTail_mem_Icc hw (0 + L)
  exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- The phase of a genuine periodic start is fixed by the dyadic exponents
of the signed affine relation. The sparse reading can come from a second word. -/
theorem periodicStartResidueLaw {d e w : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) (hw : ∀ j, w j ≤ 1) {P k s u v : ℕ} (hP : 0 < P)
    (hp : Function.Periodic w P) (hk : 2 ≤ k) (hs : recurrentPeriodicStart d w P k s)
    {B C : ℤ} (hB : Odd B) (hC : Odd C) {r : ℚ}
    (hr : (2 : ℝ) ^ u * B * binaryTail d 0 = r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) e 0) :
    (s + v) % k = u % k := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  obtain ⟨U, hU⟩ := periodic_grid_last hw hp
  obtain ⟨m₀, _, hs₀, _, _⟩ := hs 0 0
  have hslt : s < k := hs₀ ▸ Nat.mod_lt _ (by omega)
  let t := if s = 0 then k - 1 else s - 1
  have htlt : t < k := by dsimp [t]; split <;> omega
  have ht : (t + 1) % k = s := by
    by_cases h : s = 0
    · simp [t, h, show k - 1 + 1 = k by omega]
    · simp [t, h, show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt hslt]
  choose m hm hmphase hne hcopy using fun L ↦ hs L (k * L + 1)
  let i (L : ℕ) := (m L - 1) / k
  have hi (L : ℕ) : k * i L + t = m L - 1 := by
    have hm' : m L - 1 + 1 = m L := by have := hm L; omega
    have hcancel : (m L - 1) % k = t % k :=
      Nat.ModEq.add_right_cancel' 1 (by simpa only [Nat.ModEq, hm'] using (hmphase L).trans ht.symm)
    rw [Nat.mod_eq_of_lt htlt] at hcancel
    simpa [i, ← hcancel, add_comm] using (Nat.mod_add_div (m L - 1) k)
  have hiTop : Tendsto i atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro L
    have hh := hm L
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by simpa [mul_comm] using
      (show k * L ≤ m L - 1 by omega))
  let c : ℕ := 1 - w p
  have hbits : w p + c = 1 := by have := hw p; dsimp [c]; omega
  have hc (L : ℕ) : d (m L - 1) = c := by
    have h₁ := hd (m L - 1)
    have h₂ : d (m L - 1) ≠ w p := by simpa using hne L
    omega
  let x : ℝ := (c + binaryTail w 0) / 2
  have hzero : Tendsto (fun L ↦ binaryTail d (m L) - binaryTail w 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun L ↦ binaryTail_dist_of_prefix hd hw (hcopy L))
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))
  have hlim : Tendsto (fun L ↦ binaryTail d (m L)) atTop (𝓝 (binaryTail w 0)) := by
    simpa using hzero.add_const (binaryTail w 0)
  have hacc : MapClusterPt x atTop (fun n ↦ binaryTail d (k * n + t)) := by
    apply MapClusterPt.of_comp hiTop
    apply Tendsto.mapClusterPt
    convert (hlim.const_add (c : ℝ)).div_const 2 using 1
    ext L
    simp only [Function.comp_apply, hi L]
    have hlast := binaryTail_succ hd (m L - 1)
    rw [show m L - 1 + 1 = m L by have := hm L; omega, hc L] at hlast
    linarith
  let D : ℤ := 2 ^ (p + 1) - 1
  let A : ℤ := D * c + (2 * U + w p)
  have hD : Odd D := ⟨(2 : ℤ) ^ p - 1, by dsimp [D]; rw [pow_succ]; ring⟩
  have hA : Odd A := by
    obtain ⟨V, hV⟩ := hD
    refine ⟨V * c + U, ?_⟩
    have hcast : (w p : ℤ) + c = 1 := by exact_mod_cast hbits
    dsimp [A]
    linear_combination (c : ℤ) * hV + hcast
  have hx : ((2 : ℝ) ^ (1 : ℕ) * D) * x = A := by
    have hDr : (D : ℝ) = 2 ^ (p + 1) - 1 := by simp [D]
    dsimp [A, x]
    push_cast
    rw [pow_one]
    linear_combination hU + binaryTail w 0 * hDr
  have hh := dyadic_exponent_of_rational_tail_cluster hd he hk hB hC hr hD hA hx (by decide) hacc
  rw [Nat.add_comm 1 t, Nat.add_mod (t + 1) v, ht] at hh
  rwa [Nat.add_mod s v, Nat.mod_eq_of_lt hslt]

/-- Two genuine periodic starts at different phases exclude a rational affine relation.
The templates may have different digits and different periods. -/
theorem ne_of_distinct_recurrentPeriodicStart {d e w q : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) (hw : ∀ j, w j ≤ 1) (hq : ∀ j, q j ≤ 1) {P Q k s t : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hp : Function.Periodic w P) (hperiod : Function.Periodic q Q)
    (hk : 2 ≤ k) (hne : s ≠ t) (hs : recurrentPeriodicStart d w P k s)
    (ht : recurrentPeriodicStart d q Q k t) {B C : ℤ} (hB : B ≠ 0) (hC : C ≠ 0) (r : ℚ) :
    (B : ℝ) * binaryTail d 0 ≠ r + C * expansionTail (2 ^ k) e 0 := by
  intro hr
  obtain ⟨u, b, hb, hBu⟩ := int_eq_two_pow_mul_odd hB
  obtain ⟨v, c, hc, hCv⟩ := int_eq_two_pow_mul_odd hC
  rw [hBu, hCv] at hr
  push_cast at hr
  have h₁ := periodicStartResidueLaw hd he hw hP hp hk hs hb hc hr
  have h₂ := periodicStartResidueLaw hd he hq hQ hperiod hk ht hb hc hr
  have hh := Nat.ModEq.add_right_cancel' v (h₁.trans h₂.symm)
  obtain ⟨m, _, hm, _, _⟩ := hs 0 0
  obtain ⟨n, _, hn, _, _⟩ := ht 0 0
  exact hne (by simpa [Nat.ModEq, ← hm, ← hn] using hh)

/-- The periodic-start criterion for the actual odd-prime generating series. -/
theorem ne_digitSeries_of_distinct_recurrentPeriodicStart {w q : ℕ → ℕ}
    (hw : ∀ j, w j ≤ 1) (hq : ∀ j, q j ≤ 1) {P Q k s t : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hp : Function.Periodic w P) (hperiod : Function.Periodic q Q)
    (hk : 2 ≤ k) (hne : s ≠ t) (hs : recurrentPeriodicStart Real.rokickiDigit w P k s)
    (ht : recurrentPeriodicStart Real.rokickiDigit q Q k t)
    {B C : ℤ} (hB : B ≠ 0) (hC : C ≠ 0) (r : ℚ) :
    (B : ℝ) * Real.rokickiConstant ≠ r + C * (digitSeries ((2 : ℂ) ^ k)⁻¹).re := by
  have hF := digitSeries_inv_natCast (2 ^ k)
  push_cast at hF
  rw [hF, Complex.ofReal_re]
  simpa only [binaryTail_zero, expansionTail_zero, Real.rokickiConstant, Real.rokickiConstantBase]
    using ne_of_distinct_recurrentPeriodicStart Real.rokickiDigit_le_one Real.rokickiDigit_le_one
      hw hq hP hQ hp hperiod hk hne hs ht hB hC r

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.periodicStartResidueLaw
#print axioms RokickiConstant.CrossBase.ne_digitSeries_of_distinct_recurrentPeriodicStart
