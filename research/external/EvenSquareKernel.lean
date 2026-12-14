/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareFrobenius

/-! # Separating a quadratic sign from the full even-power condition -/

open Polynomial NumberField RokickiConstant.IntegralSplitting
namespace RokickiConstant.EvenSquares

private theorem pow_fix {K : Type} [Field K] [Algebra ℚ K] {σ : Gal(K/ℚ)}
    {x : K} (h : σ x = x) (j : ℕ) : (σ ^ j) x = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

set_option maxHeartbeats 600000 in
-- The defining roots and the automorphisms are expressed in two presentations of the field.
/-- A prime witnessing one nonsquare against the earlier positive tests suffices even
when it does not satisfy the full radical test on two. -/
theorem nonsquare_in_radical_field {b p : ℕ} (hb : 2 ≤ b) (hev : Even b) (hp : p.Prime)
    (hp1 : p % b = 1) (hs : IsSquare (2 : ZMod p))
    {f : ℤ[X]} (x : FieldOf f) (hx : x ^ b = 2)
    (hf : ∀ y : DefiningRoot f, y.1 ^ b = 1 ∨ y.1 ^ b = 2 ∨
      ∃ d : ℤ, y.1 ^ 2 = d ∧ (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p))
    {a : ℤ} (ha : ¬ IsSquare (a : ZMod p)) (i : FieldOf f) : i ^ 2 ≠ a := by
  intro hi
  let K := FieldOf f
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hb.eq_or_lt with h | h
    · rw [← h] at hp1; contradiction
    · rw [Nat.mod_eq_of_lt h] at hp1; contradiction
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  obtain ⟨σ, hσ⟩ := exists_power_frobenius K hp
  have hμ (z : K) (hz : z ^ b = 1) : σ z = z :=
    (hσ b hb hp1 1 (by simp) z (by simpa using hz)).mpr (by simp)
  have hsq {d : ℤ} (hd : (d : ZMod p) ≠ 0) {y : K} (hy : y ^ 2 = d) :
      σ y = y ↔ IsSquare (d : ZMod p) :=
    (hσ 2 (by decide) hpodd d hd y hy).trans (ZMod.euler_criterion p hd).symm
  obtain ⟨n, hn⟩ := hev
  have hb' : b = 2 * n := by omega
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : b ≠ 0)] at hx
    norm_num at hx
  have ht : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_ofNat, ← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
  have hx2 : (x ^ n) ^ 2 = ((2 : ℤ) : K) := by
    rw [← pow_mul, mul_comm, ← hb', hx, Int.cast_ofNat]
  have hfix := (hsq ht hx2).mpr (by simpa using hs)
  obtain ⟨j, hj, τ, htau, he⟩ := odd_power_matches (n := n) (by omega)
    (x := x) (by rwa [← hb']) hfix (fun z hz ↦ hμ z (by rw [hn, pow_add, hz, one_mul]))
  have hall : σ ^ j = τ := by
    by_contra hne
    obtain ⟨y, hy⟩ := exists_root_moved (f := f) (τ⁻¹ * σ ^ j)
      (by rw [Ne, inv_mul_eq_one]; exact Ne.symm hne)
    apply hy
    change τ.symm ((σ ^ j) y.1) = y.1
    apply τ.symm_apply_eq.mpr
    rcases hf y with h | h | ⟨d, h, hd, hs'⟩
    · exact (pow_fix (hμ _ h) j).trans (commutator_fix_root htau (by omega) h).symm
    · have hz : (y.1 / x) ^ b = 1 := by rw [div_pow, h, hx]; norm_num
      have hz' := (pow_fix (hμ _ hz) j).trans (commutator_fix_root htau (by omega) hz).symm
      rw [map_div₀, map_div₀, he] at hz'
      exact (div_left_inj' ((_root_.map_ne_zero τ).mpr hx₀)).mp hz'
    · exact (pow_fix ((hsq hd h).mpr hs') j).trans (commutator_fix_square htau h).symm
  have ha₀ : (a : ZMod p) ≠ 0 := by intro h; exact ha (by simp [h])
  apply ha
  apply (hsq ha₀ hi).mp
  have hi2 : (σ ^ 2) i = i := by
    have h : σ i = i ∨ σ i = -i := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hi, map_intCast]
    rw [pow_two, AlgEquiv.mul_apply]
    rcases h with e | e
    · rw [e, e]
    · rw [e, map_neg, e, neg_neg]
  obtain ⟨l, rfl⟩ := hj
  have heq : (σ ^ (2 * l + 1)) i = i := hall ▸ commutator_fix_square htau hi
  rwa [pow_succ', pow_mul, AlgEquiv.mul_apply, pow_fix hi2] at heq

end RokickiConstant.EvenSquares
