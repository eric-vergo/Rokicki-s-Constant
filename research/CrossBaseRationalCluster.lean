/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRunBoundary
import research.CrossBaseRepeatedDigits

/-! # Dyadic denominator exponents at rational accumulation points -/

open Filter Topology

namespace RokickiConstant.CrossBase

/-- A rational limit of binary tails in a fixed index class constrains the
dyadic valuations of the coefficients of any signed affine relation. Giving
the odd numerator and odd denominator cofactor fixes the exact exponent;
the odd parts need not be coprime. -/
private theorem dvd_of_rational_tail_cluster {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) {k s u v : ℕ} (hk : 2 ≤ k) {B C : ℤ} (hB : Odd B) (hC : Odd C)
    {r : ℚ} (hr : (2 : ℝ) ^ u * B * binaryTail d 0 =
      r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) e 0)
    {x : ℝ} {D A : ℤ} {h : ℕ} (hD : Odd D) (hA : Odd A) (hx : ((2 : ℝ) ^ h * D) * x = A)
    (hh : 0 < h) (hu : u < h + s) (hacc : MapClusterPt x atTop (fun n ↦ binaryTail d (k * n + s))) :
    k ∣ h + s - u + v := by
  obtain ⟨a, ha, hlim⟩ := hacc.tendsto_subseq
  obtain ⟨t, Q, hQ, hden⟩ := Nat.exists_eq_two_pow_mul_odd r.den_nz
  let M : ℤ := D * Q * C
  let K : ℝ := 2 ^ (h + s - u + v) * (M : ℝ)
  let F : ℝ := 2 ^ h * D * Q * B
  have hzero : Tendsto (fun n ↦ F * (binaryTail d (k * a n + s) - x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hlim.sub_const x).const_mul F
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  obtain ⟨w, hw, z, hz, hy⟩ := exists_sparse_of_near_odd hb he a (K := K) hzero (by
    filter_upwards [ha.tendsto_atTop.eventually_ge_atTop t] with n hn
    have ht : t ≤ k * a n := hn.trans (by simpa using Nat.mul_le_mul_right (a n) (show 1 ≤ k by omega))
    obtain ⟨z, hz⟩ := aligned_integer hd he hk (b := 2 ^ u * B) (c := 2 ^ v * C) (r := r)
      (by simpa using hr) hden ht
    let p : ℤ := ∑ j ∈ Finset.range s, (d (k * a n + j) : ℤ) * 2 ^ (s - 1 - j)
    have hp : (2 : ℝ) ^ s * binaryTail d (k * a n) = p + binaryTail d (k * a n + s) := by
      simpa [p] using two_pow_mul_binaryTail hd (k * a n) s
    let W : ℤ := (Q : ℤ) * B * A + 2 ^ h * (D * Q * B * p) - 2 ^ (h + s - u) * (D * z)
    have hQA := ((show Odd (Q : ℤ) by exact_mod_cast hQ).mul hB).mul hA
    have e₁ := (Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) (show h≠0 by omega)).mul_right (D * Q * B * p)
    have e₂ := (Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) (show h + s - u≠0 by omega)).mul_right (D * z)
    refine ⟨W, (hQA.add_even e₁).sub_even e₂, ?_⟩
    dsimp [K, M, F, W]
    push_cast at *
    have hpow : (2 : ℝ) ^ h * 2 ^ s = 2 ^ u * 2 ^ (h + s - u) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    simp only [pow_add]
    linear_combination - (2 : ℝ) ^ (h + s - u) * D * hz +
      (2 : ℝ) ^ h * D * Q * B * hp + (Q : ℝ) * B * hx - (D : ℝ) * Q * B * binaryTail d (k * a n) * hpow)
  exact sparse_dyadic_exponent_dvd_int hk
    ((hD.mul (show Odd (Q : ℤ) by exact_mod_cast hQ)).mul hC) hz hw hy

/-- Every rational cluster point of even denominator satisfies the same residue
constraint, regardless of the dyadic valuation of the binary coefficient. -/
theorem dyadic_exponent_of_rational_tail_cluster {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) {k s u v : ℕ} (hk : 2 ≤ k) {B C : ℤ} (hB : Odd B) (hC : Odd C)
    {r : ℚ} (hr : (2 : ℝ) ^ u * B * binaryTail d 0 =
      r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) e 0)
    {x : ℝ} {D A : ℤ} {h : ℕ} (hD : Odd D) (hA : Odd A) (hx : ((2 : ℝ) ^ h * D) * x = A)
    (hh : 0 < h) (hacc : MapClusterPt x atTop (fun n ↦ binaryTail d (k * n + s))) :
    (h + s + v) % k = u % k := by
  let T := u + 1
  have hacc' : MapClusterPt x atTop (fun n ↦ binaryTail d (k * n + (k * T + s))) := by
    have heq : (fun n ↦ binaryTail d (k * n + (k * T + s))) =
        (fun n ↦ binaryTail d (k * n + s)) ∘ (fun n ↦ n + T) := by
      funext n
      simp [Nat.mul_add, Nat.add_assoc]
    rwa [heq, mapClusterPt_comp, map_add_atTop_eq_nat]
  have hgt : u < h + (k * T + s) := by
    have hT := Nat.mul_le_mul_right T hk
    dsimp [T] at *
    omega
  have hdiv := dvd_of_rational_tail_cluster hd he hk hB hC hr hD hA hx hh hgt hacc'
  have hm := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_left u
  change (u + (h + (k * T + s) - u + v)) % k = (u + 0) % k at hm
  rw [show u + (h + (k * T + s) - u + v) = k * T + (h + s + v) by omega,
    Nat.mul_add_mod_self_left, Nat.add_zero] at hm
  exact hm

/-- An even-denominator rational point in the wrong index phase would establish
both irrationalities for the original prime readings. -/
theorem irrational_three_mul_add_sub_of_rational_tail_cluster {s h : ℕ} {x : ℝ} {D A : ℤ}
    (hD : Odd D) (hA : Odd A) (hx : ((2 : ℝ) ^ h * D) * x = A) (hh : 0 < h)
    (hphase : Odd (h + s))
    (hacc : MapClusterPt x atTop (fun n ↦ binaryTail Real.rokickiDigit (2 * n + s))) :
    Irrational (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re) ∧
      Irrational (3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  have exclude (C : ℤ) (hC : Odd C) (r : ℚ)
      (hr : 3 * Real.rokickiConstant = r + C * Real.rokickiConstantBase 4) : False := by
    have hv := dyadic_exponent_of_rational_tail_cluster Real.rokickiDigit_le_one Real.rokickiDigit_le_one
      (u := 0) (v := 0) (B := 3) (C := C) (r := r) (by decide) (by decide) hC (by
        simpa [binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
          Real.rokickiConstantBase] using hr) hD hA hx hh hacc
    obtain ⟨z, hz⟩ := hphase
    omega
  constructor
  · rintro ⟨r, hr⟩
    exact exclude (-1) (by decide) r (by push_cast; linarith)
  · rintro ⟨r, hr⟩
    exact exclude 1 (by decide) r (by push_cast; linarith)

/-- Two rational limits whose dyadic exponents and index phases give different
residues exclude every rational affine relation with nonzero coefficients. -/
theorem ne_of_incompatible_rational_tail_clusters {d e : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (he : ∀ j, e j ≤ 1) {k s t h l : ℕ} (hk : 2 ≤ k)
    {x y : ℝ} {D E A F : ℤ} (hD : Odd D) (hE : Odd E) (hA : Odd A) (hF : Odd F)
    (hx : ((2 : ℝ) ^ h * D) * x = A) (hy : ((2 : ℝ) ^ l * E) * y = F)
    (hh : 0 < h) (hl : 0 < l) (hne : (h + s) % k ≠ (l + t) % k)
    (hxs : MapClusterPt x atTop (fun n ↦ binaryTail d (k * n + s)))
    (hyt : MapClusterPt y atTop (fun n ↦ binaryTail d (k * n + t)))
    (B C : ℤ) (hB : B ≠ 0) (hC : C ≠ 0) (r : ℚ) :
    (B : ℝ) * binaryTail d 0 ≠ r + C * expansionTail (2 ^ k) e 0 := by
  intro hr
  obtain ⟨u, p, hp, hBu⟩ := int_eq_two_pow_mul_odd hB
  obtain ⟨v, q, hq, hCv⟩ := int_eq_two_pow_mul_odd hC
  rw [hBu, hCv] at hr
  push_cast at hr
  have h₁ := dyadic_exponent_of_rational_tail_cluster hd he hk hp hq hr hD hA hx hh hxs
  have h₂ := dyadic_exponent_of_rational_tail_cluster hd he hk hp hq hr hE hF hy hl hyt
  exact hne (Nat.ModEq.add_right_cancel' v (h₁.trans h₂.symm))

/-- The cluster restriction is attained by digit repetition. Every
even-denominator rational cluster of the repeated word has the same sum
of denominator exponent and index phase modulo the repetition length. -/
theorem repeated_word_rational_cluster_phase {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    {k s h : ℕ} (hk : 2 ≤ k) {x : ℝ} {D A : ℤ} (hD : Odd D) (hA : Odd A)
    (hx : ((2 : ℝ) ^ h * D) * x = A) (hh : 0 < h)
    (hacc : MapClusterPt x atTop (fun n ↦ binaryTail (fun j ↦ d (j / k)) (k * n + s))) :
    (h + s) % k = 0 := by
  have hC : Odd ((2 : ℤ) ^ k - 1) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact ⟨2 ^ l - 1, by rw [pow_succ]; ring⟩
  have h := dyadic_exponent_of_rational_tail_cluster (fun j ↦ hd (j / k)) hd hk
    (B := 1) (u := 0) (v := 0) (r := 0) (by decide) hC
    (by simpa using (normalized_sparse_eq_repeated hk hd).symm) hD hA hx hh hacc
  simpa using h

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.dyadic_exponent_of_rational_tail_cluster

#print axioms RokickiConstant.CrossBase.irrational_three_mul_add_sub_of_rational_tail_cluster
#print axioms RokickiConstant.CrossBase.ne_of_incompatible_rational_tail_clusters

#print axioms RokickiConstant.CrossBase.repeated_word_rational_cluster_phase
