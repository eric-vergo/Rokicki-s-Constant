/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRunBoundaryTargets
import research.CrossBaseSparseValuation
import research.CrossBaseCoprimeGrid

/-! # The residue of a long run boundary -/

open Filter Topology

namespace RokickiConstant.CrossBase

/-- Clearing the dyadic denominator of an offset leaves an integral relation
between the weighted binary and sparse tails. -/
theorem aligned_integer {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (he : ∀ j, e j ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    {b c : ℤ} {r : ℚ}
    (hr : (b : ℝ) * binaryTail d 0 = r + c * expansionTail (2 ^ k) e 0)
    {t Q : ℕ} (hQ : r.den = 2 ^ t * Q) {a : ℕ} (ht : t ≤ k * a) :
    ∃ z : ℤ, (Q : ℝ) * (b * binaryTail d (k * a) - c * expansionTail (2 ^ k) e a) = z := by
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  let P (w : ℕ → ℕ) (base L : ℕ) : ℤ := ∑ j ∈ Finset.range L, (w j : ℤ) * base ^ (L - 1 - j)
  have hx : (2 : ℝ) ^ (k * a) * binaryTail d 0 - binaryTail d (k * a) = P d 2 (k * a) := by
    simpa [P, binaryTail_zero] using two_pow_mul_tsum_sub_binaryTail hd (k * a)
  have hy : (2 : ℝ) ^ (k * a) * expansionTail (2 ^ k) e 0 - expansionTail (2 ^ k) e a = P e (2 ^ k) a := by
    simpa [P, expansionTail_zero, pow_mul] using
      pow_mul_tsum_sub_expansionTail hb (fun j ↦ (he j).trans_lt hb) a
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le ht
  have hden : (r.den : ℝ) = 2 ^ t * Q := by exact_mod_cast hQ
  have hnum : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  rw [hden] at hnum
  refine ⟨2 ^ l * r.num - (Q : ℤ) * b * P d 2 (k * a) + Q * c * P e (2 ^ k) a, ?_⟩
  push_cast
  have he : (2 : ℝ) ^ (k * a) = 2 ^ t * 2 ^ l := by rw [hl, pow_add]
  linear_combination (Q : ℝ) * c * hy - (Q : ℝ) * b * hx + (2 : ℝ) ^ (k * a) * Q * hr +
    (2 : ℝ) ^ l * hnum + (Q : ℝ) * r * he

private theorem last_bit_prefix {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (i l : ℕ)
    (hne : d (i + l) ≠ d (i + l + 1)) :
    ∃ p : ℤ, (2 : ℝ) ^ (l + 1) * binaryTail d i -
      (binaryTail d (i + l + 1) - d (i + l + 1)) = 2 * p + 1 := by
  let p : ℤ := ∑ j ∈ Finset.range l, (d (i + j) : ℤ) * 2 ^ (l - 1 - j)
  have hh : (2 : ℝ) ^ l * binaryTail d i = p + binaryTail d (i + l) := by
    simpa [p] using two_pow_mul_binaryTail hd i l
  have hs := binaryTail_succ hd (i + l)
  have hpair : (d (i + l) : ℝ) + d (i + l + 1) = 1 := by
    exact_mod_cast (show d (i + l) + d (i + l + 1) = 1 by have := hd (i + l); have := hd (i + l + 1); omega)
  exact ⟨p, by rw [pow_succ]; linear_combination 2 * hh - hs + hpair⟩

private theorem run_error {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {m L : ℕ}
    (hr : ∀ j < L, d (m + j) = d m) :
    |binaryTail d m - d m| ≤ 1 / 2 ^ L := by
  have h := binaryTail_mem_Icc hd m
  have hm := hd m
  interval_cases he : d m
  · simpa [abs_of_nonneg h.1] using binaryTail_le_one_div_two_pow hd hr
  · have hh := one_sub_one_div_two_pow_le_binaryTail hd hr
    rw [Nat.cast_one, abs_of_nonpos (by linarith [h.2])]
    linarith

private theorem near_odd {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (he : ∀ j, e j ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    {u v t Q a l δ : ℕ} (hQ : Odd Q) (hδ : 0 < δ) (hcut : u + δ = l + 1)
    (ht : t ≤ k * a) {B C : ℤ} (hB : Odd B) {r : ℚ} (hden : r.den = 2 ^ t * Q)
    (hr : (2 : ℝ) ^ u * B * binaryTail d 0 = r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) e 0)
    (hne : d (k * a + l) ≠ d (k * a + l + 1)) :
    ∃ z : ℤ, Odd z ∧ (2 : ℝ) ^ (δ + v) * ((Q : ℤ) * C : ℤ) * expansionTail (2 ^ k) e a -
      (Q : ℝ) * B * (binaryTail d (k * a + l + 1) - d (k * a + l + 1)) = z := by
  obtain ⟨z, hz⟩ := aligned_integer hd he hk (b := 2 ^ u * B) (c := 2 ^ v * C)
    (r := r) (by simpa using hr) hden ht
  obtain ⟨p, hp⟩ := last_bit_prefix hd (k * a) l hne
  let z' := (Q : ℤ) * B * (2 * p + 1) - 2 ^ δ * z
  have hQ' : Odd (Q : ℤ) := by exact_mod_cast hQ
  have hodd : Odd ((Q : ℤ) * B * (2 * p + 1)) := (hQ'.mul hB).mul ⟨p, rfl⟩
  have hev := (Even.pow_of_ne_zero (by decide : Even (2 : ℤ)) hδ.ne').mul_right z
  refine ⟨z', hodd.sub_even hev, ?_⟩
  dsimp [z']
  push_cast at *
  rw [← hcut, pow_add] at hp
  rw [pow_add]
  linear_combination (Q : ℝ) * B * hp - (2 : ℝ) ^ δ * hz

/-- A vanishing perturbation of an odd grid along sparse tails gives an actual
sparse word on that grid. The subsequence may approach from either side. -/
theorem exists_sparse_of_near_odd {b : ℕ} (hb : 2 ≤ b) {e : ℕ → ℕ} (he : ∀ j, e j ≤ 1)
    (a : ℕ → ℕ) {K : ℝ} {ε : ℕ → ℝ} (hzero : Tendsto ε atTop (𝓝 0))
    (hnear : ∀ᶠ L in atTop, ∃ z : ℤ, Odd z ∧ K * expansionTail b e (a L) - ε L = z) :
    ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ ∃ A : ℤ, Odd A ∧ K * expansionTail b w 0 = A := by
  let Y (L : ℕ) := expansionTail b e (a L)
  obtain ⟨y, _, φ, hφ, hy⟩ := isCompact_Icc.tendsto_subseq
    (fun L ↦ expansionTail_mem_Icc hb (fun j ↦ (he j).trans_lt hb) (a L))
  have hy' : Tendsto (Y ∘ φ) atTop (𝓝 y) := hy
  have hclosure : y ∈ closure (expansionTail b e '' Set.univ) :=
    mem_closure_of_tendsto hy' (Eventually.of_forall fun L ↦ ⟨a (φ L), Set.mem_univ _, rfl⟩)
  obtain ⟨w, hw, hwy⟩ := exists_sparseWord_of_mem_closure hb he hclosure
  let G (L : ℕ) := (K * Y L - ε L - 1) / 2
  have hG : ∀ᶠ L in atTop, G L ∈ Set.range ((↑) : ℤ → ℝ) := by
    filter_upwards [hnear] with L hL
    obtain ⟨z, ⟨q, rfl⟩, hz⟩ := hL
    refine ⟨q, ?_⟩
    dsimp [G, Y]
    push_cast at hz
    linarith
  have hlim : Tendsto (G ∘ φ) atTop (𝓝 ((K * y - 1) / 2)) := by
    simpa [G, Function.comp_def] using
      (((hy'.const_mul K).sub (hzero.comp hφ.tendsto_atTop)).sub_const 1).div_const 2
  obtain ⟨q, hq⟩ := Real.isClosed_range_intCast.mem_of_tendsto hlim (hφ.tendsto_atTop hG)
  refine ⟨w, hw, 2 * q + 1, ⟨q, rfl⟩, ?_⟩
  rw [hwy]
  push_cast
  linarith

/-- Long runs starting at a fixed residue produce a rational sparse word
whose denominator has the exact dyadic exponent specified by that residue. -/
theorem exists_sparse_odd_grid_of_runStart {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (he : ∀ j, e j ≤ 1)
    {k s u v : ℕ} (hk : 2 ≤ k) (hstart : recurrentRunStart d k s) {B C : ℤ}
    (hB : Odd B) (hC : Odd C) {r : ℚ}
    (hr : (2 : ℝ) ^ u * B * binaryTail d 0 = r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) e 0) :
    ∃ δ : ℕ, (u + δ) % k = s ∧ ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ ∃ Q A : ℤ,
      Odd Q ∧ Odd A ∧ ((2 : ℝ) ^ (δ + v) * Q) * expansionTail (2 ^ k) w 0 = A := by
  obtain ⟨t, Q, hQ, hden⟩ := Nat.exists_eq_two_pow_mul_odd r.den_nz
  obtain ⟨m₀, _, hs, _, _⟩ := hstart 0 0
  have hslt : s < k := hs ▸ Nat.mod_lt _ (by omega)
  let l := k * (u + 1) + s - 1
  have hlen : l + 1 = k * (u + 1) + s := by dsimp [l]; have := Nat.mul_le_mul_right (u + 1) hk; omega
  have hlu : u < l + 1 := by rw [hlen]; have := Nat.mul_le_mul_right (u + 1) hk; omega
  let δ := l + 1 - u
  have hcut : u + δ = l + 1 := by dsimp [δ]; omega
  have hδ : 0 < δ := by omega
  have hlmod : (l + 1) % k = s := by rw [hlen, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hslt]
  choose m hm hmphase hne hrun using fun L ↦ hstart L (l + 1 + t)
  let a (L : ℕ) := (m L - (l + 1)) / k
  have halign (L : ℕ) : k * a L + l + 1 = m L := by
    have hmod : m L ≡ l + 1 [MOD k] := (hmphase L).trans hlmod.symm
    have hdiv := (Nat.modEq_iff_dvd' (show l + 1 ≤ m L by have := hm L; omega)).mp hmod.symm
    have he := Nat.mul_div_cancel' hdiv
    dsimp [a]
    rw [he]
    have := hm L
    omega
  let ε (L : ℕ) := binaryTail d (m L) - d (m L)
  have hzero : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ abs_nonneg _) (fun L ↦ run_error hd (hrun L))
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  let M : ℤ := (Q : ℤ) * C
  let K : ℝ := 2 ^ (δ + v) * (M : ℝ)
  have hzero' : Tendsto (fun L ↦ (Q : ℝ) * B * ε L) atTop (𝓝 0) := by
    simpa using hzero.const_mul ((Q : ℝ) * B)
  obtain ⟨w, hw, A, hA, hgrid⟩ := exists_sparse_of_near_odd hb he a (K := K) hzero'
    (Eventually.of_forall fun L ↦ by
      have hi := halign L
      have hh : d (k * a L + l) ≠ d (k * a L + l + 1) := by
        rw [hi, show k * a L + l = m L - 1 by omega]
        exact hne L
      simpa only [hi, K, M, ε] using near_odd hd he hk hQ hδ hcut
        (show t ≤ k * a L by have := hm L; omega) hB hden hr hh)
  exact ⟨δ, hcut ▸ hlmod, w, hw, M, A, (show Odd (Q : ℤ) by exact_mod_cast hQ).mul hC,
    hA, hgrid⟩

/-- Every recurrent run start has the residue prescribed by the two coefficients. -/
theorem runStartResidueLaw_of_two_streams {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) {k s u v : ℕ} (hk : 2 ≤ k) {B C : ℤ}
    (hB : Odd B) (hC : Odd C) (hs : recurrentRunStart d k s) {r : ℚ}
    (hr : (2 : ℝ) ^ u * B * binaryTail d 0 = r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) e 0) :
    (s + v) % k = u % k := by
  obtain ⟨δ, hδ, w, hw, Q, A, hQ, hA, hy⟩ := exists_sparse_odd_grid_of_runStart hd he hk hs hB hC hr
  have hz := Nat.modEq_zero_iff_dvd.mpr (sparse_dyadic_exponent_dvd_int hk hQ hA hw hy)
  obtain ⟨m, _, hm, _, _⟩ := hs 0 0
  have hslt : s < k := hm ▸ Nat.mod_lt _ (by omega)
  have hh : s ≡ u + δ [MOD k] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hslt] using hδ.symm
  exact (hh.add_right v).trans (by simpa [Nat.add_assoc] using hz.add_left u)

/-- The residue criterion for the binary and sparse readings of one word. -/
theorem runStartResidueLaw_proof : runStartResidueLaw :=
  fun _ _ _ _ _ _ _ _ hd hk hB hC hs hr ↦ runStartResidueLaw_of_two_streams hd hd hk hB hC hs hr

/-- Separate the odd part of a nonzero signed coefficient. -/
theorem int_eq_two_pow_mul_odd {B : ℤ} (hB : B ≠ 0) :
    ∃ u : ℕ, ∃ b : ℤ, Odd b ∧ B = 2 ^ u * b := by
  obtain ⟨u, b, hb, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hB)
  have hb' : Odd (b : ℤ) := by exact_mod_cast hb
  by_cases hp : 0 ≤ B
  · refine ⟨u, b, hb', ?_⟩
    have he' : (B.natAbs : ℤ) = 2 ^ u * (b : ℤ) := by exact_mod_cast he
    exact (Int.natAbs_of_nonneg hp).symm.trans he'
  · refine ⟨u,-(b : ℤ), hb'.neg, ?_⟩
    have hn := Int.natAbs_of_nonneg (show 0 ≤ -B by omega)
    rw [Int.natAbs_neg, he] at hn
    push_cast at hn
    rw [mul_neg]
    omega

/-- Two distinct recurrent run-start residues exclude all signed rational affine
relations between the binary and sparse readings. -/
theorem ne_of_distinct_recurrentRunStart {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {k s t : ℕ}
    (hk : 2 ≤ k) (hne : s ≠ t) (hs : recurrentRunStart d k s) (ht : recurrentRunStart d k t)
    (B C : ℤ) (hB : B ≠ 0) (hC : C ≠ 0) (r : ℚ) :
    (B : ℝ) * binaryTail d 0 ≠ r + C * expansionTail (2 ^ k) d 0 := by
  intro hr
  obtain ⟨u, b, hb, hBu⟩ := int_eq_two_pow_mul_odd hB
  obtain ⟨v, c, hc, hCv⟩ := int_eq_two_pow_mul_odd hC
  rw [hBu, hCv] at hr
  push_cast at hr
  have H (i : ℕ) (hi : recurrentRunStart d k i) : (i + v) % k = u % k :=
    runStartResidueLaw_proof d k i u v b c r hd hk hb hc hi hr
  have hst := Nat.ModEq.add_right_cancel' v ((H s hs).trans (H t ht).symm)
  obtain ⟨m, _, hm, _, _⟩ := hs 0 0
  obtain ⟨n, _, hn, _, _⟩ := ht 0 0
  exact hne (by simpa [Nat.ModEq, ← hm, ← hn] using hst)

/-- The conditional residue criterion for the generating series of the actual
odd-prime digits. -/
theorem primeRunStartIndependence_proof : primeRunStartIndependence := by
  intro k s t hk hne hs ht A B C hB hC he
  apply ne_of_distinct_recurrentRunStart Real.rokickiDigit_le_one hk hne hs ht B C hB hC (-A)
  have hF := digitSeries_inv_natCast (2 ^ k)
  push_cast at hF
  rw [hF, Complex.ofReal_re] at he
  simp only [binaryTail_zero, expansionTail_zero, Real.rokickiConstantBase, Real.rokickiConstant] at he ⊢
  push_cast at he ⊢
  linarith

/-- Odd-indexed starts of arbitrarily long runs, with the preceding opposite bit,
suffice for the first two odd-denominator slopes of the actual prime series. -/
theorem irrational_three_mul_add_sub_digitSeries_fourth_of_odd_runStart
    (hs : recurrentRunStart Real.rokickiDigit 2 1) :
    Irrational (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re) ∧
      Irrational (3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  have exclude (C : ℤ) (hC : Odd C) (r : ℚ)
      (h : 3 * Real.rokickiConstant = r + C * Real.rokickiConstantBase 4) : False := by
    have hh := runStartResidueLaw_proof Real.rokickiDigit 2 1 0 0 3 C r
      Real.rokickiDigit_le_one (by decide) (by decide) hC hs (by
        simpa [binaryTail_zero, expansionTail_zero, Real.rokickiConstant, Real.rokickiConstantBase]
          using h)
    norm_num at hh
  constructor
  · rintro ⟨r, hr⟩
    exact exclude (-1) (by decide) r (by push_cast; linarith)
  · rintro ⟨r, hr⟩
    exact exclude 1 (by decide) r (by push_cast; linarith)

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.runStartResidueLaw_proof
#print axioms RokickiConstant.CrossBase.ne_of_distinct_recurrentRunStart
#print axioms RokickiConstant.CrossBase.primeRunStartIndependence_proof

#print axioms RokickiConstant.CrossBase.irrational_three_mul_add_sub_digitSeries_fourth_of_odd_runStart
