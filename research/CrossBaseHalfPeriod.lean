/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeGrid
import research.CrossBaseSignedPeriod

/-! # The only intercepts with an odd half-period have period two -/

namespace RokickiConstant.CrossBase.CoprimeGrid

theorem alternating_of_third {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (hi : binaryTail w 0 ∈ Set.Ioo 0 1) {n : ℤ} (hn : 3 * binaryTail w 0 = n) :
    (∀ j, w j + w (j + 1) = 1) ∧
      ∃ a : ℤ, 15 * expansionTail 4 w 0 = a := by
  have hn₀ : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [hi.1])
  have hn₁ : n < 3 := by exact_mod_cast (show (n : ℝ) < 3 by linarith [hi.2])
  have h (j : ℕ) : 3 * binaryTail w j = 1 ∨ 3 * binaryTail w j = 2 := by
    induction j with
    | zero => interval_cases n <;> norm_num at hn <;> simp [hn]
    | succ j ih =>
      have ht := binaryTail_mem_Icc hw (j + 1)
      have hs := binaryTail_succ hw j
      have := hw j
      rcases ih with h | h <;> interval_cases he : w j <;>
        norm_num [he] at hs <;> first | left; linarith [ht.1, ht.2] | right; linarith [ht.1, ht.2]
  have hd (j : ℕ) : (w j : ℝ) = 3 * binaryTail w j - 1 := by
    have := hw j
    have hs := binaryTail_succ hw j
    rcases h j with hj | hj <;> rcases h (j + 1) with hk | hk <;>
      interval_cases he : w j <;> norm_num [he] at hs ⊢ <;> linarith
  have ha (j : ℕ) : w j + w (j + 1) = 1 := by
    exact_mod_cast (show (w j : ℝ) + w (j + 1) = 1 by
      linarith [hd j, hd (j + 1), binaryTail_succ hw j])
  have hp : expansionTail 4 w 2 = expansionTail 4 w 0 := by
    apply tsum_congr
    intro j
    have he : w (2 + j) = w (0 + j) := by
      rw [zero_add, Nat.add_comm 2 j, show j + 2 = j + 1 + 1 by omega]
      have := ha j
      have := ha (j + 1)
      omega
    rw [he]
  have hy := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4)
    (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)) 2
  rw [← expansionTail_zero, hp] at hy
  norm_num [Finset.sum_range_succ] at hy
  refine ⟨ha, 4 * (w 0 : ℤ) + w 1, ?_⟩
  push_cast
  linarith

theorem odd_coprime {L : ℕ} (hL : Odd L) : Nat.Coprime 3 (2 ^ L - 1) := by
  obtain ⟨j, hj⟩ := hL
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  have hp : 2 ^ L ≡ 2 [MOD 3] := by
    rw [hj, pow_succ, pow_mul]
    simpa using ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
  intro hh
  have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  exact (by decide : ¬ (1 : ℕ) ≡ 2 [MOD 3]) (((Nat.modEq_iff_dvd' hpos).mpr hh).trans hp)

private theorem pair_period {d u v : ℕ → ℕ} {D L : ℕ} {s : ℤ} {c x y : ℝ}
    (hu : ∀ j, u j ≤ 1) (hv : ∀ j, v j ≤ 1) (hs : s = 1 ∨ s = -1)
    (hx : x ∈ State d D (2 * L)) (hy : y ∈ State d D (2 * L))
    (he : IntCongr (3 * x) (c + s * expansionTail 4 u 0))
    (hf : IntCongr (3 * y) (c + s * expansionTail 4 v 0)) :
    Function.Periodic (fun j ↦ (u j : ℤ) - v j) L ∧
      ∃ a : ℤ, ((2 : ℝ) ^ L - 1) * (binaryTail u 0 - binaryTail v 0) = a := by
  obtain ⟨a, ha⟩ := hx.2.1
  obtain ⟨b, hb⟩ := hy.2.1
  obtain ⟨m, hm⟩ := he
  obtain ⟨n, hn⟩ := hf
  rw [pow_mul] at ha hb
  norm_num at ha hb
  apply signedDifferencePeriod hu hv (z := s * (3 * (a - b) - (4 ^ L - 1) * (m - n)))
  rcases hs with rfl | rfl <;> push_cast at * <;> norm_num at * <;>
    linarith [congrArg (fun z : ℝ ↦ (4 ^ L - 1) * z) hm,
      congrArg (fun z : ℝ ↦ (4 ^ L - 1) * z) hn]

/-- Interior predecessors with at least one target on the original grid. -/
private def Sources (d : ℕ → ℕ) (D L : ℕ) (s : ℤ) (c : ℝ) : Set ℝ :=
  {u | u ∈ State d D (2 * L) ∧ u ∈ Set.Ioo 0 1 ∧
    ∃ x ∈ State d D (2 * L), Edge 4 (2 * L) 3 s c u x}

private theorem sources_injective {d : ℕ → ℕ} {D L : ℕ} {s : ℤ} {c u v : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Odd L) (hu : u ∈ Sources d D L s c)
    (hv : v ∈ Sources d D L s c) (he : IntCongr (3 * u) (3 * v)) : u = v := by
  obtain ⟨-, hi, x, hx, f, hf, -, rfl, he₁⟩ := hu
  obtain ⟨-, hj, y, hy, g, hg, -, rfl, he₂⟩ := hv
  norm_num at he₁ he₂
  obtain ⟨a, ha⟩ := (pair_period hf hg hs hx hy he₁ he₂).2
  obtain ⟨n, hn⟩ := he
  obtain ⟨z, hz⟩ := congr_of_coprime_mul (odd_coprime hL)
    (x := binaryTail f 0 - binaryTail g 0) (y := 0)
    ⟨a, by rw [Nat.cast_sub Nat.one_le_two_pow]; simpa using ha⟩ ⟨0, by simp⟩
    ⟨n, by push_cast; linarith⟩
  have h₁ : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [hi.1, hj.2])
  have h₂ : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith [hi.2, hj.1])
  simpa [show z = 0 by omega, sub_eq_zero] using hz

private theorem congr_of_source {u x y c : ℝ} {L : ℕ} {s : ℤ} (hL : 0 < L)
    (hi : u ∈ Set.Ioo 0 1) (he : Edge 4 (2 * L) 3 s c u x)
    (hf : Edge 4 (2 * L) 3 s c u y) : IntCongr (3 * x) (3 * y) := by
  obtain ⟨f, h₁, hp, rfl, a, ha⟩ := he
  obtain ⟨g, h₂, -, hg, b, hb⟩ := hf
  have heq := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
    (by omega : 0 < 2 * L) h₁ h₂ hp hi hg.symm
  rw [heq] at ha
  norm_num at ha hb
  exact ⟨a - b, by push_cast; linarith⟩

private theorem phase_fifteenths {d : ℕ → ℕ} {D L : ℕ} {s : ℤ} {c : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Odd L) (hz : 0 ∈ State d D (2 * L))
    (hp : ∀ x ∈ State d D (2 * L), ∃ u ∈ Sources d D L s c, Edge 4 (2 * L) 3 s c u x) :
    ∃ a : ℤ, 15 * c = a := by
  classical
  let U := Sources d D L s c
  have hL' : 0 < L := hL.pos
  have hfin : U.Finite := (finite_states (d := d) (D := D) (by omega : 0 < 2 * L)).subset
    (fun _ hu ↦ hu.1)
  let : Finite U := hfin.to_subtype
  have hpre (x : U) : ∃ u : U, Edge 4 (2 * L) 3 s c u x := by
    obtain ⟨u, hu, he⟩ := hp x x.property.1
    exact ⟨⟨u, hu⟩, he⟩
  choose f hf using hpre
  have hinj : Function.Injective f := by
    intro x y hxy
    have he := hf x
    rw [hxy] at he
    exact Subtype.ext (sources_injective hs hL x.property y.property
      (congr_of_source hL' (f y).property.2.1 he (hf y)))
  obtain ⟨v, hv, hev⟩ := hp 0 hz
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj (⟨v, hv⟩ : U)
  have he := hf x
  rw [hx] at he
  obtain ⟨n, hn⟩ := congr_of_source hL' hv.2.1 he hev
  simp only [mul_zero, sub_zero] at hn
  obtain ⟨y, hy, w, hw, -, hxw, hwy⟩ := x.property.2.2
  obtain ⟨g, hg, -, -, hgv⟩ := hev
  norm_num at hwy hgv
  obtain ⟨ha, a, hA⟩ := alternating_of_third hw (hxw.symm ▸ x.property.2.1) (hxw.symm ▸ hn)
  have hper := (pair_period hw hg hs hy hz hwy (by simpa using hgv)).1
  have heq : w = g := by
    funext j
    have h : w j + w (j + L) = 1 := by
      obtain ⟨k, hk⟩ := hL
      have hshift (i : ℕ) : w (j + (2 * i + 1)) = w (j + 1) := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [show j + (2 * (i + 1) + 1) = j + (2 * i + 1) + 1 + 1 by omega]
          have := ha (j + (2 * i + 1))
          have := ha (j + (2 * i + 1) + 1)
          omega
      rw [hk, hshift, ha]
    have hd : (w (j + L) : ℤ) - g (j + L) = (w j : ℤ) - g j := hper j
    have := hg j
    have := hg (j + L)
    omega
  obtain ⟨b, hb⟩ := hgv
  rw [← heq] at hb
  refine ⟨-15 * b - s * a, ?_⟩
  push_cast
  linear_combination -15 * hb - (s : ℝ) * hA

/-- Transfer a fifteenths phase at a multiple of the period back to the
original intercept, keeping the original power of two. -/
theorem lift_fifteenths {r : ℚ} {P D t : ℕ} {c : ℝ} {a : ℤ}
    (hgrid' : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ P - 1) * r = A)
    (hdvd : P ∣ D) (hc : ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c)
    (ha : 15 * c = a) : ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B := by
  obtain ⟨b, hb⟩ := hc D dvd_rfl le_rfl
  obtain ⟨A, hA⟩ := hgrid'
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨m, hm⟩ := pow_one_sub_dvd_pow_mul_sub_one (2 : ℤ) P k
  rw [← hk] at hm
  have hm' : (2 : ℝ) ^ D - 1 = (2 ^ P - 1) * m := by exact_mod_cast hm
  refine ⟨2 ^ t * (a + 15 * b) - 15 * m * A, ?_⟩
  push_cast
  linear_combination (2 : ℝ) ^ t * ha + 15 * 2 ^ t * hb - 15 * (m : ℝ) * hA -
    15 * 2 ^ t * (r : ℝ) * hm'

/-- An odd half-period forces the entire rational intercept onto the fifteenths grid. -/
theorem oddHalfPeriodRestriction_proof : oddHalfPeriodRestriction := by
  intro d L t r hL hd h₀ h₁ hgrid hrel
  have hL' := hL.pos
  have hgrid' : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * (2 * L)) - 1) * r = A := by
    rw [pow_mul]
    norm_num
    exact hgrid
  obtain ⟨D, hD, hdvd, c, hg, hc⟩ := fixed_phase (by omega : 0 < 2 * (2 * L)) hgrid'
  obtain ⟨s, hs, hr⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    rcases hrel with h | h
    · exact ⟨-1, .inr rfl, by norm_num; linarith⟩
    · exact ⟨1, .inl rfl, by norm_num; linarith⟩
  have hz : 0 ∈ State d D (2 * L) := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  obtain ⟨a, ha⟩ := phase_fifteenths hs hL hz (c := c) (by
    intro x hx
    obtain ⟨v, hv, hi, he⟩ := predecessor_in_grid hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
      (by decide : 2 ≤ 2) (by decide : 0 < 3) (by omega : 0 < 2 * L)
      ((dvd_mul_left _ _).trans hdvd) hs hr hg hc hx
    exact ⟨v, ⟨hv, hi, x, hx, he⟩, he⟩)
  exact lift_fifteenths hgrid' hdvd hc ha

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.oddHalfPeriodRestriction_proof
