/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBoundaryPrimes
import research.CrossBaseFullWidth
import research.CrossBaseRepeatedDigits

/-! # Descent of the common period at the full alphabet width -/

namespace RokickiConstant.CrossBase.Boundary

private def OnGrid (N : ℕ) (x : ℝ) := ∃ a : ℤ, (2 ^ N - 1) * x = a

private theorem onGrid_of_congr {N : ℕ} {x c : ℝ} (hx : OnGrid N x) (hxc : IntCongr x c) :
    OnGrid N c := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨q, hq⟩ := hxc
  exact ⟨a - (2 ^ N - 1) * q, by push_cast; linear_combination ha - ((2 : ℝ) ^ N - 1) * hq⟩

private def State (d : ℕ → ℕ) (k H : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ico 0 1 ∧ OnGrid H x ∧ deepBilateral d k H x}

private theorem finite_states {d : ℕ → ℕ} {k H : ℕ} (hH : 0 < H) : (State d k H).Finite := by
  have hp : (1 : ℝ) < 2 ^ H := one_lt_pow₀ (by norm_num) hH.ne'
  refine ((Set.finite_Icc (0 : ℤ) (2 ^ H)).image (fun a : ℤ ↦ (a : ℝ) / (2 ^ H - 1))).subset ?_
  rintro x ⟨⟨hx₀, hx₁⟩, ⟨a, ha⟩, -⟩
  refine ⟨a, ⟨?_, ?_⟩, (div_eq_iff (by linarith)).mpr (by linarith)⟩
  · exact_mod_cast (show (0 : ℝ) ≤ a by rw [← ha]; positivity)
  · exact_mod_cast (show (a : ℝ) ≤ 2 ^ H by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hx₁)])

private def Code (b : ℕ) (c : ℝ) (s : ℤ) (v x : ℝ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ (∀ j, binaryTail w j ∈ Set.Ioo 0 1) ∧
    binaryTail w 0 = v ∧ IntCongr x (c + s * expansionTail b w 0)

private def Edge (b : ℕ) (c : ℝ) (s : ℤ) (v x : ℝ) : Prop :=
  (v = 0 ∧ IntCongr x c) ∨ Code b c s v x

private theorem congr_unique {x x' c : ℝ} (hx : x ∈ Set.Ico 0 1) (hx' : x' ∈ Set.Ico 0 1)
    (h : IntCongr x c) (h' : IntCongr x' c) : x = x' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hx₀', hx₁'⟩ := hx'
  have ha : m < m' + 1 := by exact_mod_cast (show (m : ℝ) < m' + 1 by linarith)
  have hb : m' < m + 1 := by exact_mod_cast (show (m' : ℝ) < m + 1 by linarith)
  have hmm : m = m' := by omega
  rw [hmm] at hm
  linarith

private theorem code_ne_zero {b : ℕ} {c v x : ℝ} {s : ℤ} (h : Code b c s v x) : v ≠ 0 := by
  obtain ⟨w, -, hi, rfl, -⟩ := h
  exact (hi 0).1.ne'

private theorem edge_functional {b : ℕ} {c v x x' : ℝ} {s : ℤ} (hb : 3 ≤ b)
    (hx : x ∈ Set.Ico 0 1) (hx' : x' ∈ Set.Ico 0 1)
    (h : Edge b c s v x) (h' : Edge b c s v x') : x = x' := by
  rcases h with ⟨rfl, hc⟩ | hw
  · rcases h' with ⟨-, hc'⟩ | hw'
    · exact congr_unique hx hx' hc hc'
    · exact False.elim (code_ne_zero hw' rfl)
  · rcases h' with ⟨hv, -⟩ | hw'
    · exact False.elim (code_ne_zero hw hv)
    obtain ⟨w, hw, hi, he, hh⟩ := hw
    obtain ⟨w', hw', hi', he', hh'⟩ := hw'
    have hread := he.trans he'.symm
    have heq : expansionTail b w 0 = expansionTail b w' 0 := by
      rcases lt_trichotomy (expansionTail b w 0) (expansionTail b w' 0) with hl | hh | hr
      · exact False.elim ((binaryTail_lt_of_sparseTail_lt hb hw hw' (Or.inl hi) hl).ne hread)
      · exact hh
      · exact False.elim ((binaryTail_lt_of_sparseTail_lt hb hw' hw (Or.inl hi') hr).ne hread.symm)
    rw [heq] at hh
    exact congr_unique hx hx' hh hh'

private theorem drop_period {k N : ℕ} {s : ℤ} {x c v : ℝ} (hk : 2 ≤ k) (hN : 0 < N)
    (hs : s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1))
    (hx : OnGrid N x) (hc : OnGrid N c) (h : Code (2 ^ k) c s v x) :
    k ∣ N ∧ OnGrid (N / k) v := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨u, hu⟩ := hc
  obtain ⟨w, hw, hi, rfl, q, hq⟩ := h
  apply repeatedDigitGrid_proof k N hk hN w hw hi
  have h' : (2 ^ N - 1) * ((s : ℝ) * expansionTail (2 ^ k) w 0) =
      ((a - u - (2 ^ N - 1) * q : ℤ) : ℝ) := by
    push_cast
    linear_combination ha - hu - ((2 : ℝ) ^ N - 1) * hq
  rcases hs with rfl | rfl
  · refine ⟨a - u - (2 ^ N - 1) * q, ?_⟩
    push_cast at *
    exact h'
  · refine ⟨-(a - u - (2 ^ N - 1) * q), ?_⟩
    push_cast at *
    linarith

private theorem exists_edge {d : ℕ → ℕ} {k H : ℕ} {r : ℚ} {s : ℤ} {c x : ℝ}
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1)
    (hk : 2 ≤ k) (hH : 0 < H) (hs : s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1))
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hg : OnGrid H c) (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hz : (0 : ℝ) ∈ State d k H) (hx : x ∈ State d k H) :
    ∃ v ∈ State d k H, Edge (2 ^ k) c s v x := by
  by_cases hxc : IntCongr x c
  · exact ⟨0, hz, Or.inl ⟨rfl, hxc⟩⟩
  have hb : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨y, hcong, hy⟩ := exists_full_width_predecessor hd hk hs hr hc hx.2.2 hxc
  obtain ⟨w, hw, he⟩ := exists_sparseWord_of_mem_closure (by omega : 2 ≤ 2 ^ k) hd (hy 0).mem_closure
  rw [← he] at hy
  have hwin := binaryTail_mem_Ioo_of_bilateral_sparseTail_image hb hd hw (hy 0)
  have hcode : Code (2 ^ k) c s (binaryTail w 0) x := ⟨w, hw, hwin, rfl, he ▸ hcong⟩
  obtain ⟨hdiv, u, hu⟩ := drop_period hk hH hs hx.2.1 hg hcode
  obtain ⟨z, hz'⟩ := grid_mul_period hu k
  rw [Nat.div_mul_cancel hdiv] at hz'
  refine ⟨_, ⟨⟨(hwin 0).1.le, (hwin 0).2⟩, ⟨z, hz'⟩, ?_⟩, Or.inr hcode⟩
  intro j
  apply (bilateral_binaryTail_image_of_sparseTail_image hb hd hw hi _ (hy j)).mono
  rintro _ ⟨n, ⟨hn, hdiv⟩, rfl⟩
  exact ⟨n, hn, hdiv, 0, by simp⟩

/-- If the sum or difference with the normalized sparse reading is rational, a power of
two times the rational offset is integral. This conclusion uses only the two runs. -/
theorem dyadic_of_full_width_relation {d : ℕ → ℕ} {k : ℕ} {r : ℚ} {s : ℤ}
    (hd : ∀ j, d j ≤ 1) (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0)
    (h₁ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 1) (hk : 2 ≤ k)
    (hs : s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1))
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) :
    ∃ H : ℕ, ∃ a : ℤ, (2 : ℝ) ^ H * r = a := by
  classical
  obtain ⟨H, hH, c, hg, hc⟩ := rationalPhase_proof r
  let S := State d k H
  have hz : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    fun j ↦ bilateral_zero_of_digit_runs hd h₀ h₁ (Nat.mul_pos (pow_pos (by omega) j) hH) _⟩
  have hprev (x : S) : ∃ v : S, Edge (2 ^ k) c s v x := by
    obtain ⟨v, hv, he⟩ := exists_edge hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁) hk hH hs hr hg hc hz
      x.property
    exact ⟨⟨v, hv⟩, he⟩
  let g (x : S) := (hprev x).choose
  have hg' (x : S) : Edge (2 ^ k) c s (g x) x := (hprev x).choose_spec
  have hb : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hinj : Function.Injective g := by
    intro x x' he
    apply Subtype.ext
    have hh := hg' x
    rw [he] at hh
    exact edge_functional hb x.property.1 x'.property.1 hh (hg' x')
  let _ : Finite S := (finite_states hH).to_subtype
  have honto := Finite.surjective_of_injective hinj
  let zero : S := ⟨0, hz⟩
  obtain ⟨cut, hcut⟩ := honto zero
  have hcut' : IntCongr (cut : ℝ) c := by
    have hh := hg' cut
    rw [hcut] at hh
    exact hh.elim (fun h ↦ h.2) (fun h ↦ False.elim (code_ne_zero h rfl))
  suffices hzero : IntCongr 0 c by
    obtain ⟨t, ht⟩ := hzero
    obtain ⟨u, hu⟩ := hc H dvd_rfl le_rfl
    exact ⟨H, u - t, by push_cast; linarith⟩
  by_contra hn
  let P (N : ℕ) := 0 < N ∧ ∀ x : S, OnGrid N x
  have hex : ∃ N, P N := ⟨H, hH, fun x ↦ x.property.2.1⟩
  let N := Nat.find hex
  obtain ⟨hN, hgrid⟩ := Nat.find_spec hex
  have hcgrid : OnGrid N c := onGrid_of_congr (hgrid cut) hcut'
  have hnoncut : Code (2 ^ k) c s (g zero) 0 :=
    (hg' zero).resolve_left (fun h ↦ hn h.2)
  have hdiv := (drop_period hk hN hs (hgrid zero) hcgrid hnoncut).1
  have hq : 0 < N / k := Nat.div_pos (Nat.le_of_dvd hN hdiv) (by omega)
  have hnext : P (N / k) := by
    refine ⟨hq, fun v ↦ ?_⟩
    obtain ⟨x, he⟩ := honto v
    have h := hg' x
    rw [he] at h
    rcases h with ⟨hv, -⟩ | hh
    · exact ⟨0, by rw [hv]; simp⟩
    · exact (drop_period hk hN hs (hgrid x) hcgrid hh).2
  exact (Nat.not_lt_of_ge (Nat.find_min' hex hnext)) (Nat.div_lt_self hN (by omega))

end RokickiConstant.CrossBase.Boundary

#print axioms RokickiConstant.CrossBase.Boundary.dyadic_of_full_width_relation

namespace RokickiConstant.CrossBase

/-- At full width every rational intercept of a binary word with both long runs is dyadic. -/
theorem fullWidthDyadicIntercept_proof : fullWidthDyadicIntercept := by
  intro d k hk hd h₀ h₁ r s hs hr
  exact Boundary.dyadic_of_full_width_relation hd h₀ h₁ hk hs hr

end RokickiConstant.CrossBase
