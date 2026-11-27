/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSparseDenominator
import research.CrossBaseWidePredecessor
import research.CrossBaseCycleGrowth
import research.CrossBaseFiniteStates

/-! # A zero-returning cycle for signed odd multipliers of arbitrary size -/

namespace RokickiConstant.CrossBase.Wide

private def State (d : ℕ → ℕ) (k H : ℕ) (u : ℝ × Bool) : Prop :=
  (if u.2 then u.1 ∈ Set.Ico 0 1 else u.1 ∈ Set.Ioc 0 1) ∧
  (∃ a : ℤ, (2 ^ H - 1) * u.1 = a) ∧
  ∀ j : ℕ, OneSided u.2 (binaryTail d '' positivePhase (k ^ j * H)) u.1

private theorem finite_states {d : ℕ → ℕ} {k H : ℕ} (hH : 0 < H) :
    {u | State d k H u}.Finite := by
  have hp : (1 : ℝ) < 2 ^ H := one_lt_pow₀ (by norm_num) hH.ne'
  have hfin := (Set.finite_Icc (0 : ℤ) (2 ^ H)).image (fun a : ℤ ↦ (a : ℝ) / (2 ^ H - 1))
  apply (hfin.prod (Set.finite_univ (α := Bool))).subset
  rintro ⟨x, p⟩ ⟨hp', ⟨a, ha⟩, -⟩
  have hxx : x ∈ Set.Icc 0 1 := by
    cases p
    · exact ⟨hp'.1.le, hp'.2⟩
    · exact ⟨hp'.1, hp'.2.le⟩
  refine ⟨⟨a, ⟨?_, ?_⟩, (div_eq_iff (by linarith : (2 : ℝ) ^ H - 1 ≠ 0)).mpr (by linarith)⟩,
    Set.mem_univ _⟩
  · exact_mod_cast (show (0 : ℝ) ≤ a by
    rw [← ha]
    exact mul_nonneg (sub_nonneg.mpr hp.le) hxx.1)
  · exact_mod_cast (show (a : ℝ) ≤ 2 ^ H by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hxx.2)])

private def Edge (k H : ℕ) (s : ℤ) (c : ℝ) (v x : ℝ × Bool) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Function.Periodic w H ∧ binaryTail w 0 = v.1 ∧
    IntCongr x.1 (c + s * expansionTail (2 ^ k) w 0) ∧
    x.2 = (if 0 < s then v.2 else !v.2)

private theorem exists_edge {d : ℕ → ℕ} {k H m u : ℕ} {s : ℤ} {r : ℚ} {c : ℝ}
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1) (hk : 2 ≤ k)
    (hH : 0 < H) (hm : 0 < m) (hu : u < k)
    (hs : s = (m : ℤ) * 2 ^ u ∨ s = -((m : ℤ) * 2 ^ u)) (hM : m ∣ 2 ^ H - 1)
    (hgrid : ∃ a : ℤ, (2 ^ H - 1) * c = a)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (x : ℝ × Bool) (hx : State d k H x) :
    ∃ v, State d k H v ∧ Edge k H s c v x := by
  have hmn : (m : ℤ) * 2 ^ u ≠ 0 := by positivity
  have hs' : s ≠ 0 := hs.elim (fun h ↦ h ▸ hmn) (fun h ↦ h ▸ neg_ne_zero.mpr hmn)
  have hb : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hdeep : deepOneSided x.2 d k H x.1 := by
    intro j
    apply (hx.2.2 j).mono
    rintro _ ⟨n, ⟨hle, hdvd⟩, rfl⟩
    exact ⟨n, hle, hdvd, 0, by simp⟩
  obtain ⟨y, hxy, hy⟩ := exists_oneSided_sparse_predecessor hd hk hs' hr hc hdeep
  obtain ⟨w, hw, rfl⟩ :=
    exists_sparseWord_of_mem_closure (by omega : 2 ≤ 2 ^ k) hd (hy 0).mem_closure
  let M := 2 ^ H - 1
  have hMr : (M : ℝ) = 2 ^ H - 1 := by
    dsimp [M]; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  obtain ⟨A, hA⟩ := hx.2.1
  obtain ⟨C, hC⟩ := hgrid
  obtain ⟨q, hq⟩ := hxy
  let z : ℤ := A - C - ((2 : ℤ) ^ H - 1) * q
  have hU : (M : ℝ) * (s * expansionTail (2 ^ k) w 0) = z := by
    rw [hMr]; dsimp [z]; push_cast
    linear_combination hA - hC - ((2 : ℝ) ^ H - 1) * hq
  have hW : Function.Periodic w H := by
    apply periodic_of_residual_grid hk hH hm hu hM hw
    rw [hMr] at hU
    rcases hs with rfl | rfl
    · exact ⟨z, by push_cast at *; linear_combination hU⟩
    · exact ⟨-z, by push_cast at *; linear_combination -hU⟩
  let p := if 0 < (s : ℝ) then x.2 else !x.2
  have hside (j : ℕ) := (hy j).binaryTail_image (by omega : 3 ≤ 2 ^ k) hd hw hi
  have hbounds := binaryTail_mem_Icc hw 0
  have hhalf : (if p then binaryTail w 0 ∈ Set.Ico 0 1 else binaryTail w 0 ∈ Set.Ioc 0 1) := by
    obtain ⟨_, ⟨n, -, rfl⟩, -, h⟩ := hside 0 1 one_pos
    change (if p then _ else _) at h
    cases hp : p <;> simp [hp] at *
    · exact ⟨(hi n).1.trans h, hbounds.2⟩
    · exact ⟨hbounds.1, h.trans (hi n).2⟩
  obtain ⟨a, ha⟩ := binaryTail_grid_of_periodic hw hW
  refine ⟨(binaryTail w 0, p), ⟨hhalf, ⟨a, by simpa using ha⟩, hside⟩,
    w, hw, hW, rfl, ⟨q, hq⟩, ?_⟩
  by_cases hpos : 0 < s
  · have hpos' : 0 < (s : ℝ) := by exact_mod_cast hpos
    simp [p, hpos, hpos']
  · have hpos' : ¬ 0 < (s : ℝ) := by exact_mod_cast hpos
    simp [p, hpos, hpos']

private theorem sparse_eq_of_binary_eq {b H : ℕ} (hb : 3 ≤ b) (hH : 0 < H)
    {w w' : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) (hw' : ∀ i, w' i ≤ 1) (hp : Function.Periodic w H)
    (he : binaryTail w 0 = binaryTail w' 0) : expansionTail b w 0 = expansionTail b w' 0 := by
  by_cases hz : binaryTail w 0 = 0
  · have h₁ := (binaryTail_eq_zero_iff hw).mp hz
    have h₂ := (binaryTail_eq_zero_iff hw').mp (he ▸ hz)
    have : w = w' := funext fun j ↦ by simpa using (h₁ j).trans (h₂ j).symm
    rw [this]
  by_cases ho : binaryTail w 0 = 1
  · have h₁ := (binaryTail_eq_one_iff hw).mp ho
    have h₂ := (binaryTail_eq_one_iff hw').mp (he ▸ ho)
    have : w = w' := funext fun j ↦ by simpa using (h₁ j).trans (h₂ j).symm
    rw [this]
  have h := binaryTail_mem_Icc hw 0
  exact sparseTail_eq_of_binaryTail_eq_of_periodic hb hH hw hw' hp
    ⟨lt_of_le_of_ne h.1 (Ne.symm hz), lt_of_le_of_ne h.2 ho⟩ he

private theorem edge_functional {d : ℕ → ℕ} {k H : ℕ} {s : ℤ} {c : ℝ} (hk : 2 ≤ k)
    (hH : 0 < H) {v x x' : ℝ × Bool} (hx : State d k H x) (hx' : State d k H x')
    (h : Edge k H s c v x) (h' : Edge k H s c v x') : x = x' := by
  obtain ⟨w, hw, hW, hb, ⟨q, hq⟩, hside⟩ := h
  obtain ⟨w', hw', -, hb', ⟨q', hq'⟩, hside'⟩ := h'
  have hbase : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have he := sparse_eq_of_binary_eq hbase hH hw hw' hW (hb.trans hb'.symm)
  rw [he] at hq
  have hp := hside.trans hside'.symm
  apply Prod.ext _ hp
  suffices hi : q = q' by rw [hi] at hq; linarith
  obtain ⟨hx, -⟩ := hx
  obtain ⟨hx', -⟩ := hx'
  rw [hp] at hx
  have hlt : -1 < ((q - q' : ℤ) : ℝ) ∧ ((q - q' : ℤ) : ℝ) < 1 := by
    cases hp' : x'.2 <;> simp [hp', Set.mem_Ico, Set.mem_Ioc] at hx hx' <;> push_cast <;>
      constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have hlo : -1 < q - q' := by exact_mod_cast hlt.1
  have hhi : q - q' < 1 := by exact_mod_cast hlt.2
  omega

private theorem zero_state {d : ℕ → ℕ} {k H : ℕ} (hk : 2 ≤ k) (hH : 0 < H)
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1)
    (hrun : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0) : State d k H (0, true) := by
  refine ⟨by simp, ⟨0, by simp⟩, ?_⟩
  intro j ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow, ← one_div] at hL
  let D := k ^ j * H
  obtain ⟨n, hn, hn', hw⟩ := exists_aligned_run hrun (H := D)
    (Nat.mul_pos (pow_pos (by omega) _) hH) D L
  refine ⟨_, ⟨n, ⟨hn, hn'⟩, rfl⟩, ?_, (hi n).1⟩
  simpa [abs_of_pos (hi n).1] using (binaryTail_le_one_div_two_pow hd hw).trans_lt hL

/-- Each nonzero signed slope for which the multiplier divides the phase grid has a
zero-returning cycle of periodic words, assuming a rational intercept relation. -/
theorem exists_signedPrefixCycle_residual {d : ℕ → ℕ} {k H m u : ℕ} {s : ℤ} {r : ℚ} {c : ℝ}
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1)
    (hrun : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0) (hk : 2 ≤ k)
    (hH : 0 < H) (hm : 0 < m) (hu : u < k)
    (hs : s = (m : ℤ) * 2 ^ u ∨ s = -((m : ℤ) * 2 ^ u)) (hM : m ∣ 2 ^ H - 1)
    (hgrid : ∃ a : ℤ, (2 ^ H - 1) * c = a)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) :
    ∃ p > 0, Nonempty (SignedPrefixCycle k H p s c) := by
  classical
  let S := {u : ℝ × Bool // State d k H u}
  let _ : Finite S := (finite_states (d := d) (k := k) hH).to_subtype
  have prev (x : S) : ∃ v : S, Edge k H s c v x := by
    obtain ⟨v, hv, he⟩ := exists_edge hd hi hk hH hm hu hs hM hgrid hc hr x x.property
    exact ⟨⟨v, hv⟩, he⟩
  let g (x : S) := (prev x).choose
  have hg (x : S) : Edge k H s c (g x) x := (prev x).choose_spec
  have hinj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    have hh := hg x
    rw [he] at hh
    exact edge_functional hk hH x.property y.property hh (hg y)
  let E := Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩
  let z : S := ⟨(0, true), zero_state hk hH hd hi hrun⟩
  let u (t : ℕ) := E.symm^[t] z
  obtain ⟨p, hp, hreturn⟩ := E.symm.injective.mem_periodicPts z
  have hsucc (t : ℕ) : g (u (t + 1)) = u t := by
    change E (E.symm^[(t + 1)] z) = _
    rw [Function.iterate_succ_apply', E.apply_symm_apply]
  have hedge (t : ℕ) : Edge k H s c (u t) (u (t + 1)) := hsucc t ▸ hg (u (t + 1))
  choose w hw hW hval hstep hside using hedge
  refine ⟨p, hp, ⟨⟨w, fun t ↦ (u t).val.2, hw, hW, ?_, ?_, ?_, ?_, hside⟩⟩⟩
  · intro e
    have hret : u (p * e) = z := by
      dsimp [u]; rw [Nat.mul_comm]; exact hreturn.const_mul e
    have hz : binaryTail (w (p * e)) 0 = 0 := by rw [hval, hret]
    funext j
    simpa using (binaryTail_eq_zero_iff (hw _) |>.mp hz) j
  · intro t ht
    rw [hval] at ht
    have h := (u t).property.1
    cases hside : (u t).val.2
    · simp [hside, ht] at h
    · rfl
  · intro t ht
    rw [hval] at ht
    have h := (u t).property.1
    cases hside : (u t).val.2
    · rfl
    · simp [hside, ht] at h
  · intro t
    rw [hval]
    exact hstep t

/-- Each nonzero signed slope for which the multiplier divides the phase grid has a
zero-returning cycle of periodic words, assuming a rational intercept relation. -/
theorem exists_signedPrefixCycle {d : ℕ → ℕ} {k H m : ℕ} {s : ℤ} {r : ℚ} {c : ℝ}
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1)
    (hrun : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0) (hk : 2 ≤ k)
    (hH : 0 < H) (hm : 0 < m) (hs : s = m ∨ s = -(m : ℤ)) (hM : m ∣ 2 ^ H - 1)
    (hgrid : ∃ a : ℤ, (2 ^ H - 1) * c = a)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) :
    ∃ p > 0, Nonempty (SignedPrefixCycle k H p s c) :=
  exists_signedPrefixCycle_residual hd hi hrun hk hH hm (u := 0) (by omega)
    (by simpa using hs) hM hgrid hc hr

end RokickiConstant.CrossBase.Wide
