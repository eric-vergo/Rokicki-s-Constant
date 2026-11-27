/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateral
import RokickiConstant.General.Decoding

/-! # Compression of bilateral limits of sparse digit words -/

open Function Real

namespace RokickiConstant.CrossBase

private theorem sparseTail_mem_Icc_half {b : ℕ} (hb : 3 ≤ b) {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (n : ℕ) : expansionTail b d n ∈ Set.Icc 0 (1 / 2) := by
  have hh (j : ℕ) : 2 * d j < b := by have := hd j; omega
  have hu := (expansionTail_mem_Icc (by omega : 2 ≤ b) hh n).2
  have he : expansionTail b (fun j ↦ 2 * d j) n = 2 * expansionTail b d n := by
    rw [expansionTail, expansionTail, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    push_cast
    ring
  exact ⟨tsum_nonneg fun _ ↦ by positivity, by linarith⟩

private theorem tail_order_of_first_diff {b : ℕ} (hb : 3 ≤ b) {f g : ℕ → ℕ}
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1)
    (hint : (∀ j, binaryTail f j ∈ Set.Ioo 0 1) ∨ (∀ j, binaryTail g j ∈ Set.Ioo 0 1))
    {n L : ℕ} (heq : ∀ j < L, f (n + j) = g (n + j))
    (hlt : f (n + L) < g (n + L)) :
    expansionTail b f n < expansionTail b g n ∧ binaryTail f n < binaryTail g n := by
  have hbf : ∀ j, f j < b := fun j ↦ (hf j).trans_lt (by omega)
  have hbg : ∀ j, g j < b := fun j ↦ (hg j).trans_lt (by omega)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  induction L generalizing n with
  | zero =>
    simp only [Nat.add_zero] at hlt
    have hd : (f n : ℝ) + 1 ≤ g n := by exact_mod_cast hlt
    have hyf := sparseTail_mem_Icc_half hb hf (n + 1)
    have hyg := sparseTail_mem_Icc_half hb hg (n + 1)
    have hxf := binaryTail_mem_Icc hf (n + 1)
    have hxg := binaryTail_mem_Icc hg (n + 1)
    have hy : (b : ℝ) * (expansionTail b g n - expansionTail b f n) > 0 := by
      linarith [hyf.2, hyg.1, expansionTail_succ (by omega) hbf n,
        expansionTail_succ (by omega) hbg n]
    refine ⟨sub_pos.mp ((mul_pos_iff_of_pos_left hbpos).mp hy), ?_⟩
    rcases hint with h | h
    · linarith [(h (n + 1)).2, hxg.1, binaryTail_succ hf n, binaryTail_succ hg n]
    · linarith [hxf.2, (h (n + 1)).1, binaryTail_succ hf n, binaryTail_succ hg n]
  | succ L ih =>
    have hhead : f n = g n := by simpa using heq 0 (by omega)
    have hrest : ∀ j < L, f (n + 1 + j) = g (n + 1 + j) := by
      intro j hj
      convert heq (j + 1) (by omega) using 2 <;> omega
    obtain ⟨hy, hx⟩ := ih hrest (by convert hlt using 2 <;> omega)
    rw [expansionTail_succ (by omega) hbf, expansionTail_succ (by omega) hbg, hhead] at hy
    rw [binaryTail_succ hf, binaryTail_succ hg, hhead] at hx
    exact ⟨lt_of_mul_lt_mul_left (by linarith : (b : ℝ) * expansionTail b f n <
      b * expansionTail b g n) hbpos.le, by linarith⟩

/-- Sparse and binary readings have the same strict order when one binary word has all tails
in the open unit interval. This condition excludes the two binary readings of a dyadic point. -/
theorem binaryTail_lt_of_sparseTail_lt {b : ℕ} (hb : 3 ≤ b) {f g : ℕ → ℕ}
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1)
    (hint : (∀ j, binaryTail f j ∈ Set.Ioo 0 1) ∨ (∀ j, binaryTail g j ∈ Set.Ioo 0 1))
    {n : ℕ} (h : expansionTail b f n < expansionTail b g n) :
    binaryTail f n < binaryTail g n := by
  classical
  have hne : ∃ j, f (n + j) ≠ g (n + j) := by
    by_contra! hh
    exact h.ne (tsum_congr fun j ↦ by rw [hh j])
  let j := Nat.find hne
  have hj := Nat.find_spec hne
  have heq : ∀ i < j, f (n + i) = g (n + i) := fun i hi ↦ not_not.mp (Nat.find_min hne hi)
  rcases lt_or_gt_of_ne hj with hfg | hgf
  · exact (tail_order_of_first_diff hb hf hg hint heq hfg).2
  · exact False.elim (h.asymm (tail_order_of_first_diff hb hg hf hint.symm
      (fun i hi ↦ (heq i hi).symm) hgf).1)

/-- Sparse tails close at scale `b ^ (-L)` have binary readings within `2 ^ (-L)`. -/
theorem binaryTail_close_of_sparseTail_close {b : ℕ} (hb : 3 ≤ b) {f g : ℕ → ℕ}
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1) (L n : ℕ)
    (h : |expansionTail b f n - expansionTail b g n| < (2 * (b : ℝ) ^ L)⁻¹) :
    |binaryTail f n - binaryTail g n| ≤ ((2 : ℝ) ^ L)⁻¹ := by
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hbf : ∀ j, f j < b := fun j ↦ (hf j).trans_lt (by omega)
  have hbg : ∀ j, g j < b := fun j ↦ (hg j).trans_lt (by omega)
  induction L generalizing n with
  | zero =>
    have hxf := binaryTail_mem_Icc hf n
    have hxg := binaryTail_mem_Icc hg n
    rw [pow_zero, inv_one, abs_le]
    exact ⟨by linarith [hxf.1, hxg.2], by linarith [hxf.2, hxg.1]⟩
  | succ L ih =>
    have hscaled : |(b : ℝ) * (expansionTail b f n - expansionTail b g n)| <
        (2 * (b : ℝ) ^ L)⁻¹ := by
      rw [abs_mul, abs_of_pos hbpos, mul_comm (b : ℝ), ← lt_div_iff₀ hbpos]
      simpa only [pow_succ, ← mul_assoc, mul_inv_rev, div_eq_inv_mul] using h
    have hsmall : |(b : ℝ) * (expansionTail b f n - expansionTail b g n)| < 1 / 2 := by
      refine hscaled.trans_le ?_
      have hp : (1 : ℝ) ≤ (b : ℝ) ^ L := one_le_pow₀ (by linarith)
      rw [inv_eq_one_div]
      gcongr
      linarith
    have hyf := expansionTail_succ (by omega) hbf n
    have hyg := expansionTail_succ (by omega) hbg n
    have hhead : f n = g n := by
      by_contra hne
      have h₁ := sparseTail_mem_Icc_half hb hf (n + 1)
      have h₂ := sparseTail_mem_Icc_half hb hg (n + 1)
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hsmall
      rcases lt_or_gt_of_ne hne with hfg | hgf
      · have : (f n : ℝ) + 1 ≤ g n := by exact_mod_cast hfg
        linarith [h₁.2, h₂.1]
      · have : (g n : ℝ) + 1 ≤ f n := by exact_mod_cast hgf
        linarith [h₁.1, h₂.2]
    have hstep : expansionTail b f (n + 1) - expansionTail b g (n + 1) =
        (b : ℝ) * (expansionTail b f n - expansionTail b g n) := by
      rw [hyf, hyg, hhead]
      ring
    have hn := ih (n + 1) (by rwa [hstep])
    have hxstep : binaryTail f (n + 1) - binaryTail g (n + 1) =
        2 * (binaryTail f n - binaryTail g n) := by
      rw [binaryTail_succ hf, binaryTail_succ hg, hhead]
      ring
    rw [hxstep, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hn
    rw [pow_succ, mul_inv_rev, ← div_eq_inv_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simpa [mul_comm] using hn

/-- Bilateral sparse limits transfer to binary readings. The approximating words must have
both digits arbitrarily far out, while the limiting word may be arbitrary. -/
theorem bilateral_binaryTail_of_sparseTail {ι : Type*} {b : ℕ} (hb : 3 ≤ b)
    (f : ι → ℕ → ℕ) (g : ℕ → ℕ) (hf : ∀ i j, f i j ≤ 1) (hg : ∀ j, g j ≤ 1)
    (hint : ∀ i j, binaryTail (f i) j ∈ Set.Ioo 0 1)
    (h : Bilateral (Set.range fun i ↦ expansionTail b (f i) 0) (expansionTail b g 0)) :
    Bilateral (Set.range fun i ↦ binaryTail (f i) 0) (binaryTail g 0) := by
  intro e he
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt e⁻¹ (by norm_num : (1 : ℝ) < 2)
  have hsmall : ((2 : ℝ) ^ L)⁻¹ < e := by
    rwa [inv_lt_comm₀ (by positivity) he]
  obtain ⟨⟨_, ⟨i, rfl⟩, hil, hir⟩, ⟨_, ⟨j, rfl⟩, hjl, hjr⟩⟩ :=
    h ((2 * (b : ℝ) ^ L)⁻¹) (by positivity : 0 < (2 * (b : ℝ) ^ L)⁻¹)
  have hi := binaryTail_lt_of_sparseTail_lt hb (hf i) hg (Or.inl (hint i)) hir
  have hj := binaryTail_lt_of_sparseTail_lt hb hg (hf j) (Or.inr (hint j)) hjl
  have hci := binaryTail_close_of_sparseTail_close hb (hf i) hg L 0
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hcj := binaryTail_close_of_sparseTail_close hb hg (hf j) L 0
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact ⟨⟨_, Set.mem_range_self _, by linarith [(abs_le.mp hci).1], hi⟩,
    ⟨_, Set.mem_range_self _, hj, by linarith [(abs_le.mp hcj).1]⟩⟩

/-- The transfer also applies to the tails of a single word at any chosen set of indices. -/
theorem bilateral_binaryTail_image_of_sparseTail_image {b : ℕ} (hb : 3 ≤ b)
    {d g : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (hg : ∀ j, g j ≤ 1)
    (hint : ∀ j, binaryTail d j ∈ Set.Ioo 0 1) (I : Set ℕ)
    (h : Bilateral (expansionTail b d '' I) (expansionTail b g 0)) :
    Bilateral (binaryTail d '' I) (binaryTail g 0) := by
  let f (i : I) (j : ℕ) := d (i + j)
  have hy (i : I) : expansionTail b (f i) 0 = expansionTail b d i := by
    simp [expansionTail, f]
  have hx (i : I) (j : ℕ) : binaryTail (f i) j = binaryTail d (i + j) := by
    simp [binaryTail, f, Nat.add_assoc]
  have hyI : Set.range (fun i ↦ expansionTail b (f i) 0) = expansionTail b d '' I := by
    simp only [hy]
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.property, hi⟩, fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, hi⟩, hxi⟩⟩
  have hxI : Set.range (fun i ↦ binaryTail (f i) 0) = binaryTail d '' I := by
    simp only [hx, Nat.add_zero]
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.property, hi⟩, fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, hi⟩, hxi⟩⟩
  rw [← hyI] at h
  rw [← hxI]
  exact bilateral_binaryTail_of_sparseTail hb f g (fun _ _ ↦ hd _) hg
    (fun i j ↦ by rw [hx]; exact hint _) h

/-- A periodic binary word with an interior reading has interior readings at every shift. -/
theorem binaryTail_mem_Ioo_of_periodic {H : ℕ} (hH : 0 < H) {f : ℕ → ℕ}
    (hf : ∀ j, f j ≤ 1) (hp : Periodic f H) (h : binaryTail f 0 ∈ Set.Ioo 0 1) (n : ℕ) :
    binaryTail f n ∈ Set.Ioo 0 1 := by
  have hn : n ≤ n * H := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ H by omega)
  have hconst {c : ℕ} (hc : ∀ j, f (n + j) = c) (j : ℕ) : f j = c := by
    have hshift : n + (j + n * H - n) = j + n * H := by omega
    have hperiod : f (j + n * H) = f j := by simpa using (hp.nat_mul n) j
    rw [← hperiod, ← hshift, hc]
  have hbounds := binaryTail_mem_Icc hf n
  constructor
  · refine lt_of_le_of_ne hbounds.1 fun heq ↦ h.1.ne ?_
    symm
    apply (binaryTail_eq_zero_iff hf).mpr
    simpa using hconst ((binaryTail_eq_zero_iff hf).mp heq.symm)
  · refine lt_of_le_of_ne hbounds.2 fun heq ↦ h.2.ne ?_
    apply (binaryTail_eq_one_iff hf).mpr
    simpa using hconst ((binaryTail_eq_one_iff hf).mp heq)

/-- For a periodic word with an interior binary reading, that reading determines its sparse
value among all words on the binary alphabet. -/
theorem sparseTail_eq_of_binaryTail_eq_of_periodic {b H : ℕ} (hb : 3 ≤ b) (hH : 0 < H)
    {f g : ℕ → ℕ} (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1) (hp : Periodic f H)
    (h : binaryTail f 0 ∈ Set.Ioo 0 1) (heq : binaryTail f 0 = binaryTail g 0) :
    expansionTail b f 0 = expansionTail b g 0 := by
  have hint := binaryTail_mem_Ioo_of_periodic hH hf hp h
  rcases lt_trichotomy (expansionTail b f 0) (expansionTail b g 0) with hfg | hfg | hgf
  · exact False.elim ((binaryTail_lt_of_sparseTail_lt hb hf hg (Or.inl hint) hfg).ne heq)
  · exact hfg
  · exact False.elim ((binaryTail_lt_of_sparseTail_lt hb hg hf (Or.inr hint) hgf).ne heq.symm)

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.bilateral_binaryTail_of_sparseTail
#print axioms RokickiConstant.CrossBase.bilateral_binaryTail_image_of_sparseTail_image
#print axioms RokickiConstant.CrossBase.sparseTail_eq_of_binaryTail_eq_of_periodic
