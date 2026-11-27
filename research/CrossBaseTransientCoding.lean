/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateral
import research.CrossBaseRelations
import research.CrossBaseSparseCoding

/-! # Bilateral sparse limits and periodic tails after a finite prefix -/

open Function

namespace RokickiConstant.CrossBase

/-- A binary word whose sparse reading is a bilateral limit of sparse readings has
interior binary tails at every index. -/
def bilateralSparseLimitsHaveInteriorTails : Prop :=
  ∀ (b : ℕ), 3 ≤ b → ∀ (w : ℕ → ℕ), (∀ j, w j ≤ 1) →
    Bilateral (Set.range fun d : {d : ℕ → ℕ // ∀ j, d j ≤ 1} ↦ expansionTail b d.1 0)
      (expansionTail b w 0) →
    ∀ n, binaryTail w n ∈ Set.Ioo 0 1

/-- A sparse grid point with a finite preperiod has a binary reading on the grid with
the same preperiod and period. -/
def sparsePreperiodGrid : Prop :=
  ∀ b H L : ℕ, 3 ≤ b → 0 < H → ∀ (w : ℕ → ℕ), (∀ j, w j ≤ 1) →
    (∃ z : ℤ, ((b : ℝ) ^ H - 1) * ((b : ℝ) ^ L * expansionTail b w 0) = z) →
    Periodic (fun j ↦ w (L + j)) H ∧
      ∃ a : ℤ, ((2 : ℝ) ^ H - 1) * ((2 : ℝ) ^ L * binaryTail w 0) = a

private theorem scaled_sparseTail {b : ℕ} (hb : 2 ≤ b) (d : ℕ → ℕ) (n : ℕ) :
    expansionTail b (fun j ↦ (b - 1) * d j) n = ((b : ℝ) - 1) * expansionTail b d n := by
  rw [expansionTail, expansionTail, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_div_assoc]

private theorem sparseTail_prefix {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (n : ℕ) :
    ∃ a : ℤ, (b : ℝ) ^ n * expansionTail b d 0 - expansionTail b d n = (a : ℝ) := by
  refine ⟨∑ j ∈ Finset.range n, (d j : ℤ) * (b : ℤ) ^ (n - 1 - j), ?_⟩
  push_cast
  rw [expansionTail_zero]
  exact pow_mul_tsum_sub_expansionTail hb (fun j ↦ (hd j).trans_lt (by omega)) n

private theorem sparseTail_interior_of_bilateral {b : ℕ} (hb : 3 ≤ b) {w : ℕ → ℕ}
    (hw : ∀ j, w j ≤ 1)
    (h : Bilateral (Set.range fun d : {d : ℕ → ℕ // ∀ j, d j ≤ 1} ↦ expansionTail b d.1 0)
      (expansionTail b w 0)) (n : ℕ) :
    expansionTail b w n ∈ Set.Ioo 0 (1 / ((b : ℝ) - 1)) := by
  let D := (b : ℝ) ^ n
  let U := 1 / ((b : ℝ) - 1)
  let S := Set.range fun d : {d : ℕ → ℕ // ∀ j, d j ≤ 1} ↦ expansionTail b d.1 n
  have hD : 0 < D := by dsimp [D]; positivity
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hU : U < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hS : S ⊆ Set.Icc 0 U := by
    rintro _ ⟨d, rfl⟩
    exact expansionTail_binary_mem_Icc (by omega) d.property _
  have hshift : Bilateral {z | ∃ a : ℤ, z - a ∈ S} (D * expansionTail b w 0) := by
    intro e he
    obtain ⟨⟨_, ⟨l, rfl⟩, hll, hlr⟩, ⟨_, ⟨r, rfl⟩, hrl, hrr⟩⟩ :=
      h (e / D) (div_pos he hD)
    have hwitness (d : {d : ℕ → ℕ // ∀ j, d j ≤ 1}) :
        ∃ a : ℤ, D * expansionTail b d.1 0 - a ∈ S := by
      obtain ⟨a, ha⟩ := sparseTail_prefix (b := b) (by omega) d.property n
      refine ⟨a, d, ?_⟩
      dsimp [D]
      linarith
    have hll' := (lt_div_iff₀' hD).mp
      (show expansionTail b w 0 - expansionTail b l.1 0 < e / D by linarith)
    have hrr' := (lt_div_iff₀' hD).mp
      (show expansionTail b r.1 0 - expansionTail b w 0 < e / D by linarith)
    exact ⟨⟨_, hwitness l, by linarith, mul_lt_mul_of_pos_left hlr hD⟩,
      ⟨_, hwitness r, mul_lt_mul_of_pos_left hrl hD, by linarith⟩⟩
  obtain ⟨a, ⟨ha, -⟩, -⟩ :=
    bilateralLift_proof S 0 U (D * expansionTail b w 0) hS (by rwa [sub_zero]) hshift
  obtain ⟨p, hp⟩ := sparseTail_prefix (b := b) (by omega) hw n
  have hp' : D * expansionTail b w 0 - (p : ℝ) = expansionTail b w n := by
    dsimp [D]
    linarith
  have hP : expansionTail b w n ∈ Set.Icc 0 U := expansionTail_binary_mem_Icc (by omega) hw n
  obtain ⟨ha₀, ha₁⟩ := ha
  have hap : a < p + 1 := by
    exact_mod_cast (show (a : ℝ) < p + 1 by linarith [hP.1, hP.2])
  have hpa : p < a + 1 := by
    exact_mod_cast (show (p : ℝ) < a + 1 by linarith [hP.1, hP.2])
  have hap' : a = p := by omega
  rw [← hp', ← hap']
  exact ⟨ha₀, ha₁⟩

/-- Bilateral approximation in the sparse base excludes constant tails of either digit. -/
theorem bilateralSparseLimitsHaveInteriorTails_proof : bilateralSparseLimitsHaveInteriorTails := by
  intro b hb w hw h n
  have hy := sparseTail_interior_of_bilateral hb hw h n
  have hx := binaryTail_mem_Icc hw n
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro he
    have hz := (binaryTail_eq_zero_iff hw).mp he.symm
    have : expansionTail b w n = 0 := (expansionTail_eq_zero_iff (by omega)
      (fun j ↦ (hw j).trans_lt (by omega))).mpr hz
    exact hy.1.ne this.symm
  · intro he
    have ho := (binaryTail_eq_one_iff hw).mp he
    have hs (j : ℕ) : (b - 1) * w j < b := by
      have h := Nat.mul_le_mul_left (b - 1) (hw j)
      omega
    have hone := (expansionTail_eq_one_iff (by omega) hs (n := n)).mpr
      (fun j ↦ by simp [ho j])
    have hb' : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
    rw [scaled_sparseTail (by omega)] at hone
    have heq : expansionTail b w n = 1 / ((b : ℝ) - 1) :=
      (eq_div_iff (sub_ne_zero.mpr hb'.ne')).mpr (by linarith)
    exact hy.2.ne heq

/-- The same conclusion holds if the approximating sparse tails are taken from a single
digit word at a prescribed set of indices. -/
theorem binaryTail_mem_Ioo_of_bilateral_sparseTail_image {b : ℕ} (hb : 3 ≤ b)
    {d w : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (hw : ∀ j, w j ≤ 1) {I : Set ℕ}
    (h : Bilateral (expansionTail b d '' I) (expansionTail b w 0)) :
    ∀ n, binaryTail w n ∈ Set.Ioo 0 1 := by
  apply bilateralSparseLimitsHaveInteriorTails_proof b hb w hw
  intro e he
  obtain ⟨⟨_, ⟨l, -, rfl⟩, hll, hlr⟩, ⟨_, ⟨r, -, rfl⟩, hrl, hrr⟩⟩ := h e he
  have hmem (n : ℕ) : expansionTail b d n ∈
      Set.range (fun f : {f : ℕ → ℕ // ∀ j, f j ≤ 1} ↦ expansionTail b f.1 0) := by
    refine ⟨⟨fun j ↦ d (n + j), fun j ↦ hd _⟩, ?_⟩
    simp [expansionTail]
  exact ⟨⟨_, hmem l, hll, hlr⟩, ⟨_, hmem r, hrl, hrr⟩⟩

/-- A finite preperiod in the sparse grid transfers to the same preperiod in the binary grid. -/
theorem sparsePreperiodGrid_proof : sparsePreperiodGrid := by
  intro b H L hb hH w hw h
  let f (j : ℕ) := w (L + j)
  have hf (j : ℕ) : f j ≤ 1 := hw _
  have hy : expansionTail b f 0 = expansionTail b w L := by simp [expansionTail, f]
  obtain ⟨p, hp⟩ := sparseTail_prefix (b := b) (by omega) hw L
  obtain ⟨z, hz⟩ := h
  have hgrid : ((b : ℝ) ^ H - 1) * expansionTail b f 0 = (z - ((b : ℤ) ^ H - 1) * p : ℤ) := by
    rw [hy]
    push_cast
    linear_combination hz - ((b : ℝ) ^ H - 1) * hp
  have hper := sparseWord_periodic_of_grid hb hH hf hgrid
  obtain ⟨a, ha⟩ := binaryTail_grid_of_periodic hf hper
  have hx : binaryTail f 0 = binaryTail w L := by simp [binaryTail, f]
  rw [hx] at ha
  let P : ℤ := ∑ j ∈ Finset.range L, (w j : ℤ) * (2 : ℤ) ^ (L - 1 - j)
  have hP : (2 : ℝ) ^ L * binaryTail w 0 - binaryTail w L = (P : ℝ) := by
    simpa [P, binaryTail_zero] using two_pow_mul_tsum_sub_binaryTail hw L
  refine ⟨hper, (a : ℤ) + ((2 : ℤ) ^ H - 1) * P, ?_⟩
  push_cast
  linear_combination ha + ((2 : ℝ) ^ H - 1) * hP

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.binaryTail_mem_Ioo_of_bilateral_sparseTail_image
#print axioms RokickiConstant.CrossBase.sparsePreperiodGrid_proof
