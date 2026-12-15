/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelTargets

/-! # Integer pulses annihilating all earlier readings -/

open Polynomial Finset
namespace RokickiConstant.GapModel
namespace Channel

/-- Row k controls base k+2, annihilating 2 through k+1. -/
noncomputable def row (k : ℕ) : ℤ[X] := ∏ j ∈ range k, (1 - C ((j:ℤ)+2) * X)

lemma degree_le (k : ℕ) : (row k).natDegree ≤ k := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range k, 1 := by
      refine sum_le_sum fun j _ ↦ (natDegree_sub_le _ _).trans ?_
      exact max_le (by simp) ((natDegree_mul_le).trans (by rw [natDegree_C,natDegree_X]))
    _ = _ := by simp

noncomputable def response (b k : ℕ) : ℝ :=
  (row k).eval₂ (Int.castRingHom ℝ) (b:ℝ)⁻¹

lemma response_eq (b k : ℕ) :
    response b k = ∏ j ∈ range k, (1 - ((j:ℝ)+2) * (b:ℝ)⁻¹) := by
  simp [response,row,eval₂_finsetProd]

lemma zero_earlier {b k : ℕ} (hb : 2 ≤ b) (hk : b < k+2) : response b k = 0 := by
  rw [response_eq]
  apply prod_eq_zero (mem_range.mpr (show b-2 < k by omega))
  rw [Nat.cast_sub hb,Nat.cast_ofNat,sub_add_cancel,mul_inv_cancel₀ (by positivity),sub_self]

lemma positive (k : ℕ) : 0 < response (k+2) k := by
  rw [response_eq]
  apply prod_pos
  intro j hj
  rw [sub_pos,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact_mod_cast Nat.add_lt_add_right (mem_range.mp hj) 2

/-- Stage s uses s+1 rows over a block of square length. -/
def width (s : ℕ) := (s+1)^2

def radix (s : ℕ) := (s+2)^width s

def clip (s : ℕ) (u : ℕ → ℕ) (b : ℕ) := min (u b) (radix s)

/-- Preload just the negative coefficients. This term remains nonnegative
for every clipped digit and has the required signed slope. -/
def stepCost (r : ℤ) (B d : ℕ) := r.toNat*d + (-r).toNat*(B-d)

lemma slope {d B : ℕ} (hd : d ≤ B) (r : ℤ) :
    (stepCost r B d:ℝ) = r*d + (((-r).toNat:ℝ)*B) := by
  unfold stepCost
  push_cast [Nat.cast_sub hd]
  have h : (r.toNat:ℝ) - (-r).toNat = r := by exact_mod_cast (show (r.toNat:ℤ) - (-r).toNat = r by omega)
  linear_combination (d:ℝ)*h

noncomputable def pulse (s : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  ∑ k ∈ range (s+1), stepCost ((row k).coeff i) (radix s) (clip s u (k+2))

noncomputable def budget (s : ℕ) :=
  ∑ i ∈ range (s+1), ∑ k ∈ range (s+1), ((row k).coeff i).natAbs * radix s

lemma pulse_zero {s i : ℕ} (hi : s < i) (u : ℕ → ℕ) : pulse s u i = 0 := by
  refine sum_eq_zero fun k hk ↦ ?_
  have he : (row k).natDegree < i := (degree_le _).trans_lt (by have := mem_range.mp hk; omega)
  simp [coeff_eq_zero_of_natDegree_lt he,stepCost]

lemma pulse_le (s : ℕ) (u : ℕ → ℕ) (i : ℕ) : pulse s u i ≤ budget s := by
  rcases le_or_gt i s with hi|hi
  · refine le_trans ?_ (single_le_sum (s := range (s+1)) (f := fun i ↦
      ∑ k ∈ range (s+1), ((row k).coeff i).natAbs * radix s)
        (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi)))
    apply sum_le_sum
    intro k hk
    generalize (row k).coeff i = r
    unfold stepCost
    have hd : clip s u (k+2) ≤ radix s := min_le_right _ _
    calc
      _ ≤ r.toNat*radix s + (-r).toNat*radix s :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      _ = _ := by rw [← add_mul,show r.toNat+(-r).toNat=r.natAbs by omega]
  rw [pulse_zero hi]
  omega

end Channel

end RokickiConstant.GapModel
