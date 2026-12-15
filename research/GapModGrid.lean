/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModPrefix

/-! # Local obstruction with prefix divisibility -/

open Finset Filter Real MeasureTheory
namespace RokickiConstant.GapModel
namespace MovingMod
open ErdosPrimeSeries LiftCount

theorem gridBoundLaw_proof : gridBoundLaw := by
  intro Q A ha D m n k q hm hn hq h₀ hp hd hs
  obtain ⟨W,hw,hword⟩ := short_words hn hq ha hs
  let S := numerators n q D ×ˢ W
  let r := A*(log ((n+k:ℕ):ℝ)+1)/2^(n+k)
  let center (z : ℕ × (Fin k → ℕ)) :=
    primeSeries + ((z.1:ℝ)/2^n + (∑ i : Fin k, (z.2 i:ℝ)/2^(n+i.val+1)) -
      ∑ i ∈ range (n+k), term primes i)
  let I (z : ℕ × (Fin k → ℕ)) := Set.Icc (center z-r) (center z+r)
  have hsub : bounded Q A D m ⊆ ⋃ z ∈ S, I z := by
    rintro y ⟨hy,x,hx,ht,hb⟩
    obtain ⟨j,hj,he⟩ := grid_prefix h₀ hp (fun i hi ↦ (hb i hi).2) ht hy
    have hmem := hword x hx fun i ↦
      ⟨(hb _ (by omega)).1,(hb _ (by omega)).2.of_dvd (hd i)⟩
    let z : ℕ × (Fin k → ℕ) := (j,fun i ↦ x (n+i))
    refine Set.mem_iUnion₂.mpr ⟨z,mem_product.mpr ⟨hj,hmem⟩,?_⟩
    have hc : center z = primeSeries + partialRead x (n+k) := by
      unfold center partialRead delta
      rw [sum_sub_distrib,Finset.sum_range_add (term x),he,← Fin.sum_univ_eq_sum_range (fun i ↦ term x (n+i))]
      rfl
    have hb' : |y - primeSeries - partialRead x (n+k)| ≤ r :=
      local_tail ha.le (by omega) (fun i hi ↦ (hb _ (by omega)).1) ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb'
    show center z-r ≤ y ∧ y ≤ center z+r
    rw [hc]; constructor <;> linarith
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le S I)).trans ?_
  have hi (z) : volume (I z) = ENNReal.ofReal (2*r) := by
    unfold I; rw [volume_Icc]; congr 1; ring
  simp only [hi,sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc : (S.card:ℝ) ≤ ((D:ℝ)+1)*2^n/q*(5/3:ℝ)^k := by
    unfold S
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (numerators_bound hq h₀) hw (by positivity) (by positivity)
  have hr : 0 ≤ r := by
    have := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+k) : (1:ℝ) ≤ ↑(n+k:ℕ))
    unfold r; positivity
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*r)).trans_eq ?_
  unfold r
  rw [pow_add,Nat.cast_add,show (5/6:ℝ) = (5/3)/2 by norm_num]
  conv_rhs => rw [div_pow]
  field_simp

end MovingMod

end RokickiConstant.GapModel
