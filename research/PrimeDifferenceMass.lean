/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeFactorialMass
import research.PrimeShortTupleTargets

/-! # Charging the large prime factors of all differences at once -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

theorem differenceMassLaw_proof : differenceMassLaw := by
  intro B D Y hB hD hd
  let S := harmonicSupport B.factorial Y
  let P := D.primeFactors.filter (B < ·)
  have hv (n) (hn : n ∈ S) :
      (n:ℝ)⁻¹ ≤ (if n.Coprime D then (n:ℝ)⁻¹ else 0) +
        ∑ p ∈ P, (if p ∣ n then (n:ℝ)⁻¹ else 0) := by
    by_cases hc : n.Coprime D
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_right (sum_nonneg (by intros; split <;> positivity))
    obtain ⟨p,hp,hnp,hdp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hb : B < p := by
      by_contra! he
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hnp,Nat.dvd_factorial hp.pos he⟩
        (mem_filter.mp hn).2
    have hP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdp,hD.ne'⟩,hb⟩
    rw [ite_eq_right hc,zero_add,← sum_filter]
    exact single_le_sum (f := fun j ↦ (n:ℝ)⁻¹) (by intros; positivity)
      (mem_filter.mpr ⟨hP,hnp⟩)
  have h₁ := sum_le_sum hv
  rw [sum_add_distrib,← sum_filter,sum_comm (s := S) (t := P)] at h₁
  have hs : S.filter (fun n ↦ n.Coprime D) = harmonicSupport (B.factorial*D) Y := by
    ext
    simp only [S,harmonicSupport,mem_filter,Nat.coprime_mul_iff_right,and_assoc]
  rw [hs] at h₁
  have hm : 0 ≤ reciprocalMass S := sum_nonneg fun _ _ ↦ by positivity
  have hb := Nat.cast_pos (α := ℝ) |>.mpr hB
  have hp (p) (h : p ∈ P) :
      ∑ n ∈ S, (if p ∣ n then (n:ℝ)⁻¹ else 0) ≤ reciprocalMass S/B := by
    have he := (mem_filter.mp h).2
    rw [← sum_filter]
    refine (reciprocalMass_multiples_le B.factorial Y (hB.trans he)).trans ?_
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hm hb (Nat.cast_le.mpr he.le)
  have h₂ := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h₂
  have h₃ : 2*(P.card:ℝ) ≤ B := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (card_filter_le _ _)).trans hd
  have he := h₁.trans (add_le_add le_rfl h₂)
  change reciprocalMass S ≤ reciprocalMass (harmonicSupport _ _) + _ at he
  have ht : reciprocalMass S ≤ 2*reciprocalMass (harmonicSupport (B.factorial*D) Y) := by
    linarith only [he,(div_le_div_iff₀ hb (by norm_num : (0:ℝ)<2)).mpr
      (show P.card*reciprocalMass S*2 ≤ reciprocalMass S*B by
        linarith only [mul_le_mul_of_nonneg_right h₃ hm])]
  exact (factorialMassLaw_proof B Y hB).trans
    ((mul_le_mul_of_nonneg_left ht hb.le).trans_eq (by ring))

end RokickiConstant.PrimeTupleSelberg
