/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassWeightCost
import research.PrimeClassSlopeTargets

/-! # Rational binary slopes as a specialization of real class weights -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Words.Loops

private theorem slope_bounds {a m : ℕ} (ha : 0 < a) (hm : a < m) (u : Fin 2) :
    let v := (a:ℝ)/m - if u = 1 then 1 else 0
    |v| ≤ 1 ∧ 1 ≤ m * |v| := by
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (a:ℝ) + 1 ≤ m := by exact_mod_cast hm
  have h₃ : 0 < (m:ℝ) := by linarith
  have h₄ : 0 ≤ (a:ℝ)/m := by positivity
  have h₅ : (a:ℝ)/m ≤ 1 := (div_le_one h₃).mpr (by linarith)
  dsimp only
  split
  · rw [abs_of_nonpos (by linarith : (a:ℝ)/m - 1 ≤ 0)]
    constructor
    · linarith
    · field_simp; linarith
  · rw [sub_zero,abs_of_nonneg h₄,mul_div_cancel₀ _ h₃.ne']
    exact ⟨h₅,h₁⟩

theorem slopeInputLaw_proof (q : ℕ) [NeZero q] : slopeInputLaw q := by
  intro a m ha hm w hbal
  let g (u : (ZMod q)ˣ) := (a:ℝ)/m - if w u = 1 then 1 else 0
  have hm' : 0 < m := ha.trans hm
  have hg (u) : |g u| ≤ 1 := (slope_bounds ha hm (w u)).1
  have hg' : ∃ u, 1 ≤ (m:ℝ) * |g u| := ⟨1,(slope_bounds ha hm (w 1)).2⟩
  have he : slopeSign a m (digits w) = g ∘ coprimePrimeUnit q := by
    funext i
    have hv := show (w (coprimePrimeUnit q i)).val < 2 from (w _).isLt
    have hu : w (coprimePrimeUnit q i) = 0 ∨ w (coprimePrimeUnit q i) = 1 := by omega
    rcases hu with h | h <;>
      simp [slopeSign,slopeWeight,digits,g,h,sub_div,div_self (by positivity : (m:ℝ) ≠ 0)]
  have hcenter : ∑ u, g u = 0 := by
    unfold g
    rw [sum_sub_distrib,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,
      sum_boole,sub_eq_zero,← mul_div_assoc,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
    rw [mul_comm,mul_comm _ (m:ℝ)]
    exact_mod_cast hbal.symm
  constructor
  · unfold slopeLeadLaw
    rw [he]
    obtain ⟨K,c,hK,hc,h⟩ := uniformLeadLaw_proof q
    exact ⟨K,c,hK,hc,h.mono fun n hn ↦ hn g hg hcenter⟩
  intro A _
  let C := 1200 * (2*(q:ℝ)*m^2)^2
  have hq := NeZero.pos q
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1/C,(2*⌈A⌉₊+6:ℕ),by positivity,by positivity,?_⟩
  filter_upwards [weightedCostLaw_proof q m hm' ⌈A⌉₊,log_top.eventually_ge_atTop 1]
    with n h hl P _ hp f hf
  have hP : (P:ℝ) ≤ (log n)^⌈A⌉₊ := by
    rw [← Real.rpow_natCast]
    exact hp.trans (Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A))
  rw [he] at hf
  rw [Real.rpow_natCast,one_div,inv_mul_le_iff₀ hC,← mul_assoc]
  exact h P hP g hg hg' f hf

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.slopeInputLaw_proof
