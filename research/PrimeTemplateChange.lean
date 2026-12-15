/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateChangeTargets
import research.PrimeTemplateMatch

/-! # Constant runs in the residual protect nearby prime digits -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

private theorem step (z : ℝ) (i : ℕ) :
    ⌊(2:ℝ)^(i+1)*z⌋ = 2 * ⌊(2:ℝ)^i*z⌋ + fractionalBit z i := by
  have h : ⌊(2:ℝ)^(i+1)*z⌋ / ((2:ℕ):ℤ) = ⌊(2:ℝ)^i*z⌋ := by
    rw [← Int.floor_div_natCast (n := 2),Nat.cast_ofNat,pow_succ]
    congr 1
    ring
  unfold fractionalBit
  omega

private theorem run_integer {z : ℝ} {i P : ℕ}
    (h : ∀ j ∈ Ico i (i+P+1), fractionalBit z j = fractionalBit z (j+1)) :
    ∃ C : ℤ, |(2:ℝ)^i*z - C| ≤ 1/2^(P+2) := by
  let a := fractionalBit z i
  let C := ⌊(2:ℝ)^i*z⌋ + a
  have ha (k : ℕ) (hk : k ≤ P+1) : fractionalBit z (i+k) = a := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [← Nat.add_assoc,← h (i+k) (mem_Ico.mpr (by omega))]
      exact ih (by omega)
  have hs (k : ℕ) (hk : k ≤ P+2) : 2^k * C = ⌊(2:ℝ)^(i+k)*z⌋ + a := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      rw [pow_succ',mul_assoc,ih (by omega),← Nat.add_assoc,step,ha k (by omega)]
      ring
  have hcast : (2:ℝ)^(P+2)*C = ⌊(2:ℝ)^(i+(P+2))*z⌋ + (a:ℝ) := by
    exact_mod_cast hs (P+2) le_rfl
  have hb : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ 1 := by
    exact_mod_cast (show 0 ≤ a ∧ a ≤ 1 by unfold a fractionalBit; omega)
  refine ⟨C,?_⟩
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ) < 2^(P+2)),
    ← abs_mul,sub_mul,mul_comm (C:ℝ),hcast,abs_le]
  have hu := Int.floor_le ((2:ℝ)^(i+(P+2))*z)
  have hl := Int.lt_floor_add_one ((2:ℝ)^(i+(P+2))*z)
  rw [pow_add (2:ℝ) i (P+2)] at hu hl ⊢
  constructor <;> linarith only [hu,hl,hb.1,hb.2]

theorem finiteChangeLaw_proof : finiteChangeLaw := by
  intro n P t q u hp ht hq hm hu
  let z := rokickiConstant - u / ((2:ℝ)^t*q)
  let s := {j ∈ Ico n (2*n+P) | fractionalBit z j ≠ fractionalBit z (j+1)}
  let W := fun j ↦ Ico (j-P) (j+1)
  have hs : {i ∈ Ico n (2*n) | rokickiDigit i ≠ rootGridDigit u (2^t*q) i} ⊆
      s.biUnion W := by
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := mem_filter.mp hi
    rw [mem_Ico] at hi₀
    by_contra hx
    have hf (j : ℕ) (hj : j ∈ Ico i (i+P+1)) : fractionalBit z j = fractionalBit z (j+1) := by
      by_contra! h
      rw [mem_Ico] at hj
      exact hx (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr (by omega),h⟩,
        mem_Ico.mpr (by omega)⟩)
    obtain ⟨C,hC⟩ := run_integer hf
    apply hi₁
    apply protected_bit hp (ht.trans hi₀.1) hi₀.2 hq hm hu hC
    rw [show (u:ℝ) / (2^t*q) + z = rokickiConstant by unfold z;ring,sub_self,abs_zero]
    positivity
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [mul_comm (P+1)]
  refine (sum_le_card_nsmul _ _ (P+1) (fun j _ ↦ ?_)).trans_eq (smul_eq_mul ..)
  simp only [W,Nat.card_Ico]
  omega

theorem changeLaw_of_grid (h : gridLaw) : changeLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA] with n hn P hp hP u t q ht hq hm hu
  have hh := finiteChangeLaw_proof n P t q u hp ht hq hm hu
  have ht' := (hn P hp hP u t q ht hq hm).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity))
  have hb : (P:ℝ) + 1 ≤ 2*P := by exact_mod_cast (show P+1 ≤ 2*P by omega)
  push_cast at ht'
  rw [show (2:ℝ)+ε=1+ε+1 by ring,Real.rpow_add_one (by positivity : (P:ℝ) ≠ 0)]
  linarith only [ht',mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (P:ℝ)^(1+ε) *
      changes (rokickiConstant - u / ((2:ℝ)^t*q)) n (2*n+P))]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.finiteChangeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Template.changeLaw_of_grid
