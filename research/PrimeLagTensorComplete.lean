/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorGraph
import research.PrimeLagTensorEventTargets

/-! # Complete pair graphs with total multiplicity twice the moment index -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {m : ℕ}

private noncomputable def incident (v : Fin m) : Finset (Edge m) :=
  univ.filter fun e ↦ v = e.val.1 ∨ v = e.val.2

private theorem complete_ends : twoEnds (incident (m := m)) := by
  intro e
  exact ⟨_,_,e.property.ne,fun v ↦ by simp [incident]⟩

private theorem complete_eq (q : Edge m → ℕ) (x : Fin m → ℕ) :
    (∀ i j, ∀ e ∈ incident i, e ∈ incident j → x i ≡ x j [MOD q e]) ↔
      (∀ e : Edge m, x e.val.1 ≡ x e.val.2 [MOD q e]) := by
  refine ⟨fun h e ↦ h _ _ e (by simp [incident]) (by simp [incident]),?_⟩
  intro h i j e hi hj
  rcases (mem_filter.mp hi).2 with rfl|rfl <;>
    rcases (mem_filter.mp hj).2 with rfl|rfl <;>
      first | exact h e | exact (h e).symm | exact Nat.ModEq.refl _

private theorem parity_power {H t : ℕ} (hh : 0 < H) (ht : 0 < t) :
    (if Odd t then 6*(H:ℝ) else (H:ℝ)^2) ≤ (6*(H:ℝ))^t := by
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hl : 1 ≤ 6*(H:ℝ) := by linarith
  split
  · exact le_self_pow₀ hl ht.ne'
  rename_i h
  have ht' : 2 ≤ t := by
    by_contra! he
    exact h ⟨0,by omega⟩
  exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith : (H:ℝ) ≤ 6*H) 2)
    (pow_le_pow_right₀ hl ht')

theorem complete_bound {r H : ℕ} (hh : 0 < H) {t : Fin m → ℕ}
    (ht : ∀ i, 0 < t i) (hr : (∑ i, t i) = 2*r)
    {A : Fin m → ℕ → Prop} (ha : ∀ i, Progression (A i))
    {q : Edge m → ℕ} (hq : ∀ e, Squarefree (q e)) :
    |separatedMoment H A t q ∅| ≤ (6*(H:ℝ))^r := by
  have hb := graphMomentLaw_proof _ _ incident complete_ends q hq H t ht A ha
  have he (x : Fin m → ℕ) :
      ((∀ i, A i (x i)) ∧ (∀ i j, ∀ e ∈ incident i, e ∈ incident j → x i ≡ x j [MOD q e])) ↔
      ((∀ i, A i (x i)) ∧ (∀ e : Edge m, x e.val.1 ≡ x e.val.2 [MOD q e]) ∧
        (∀ e ∈ (∅ : Finset (Edge m)), x e.val.1 ≠ x e.val.2)) := by
    simp only [complete_eq,notMem_empty,false_implies,implies_true,and_true]
  have hu : (separatedMoment H A t q ∅)^2 ≤
      ∏ i, (if Odd (t i) then 6*(H:ℝ) else (H:ℝ)^2) := by
    refine le_trans ?_ hb
    unfold separatedMoment assignments signedTerm
    apply le_of_eq
    apply congrArg (· ^ 2)
    refine sum_congr (by ext; simp) fun x _ ↦ ?_
    by_cases hx : (∀ i, A i (x i)) ∧
        (∀ i j, ∀ e ∈ incident i, e ∈ incident j → x i ≡ x j [MOD q e])
    · rw [if_pos ((he x).mp hx),if_pos hx]
    rw [if_neg (mt (he x).mpr hx),if_neg hx]
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp ?_
  rw [sq_abs,← pow_mul,mul_comm r,← hr,← Finset.prod_pow_eq_pow_sum]
  exact hu.trans (prod_le_prod (fun i _ ↦ by split <;> positivity)
    (fun i _ ↦ parity_power hh (ht i)))

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.complete_bound
