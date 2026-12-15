/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorSpace

/-! # Cauchy–Schwarz across one edge of a product of tensors -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

namespace TensorSpace
variable {V E : Type} {B : V → Finset E}
variable {q : E → ℕ} {f : V → (E → ℕ) → ℝ}

def Local (B : V → Finset E) (f : V → (E → ℕ) → ℝ) :=
  ∀ v r s, (∀ e ∈ B v, r e = s e) → f v r = f v s

noncomputable def step (B : V → Finset E) (q : E → ℕ) (f : V → (E → ℕ) → ℝ)
    (e : E) (v : V) (r : E → ℕ) : ℝ :=
  if e ∈ B v then √(∑ i ∈ range (q e), f v (Function.update r e i)^2) else f v r

theorem step_local (hf : Local B f) (e : E) : Local B (step B q f e) := by
  intro v r s he
  unfold step
  split
  · congr 1
    refine sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hf v _ _ fun j hj ↦ ?_)
    by_cases h : j = e
    · simp [h]
    simp [h,he j hj]
  exact hf _ _ _ he

theorem step_pos (hf : ∀ v r, 0 ≤ f v r) (e : E) (v : V) (r : E → ℕ) :
    0 ≤ step B q f e v r := by
  unfold step
  split
  · exact Real.sqrt_nonneg _
  exact hf _ _

theorem step_bound [Fintype V] (hb : twoEnds B) (hf : Local B f) (hp : ∀ v r, 0 ≤ f v r)
    (e : E) (r : E → ℕ) :
    ∑ i ∈ range (q e), ∏ v, f v (Function.update r e i) ≤ ∏ v, step B q f e v r := by
  obtain ⟨a,b,hab,he⟩ := hb e
  let S := (univ.erase a).erase b
  have hx (v) (hv : v ∈ S) : e ∉ B v := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hv
    exact fun h ↦ ((he v).mp h).elim (mem_erase.mp h₂).1 h₁
  have expand (g : V → ℝ) : ∏ v, g v = g a * g b * ∏ v ∈ S, g v := by
    rw [← mul_prod_erase _ g (mem_univ a),← mul_prod_erase _ g
      (mem_erase.mpr ⟨hab.symm,mem_univ b⟩ : b ∈ univ.erase a),← mul_assoc]
  let F (v : V) (i : ℕ) := f v (Function.update r e i)
  have h (i : ℕ) :
      ∏ v, f v (Function.update r e i) = F a i * F b i * ∏ v ∈ S, step B q f e v r := by
    rw [expand]
    refine congrArg (_ * ·) (prod_congr rfl fun v hv ↦ ?_)
    rw [step,if_neg (hx _ hv)]
    exact hf _ _ _ fun j hj ↦ Function.update_of_ne
      (show j ≠ e by rintro rfl; exact hx _ hv hj) _ _
  simp_rw [h]
  rw [← sum_mul,expand (fun v ↦ step B q f e v r)]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun v _ ↦ step_pos hp _ _ _)
  rw [step,if_pos ((he a).mpr (.inl rfl)),step,if_pos ((he b).mpr (.inr rfl))]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (F a) (F b)

theorem step_norm [Fintype E] {S : Finset E} {e : E} (he : e ∉ S) (v : V) :
    ∑ r ∈ space q (S ∩ B v), step B q f e v r ^ 2 =
      ∑ r ∈ space q (insert e S ∩ B v), f v r ^ 2 := by
  by_cases h : e ∈ B v
  · have he' : e ∉ S ∩ B v := fun hm ↦ he (mem_inter.mp hm).1
    rw [show insert e S ∩ B v = insert e (S ∩ B v) by ext; simp; grind,
      TensorSpace.split _ he']
    exact sum_congr rfl fun r _ ↦ by
      rw [step,if_pos h,Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [show insert e S ∩ B v = S ∩ B v by ext; simp; grind]
  simp [step,h]

end TensorSpace

end RokickiConstant.MarkedMoments.Lag.Band
