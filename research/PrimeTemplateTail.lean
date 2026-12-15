/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateSignedTargets

/-! # Empty intervals in the signed support -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Template

private theorem geometric (s : Finset ℕ) (L : ℕ) (h : ∀ v ∈ s, L < v) :
    ∑ v ∈ s, 1 / (2:ℝ)^v ≤ 1 / (2:ℝ)^L := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let v := s.min' hs
      have hv : v ∈ s := min'_mem _ _
      have ht := ih (s.erase v) (erase_ssubset hv) v (by
        intro j hj
        exact lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm)
      rw [← add_sum_erase _ _ hv]
      have he : 1/(2:ℝ)^v ≤ 1/(2:ℝ)^(L+1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (h v hv))
      refine (add_le_add he (ht.trans he)).trans_eq ?_
      rw [pow_succ]
      ring
    · simp [not_nonempty_iff_eq_empty.mp hs]

theorem sparse_integer {s : Finset ℕ} {σ : ℕ → ℤ} (hσ : ∀ v ∈ s, |σ v| = 1)
    (i P : ℕ) (h : ∀ v ∈ s, i < v → i+P+2 < v) :
    ∃ C : ℤ, |(2:ℝ)^i * correction s σ - C| ≤ 1 / 2^(P+2) := by
  let t := s.filter fun v ↦ v ≤ i
  let r := s.filter fun v ↦ ¬ v ≤ i
  let C : ℤ := ∑ v ∈ t, σ v * 2^(i-v)
  have hc : (2:ℝ)^i * correction t σ = C := by
    unfold correction C
    rw [mul_sum,Int.cast_sum]
    refine sum_congr rfl fun v hv ↦ ?_
    have he := (mem_filter.mp hv).2
    push_cast
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) he]
    ring
  have h₀ : correction s σ = correction t σ + correction r σ :=
    (sum_filter_add_sum_filter_not s (fun v ↦ v ≤ i) _).symm
  have hu : |correction r σ| ≤ 1 / (2:ℝ)^(i+P+2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((le_of_eq ?_).trans
      (geometric r _ fun v hv ↦ h v (mem_filter.mp hv).1 (lt_of_not_ge (mem_filter.mp hv).2)))
    refine sum_congr rfl fun v hv ↦ ?_
    rw [abs_div,← Int.cast_abs,hσ v (mem_filter.mp hv).1,Int.cast_one,abs_of_pos (by positivity)]
  refine ⟨C,?_⟩
  rw [h₀,mul_add,hc,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [Nat.add_assoc,pow_add]
  field_simp

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.sparse_integer
