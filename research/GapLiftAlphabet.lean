/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftConverseTargets

/-! # Counting shell words by product weights -/

open Filter Finset Real
namespace RokickiConstant.GapModel.LiftCount

/-- Each letter permits its baseline plus displacements of either sign. -/
def letters (a H : ℕ) := Icc (a-H) (a+H)

noncomputable def mass (a b : ℕ) (R : ℝ) := exp (if b = a then 0 else -R)

theorem letter_bound (a H : ℕ) (R : ℝ) :
    ∑ b ∈ letters a H, mass a b R ≤ exp ((2*(H:ℝ)+1)*exp (-R)) := by
  have hc : ((letters a H).card:ℝ) ≤ 2*H+1 := by
    unfold letters
    rw [Nat.card_Icc]
    exact_mod_cast (show a+H+1-(a-H) ≤ 2*H+1 by omega)
  calc
    _ ≤ ∑ b ∈ letters a H, (exp (-R) + if a=b then (1:ℝ) else 0) := by
      refine sum_le_sum fun b _ ↦ ?_
      by_cases h : b = a
      · subst b
        simp [mass]; positivity
      simp [mass,h,Ne.symm h]
    _ ≤ (2*(H:ℝ)+1)*exp (-R) + 1 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) (by split <;> norm_num)
    _ ≤ _ := add_one_le_exp _

noncomputable def weight {n : ℕ} (v : Fin n → ℕ) (R : ℝ) :=
  ∏ i : Fin n, mass (primes (n+i)) (v i) R

noncomputable def words (n H : ℕ) (R b : ℝ) :=
  (Fintype.piFinset (fun i : Fin n ↦ letters (primes (n+i)) H)).filter
    (fun v ↦ exp (-b*n) ≤ weight v R)

theorem word_bound (n H : ℕ) (R b e : ℝ) (he : (2*(H:ℝ)+1)*exp (-R) ≤ e) :
    ((words n H R b).card:ℝ) ≤ exp ((b+e)*n) := by
  let S := fun i : Fin n ↦ letters (primes (n+i)) H
  let f := fun (i : Fin n) j ↦ mass (primes (n+i)) j R
  apply le_of_mul_le_mul_right _ (exp_pos (-b*n))
  rw [← nsmul_eq_mul,← sum_const,← exp_add,show (b+e)*n+ -b*n = n*e by ring,exp_nat_mul]
  calc
    _ ≤ ∑ v ∈ words n H R b, weight v R :=
      sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2
    _ ≤ ∑ v ∈ Fintype.piFinset S, weight v R :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ ↦
        prod_nonneg fun _ _ ↦ (exp_pos _).le
    _ = ∏ i, ∑ j ∈ S i, f i j := (prod_univ_sum S f).symm
    _ ≤ ∏ _ : Fin n, exp e := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ (exp_pos _).le) fun i _ ↦ ?_
      exact (letter_bound _ _ R).trans (exp_le_exp.mpr he)
    _ = _ := by simp

theorem weight_eq (x : ℕ → ℕ) (n : ℕ) (R : ℝ) :
    weight (fun i : Fin n ↦ x (n+i)) R = exp (-(edits x primes n:ℝ)*R) := by
  let f := fun i ↦ if x i = primes i then (0:ℝ) else -R
  have hs : ∑ i ∈ Ico n (2*n), f i = -(edits x primes n:ℝ)*R := by
    rw [show f = (fun i ↦ if x i ≠ primes i then -R else 0) by funext i; simp [f], ← sum_filter, sum_const, nsmul_eq_mul, edits]
    ring
  rw [← hs, sum_Ico_eq_sum_range,show 2*n-n=n by omega, ← Fin.sum_univ_eq_sum_range,
    exp_sum]
  rfl

end RokickiConstant.GapModel.LiftCount
