/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftTypicalTargets
import research.GapLiftComposite
import research.GapLiftSharp

/-! # Separating composite entries from changed primes at the critical rate -/

open Filter Finset Real MeasureTheory Topology
namespace RokickiConstant.GapModel

theorem edit_split (x : ℕ → ℕ) (n : ℕ) :
    edits x primes n = primeEdits x n + nonprimeCount x n := by
  have h := card_filter_add_card_filter_not
    (s := (Ico n (2*n)).filter fun i ↦ x i ≠ primes i) (fun i ↦ (x i).Prime)
  rw [filter_filter, filter_filter] at h
  refine h.symm.trans (congrArg (_ + ·) ?_)
  unfold nonprimeCount
  congr 1
  ext i
  have hi : (primes i).Prime := Nat.prime_nth_prime _
  simp only [mem_filter]
  grind

theorem primeEdits_negligible {x : ℕ → ℕ} {C : ℝ}
    (h : ∀ᶠ n in atTop, primeEdits x n * log n ≤ C*n) : primeEditsNegligible x := by
  intro ε hε
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp loglog_grows).const_mul C
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds hε),loglog_grows.eventually_ge_atTop 0,
    eventually_gt_atTop 1] with n hn he hy hn'
  have hx := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  change C*((log (log n))^1 * exp (-log (log n))) < ε at he
  rw [pow_one,exp_neg,exp_log hx,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ hx] at he
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right hn hy,
    mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) n)]

theorem LiftPlan.primeEdits_negligible {M N : ℕ} (P : LiftPlan M N)
    {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) : primeEditsNegligible (P.output d) := by
  obtain ⟨_,_,h⟩ := prime_edit_bound (Nat.add_pos_right P.B P.pos) (P.prime_change hd)
  exact GapModel.primeEdits_negligible h

theorem typicalCompositeLaw_proof : typicalCompositeLaw := by
  intro M N hM
  obtain ⟨P,he⟩ := critical_plan M N hM
  obtain ⟨a,b,hab,h⟩ := P.interval
  refine ⟨P,a,b,hab,?_,?_,?_⟩
  · intro y hy
    obtain ⟨_,⟨d,hd,rfl⟩,hs⟩ := h y hy
    exact ⟨d,hd,hs⟩
  · intro d hd
    refine ⟨P.primeEdits_negligible hd,fun c hc ↦ ?_⟩
    obtain ⟨r,hr,hc'⟩ := exists_between hc
    have hv := P.rate_of_budget hc' (by rw [he]; exact critical_budget)
      (by rw [he]; exact critical_lower hr) d
    filter_upwards [hv,loglog_grows.eventually_ge_atTop 0] with n hn hy
    rw [edit_split,Nat.cast_add] at hn
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (primeEdits (P.output d) n))) hy).trans hn
  · have hlow := typicalLowerLaw_proof
    unfold typicalLowerLaw at hlow
    filter_upwards [hlow] with y hy d hd hs c hc
    have hp := P.properties hd
    have hu : ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
        |(P.output d i:ℝ) - primes i| ≤ A*log i := by
      refine ⟨1,one_pos,?_⟩
      filter_upwards [hp.2.2.2] with i hi
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hp.2.2.1 i).1)),one_mul]
      linarith
    obtain ⟨r,hr,hr'⟩ := exists_between hc
    refine ((hy _ hs hu r hr').and_eventually
      (P.primeEdits_negligible hd (r-c) (sub_pos.mpr hr))).mono ?_
    rintro n ⟨hn,he⟩
    rw [edit_split,Nat.cast_add] at hn
    linarith

end RokickiConstant.GapModel
