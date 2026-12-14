/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LocalRaceCount
import research.BalancedShell

/-! # An unbalanced periodic approximation forces a local prime discrepancy -/

open Finset Real

namespace RokickiConstant.Stammer

open MarkedMoments

private theorem period_subword_bound {n P i k : ℕ} {V : ℝ} (hp : 0 < P) (hk : i+k ≤ n)
    (hcopy : ∀ r, r*P ≤ n → excess n (r*P) = r * excess n P)
    (hb : excess n P ≠ 0) (hv : |excess (n+i) k| ≤ 2 * V) :
    (k : ℝ) ≤ P * (1 + 2 * (P : ℝ) + 2 * V) := by
  have hr (j : ℕ) (hj : j ≤ n) : |excess n j - (j/P : ℕ) * excess n P| ≤ P := by
    have ht := hcopy (j/P) ((Nat.div_mul_le_self j P).trans hj)
    have he := excess_add n (j/P*P) (j%P)
    rw [Nat.div_add_mod',ht] at he
    rw [he, add_sub_cancel_left]
    exact (excess_le_length _ _).trans (Nat.cast_le.mpr (Nat.mod_lt j hp).le)
  let d : ℝ := ((i+k)/P : ℕ) - (i/P : ℕ)
  have hd : d ≤ 2 * (P : ℝ) + 2 * V := by
    have ha := (abs_sub (excess n (i+k) - ((i+k)/P : ℕ) * excess n P)
      (excess n i - (i/P : ℕ) * excess n P)).trans
        (add_le_add (hr _ hk) (hr _ (by omega)))
    rw [excess_add n i k] at ha
    have he : |d * excess n P| ≤ 2 * (P : ℝ) + 2 * V := by
      rw [abs_le] at ha hv ⊢
      unfold d
      constructor <;> linarith
    rw [abs_mul] at he
    exact (le_abs_self d).trans ((le_mul_of_one_le_right (abs_nonneg _) (one_le_abs_excess hb)).trans he)
  have hsmall : (k : ℝ) ≤ (P : ℝ) * (1 + d) := by
    have ht : k + i / P * P ≤ (i+k) / P * P + P := by
      have := Nat.div_add_mod' (i+k) P
      have := Nat.mod_lt (i+k) hp
      have := Nat.div_mul_le_self i P
      omega
    have ht' : (k : ℝ) + (i/P : ℕ) * (P : ℝ) ≤ ((i+k)/P : ℕ) * (P : ℝ) + P :=
      by exact_mod_cast ht
    unfold d
    linarith
  exact hsmall.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem localPeriodLaw_proof : localPeriodLaw := by
  intro a n q P Y Z V hq ho ha hp hpn hm hb hc hy hyz hz hv
  have hn : n ≤ Nat.log 2 (2^n*q) := (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr
    (Nat.le_mul_of_pos_right _ (by omega))
  have he : excess n P = gridExcess a q P := by
    unfold excess gridExcess
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [rootGridPrefixLaw_proof a n q hq ho ha hc i
      ((mem_range.mp hi).trans_le (hpn.trans hn))]
  obtain ⟨i,hk,hi⟩ := excess_subword_le hy hyz hz hv
  exact period_subword_bound hp hk (fun _ hr ↦
    excess_copies (rootGrid_prime_copies hq ho ha hc hp hm (hr.trans hn))) (he.trans_ne hb) hi

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.localPeriodLaw_proof
