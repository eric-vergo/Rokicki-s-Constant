/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MarkedMomentFinite

/-! # Recovering the no-extra-position coefficient by short translations -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

private theorem translate {B : ℕ → ℕ} {a : ℕ → ℕ → ℝ} {C A x h : ℝ}
    (ha : 0 < A) (hh : 0 ≤ h) (hx : h ≤ x) (hu : x ≤ 1)
    (hstep : h * (2 * A) < 1)
    (hb : ∀ k, ∀ᶠ N in atTop, moment (B N) (fun d ↦ |a N d|) 1 k ≤ C * A ^ k)
    (hm : ∀ k, Tendsto (fun N ↦ moment (B N) (a N) x k) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N ↦ moment (B N) (a N) (x - h) k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hstep).const_mul
    (C * (2 * A) ^ k)
  rw [mul_zero] at ht
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  let F (N : ℕ) := ∑ i ∈ range r,
    (-h) ^ i * ((k + i).choose k : ℝ) * moment (B N) (a N) x (k + i)
  have hf : Tendsto F atTop (𝓝 0) := by
    simpa [F] using tendsto_finsetSum (range r)
      (fun i _ ↦ (hm (k + i)).const_mul ((-h) ^ i * ((k + i).choose k : ℝ)))
  filter_upwards [hb (k + r), (Metric.tendsto_nhds.mp hf) _ (half_pos hε)] with N hn hn'
  have he : |moment (B N) (a N) (x - h) k - F N| < ε / 2 := by
    refine (moment_translation (B N) (a N) hh hx hu k r).trans_lt ?_
    have hbin : ((k + r).choose k : ℝ) ≤ 2 ^ (k + r) := by
      exact_mod_cast Nat.choose_le_two_pow (k + r) k
    have hpos : 0 ≤ moment (B N) (fun d ↦ |a N d|) 1 (k + r) := by
      apply sum_nonneg
      intro i _
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hbin (by positivity)) hn hpos
      (by positivity)).trans_lt ?_
    refine lt_of_eq_of_lt ?_ hr
    simp only [pow_add, mul_pow]
    ring
  rw [← Real.dist_eq] at he
  exact (dist_triangle _ (F N) _).trans_lt (by linarith)

theorem geometricInversion_proof : geometricInversion := by
  intro B a hB hm h
  obtain ⟨C, A, _, ha, hb⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * A)
  have hp : 0 < (M : ℝ) := by linarith
  let h := 1 / (M : ℝ)
  have hh : 0 ≤ h := by unfold h; positivity
  have hstep : h * (2 * A) < 1 := by unfold h; rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith
  have hi (i : ℕ) (hle : i ≤ M) (k : ℕ) :
      Tendsto (fun N ↦ moment (B N) (a N) (1 - i * h) k) atTop (𝓝 0) := by
    induction i generalizing k with
    | zero => simpa using hm k
    | succ i ih =>
      have hx : h ≤ 1 - i * h := by
        have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hle
        unfold h
        field_simp
        linarith
      rw [show 1 - (↑(i + 1) : ℝ) * h = 1 - i * h - h by push_cast; ring]
      exact translate ha hh hx (by simp [mul_nonneg (Nat.cast_nonneg i) hh]) hstep hb
        (ih (by omega)) k
  have he : 1 - M * h = 0 := by unfold h; field_simp; ring
  have hf := hi M le_rfl 0
  simp only [he, moment_zero _ _ (hB _)] at hf
  exact hf

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.geometricInversion_proof
