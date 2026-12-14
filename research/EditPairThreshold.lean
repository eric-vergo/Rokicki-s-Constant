/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.EditPairTargets

/-! # A comparison principle for approximate matches of two fixed-length words -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

private theorem keptPairs_succ (d : ℕ → Bit) (S : Finset ℕ) (L : ℕ) :
    keptPairs d L S ≤ 2 * keptPairs d (L + 1) S := by
  let e := Fin.snocEquiv (fun _ : Fin (L + 1) ↦ Bit)
  have he (w : Word L) : keptCount d w S = ∑ b : Bit, keptCount d (e (b, w)) S := by
    simp only [keptCount, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    have h (b : Bit) : block d (L + 1) m = e (b, w) ↔
        d (m + L) = b ∧ block d L m = w := by
      rw [← Equiv.symm_apply_eq e]
      change (d (m + L), block d L m) = (b, w) ↔ _
      simp
    by_cases hm : block d L m = w <;> simp [h, hm]
  rw [keptPairs, keptPairs, ← e.sum_comp, Fintype.sum_prod_type, sum_comm, mul_sum]
  refine sum_le_sum fun w _ ↦ ?_
  rw [he, Nat.cast_sum]
  simpa only [card_univ, ZMod.card, Nat.cast_ofNat] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b : Bit ↦ (keptCount d (e (b, w)) S : ℝ))

theorem keptPairs_prefix_le (d : ℕ → Bit) (S : Finset ℕ) (r t : ℕ) :
    keptPairs d r S ≤ 2 ^ t * keptPairs d (r + t) S := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (keptPairs_succ d S (r + t)) (by positivity))

theorem commonSubword_bound (d : ℕ → Bit) (S : Finset ℕ) {j t : ℕ} (ht : t < j) :
    pairCount S (commonSubword d j t) ≤
      ((Nat.choose (j - 1) t : ℝ) * 2 ^ t) ^ 2 * keptPairs d j S := by
  have h := (skipPairLaw_proof d S (j - t) t (by omega)).2
  rw [show j - t - 1 + t = j - 1 by omega] at h
  have he := keptPairs_prefix_le d S (j - t) t
  rw [Nat.sub_add_cancel ht.le] at he
  exact h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

private theorem edit_cost {t : ℕ → ℕ} (ht : Tendsto (fun j ↦ (t j : ℝ) / j) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, t j < j →
      ((Nat.choose (j - 1) (t j) : ℝ) * 2 ^ t j) ^ 2 ≤ exp (c * j) := by
  let x := c / 8
  have hx : 0 < x := by unfold x; positivity
  have he := ht.mul_const (-log x)
  rw [zero_mul] at he
  filter_upwards [he.eventually (ge_mem_nhds (by positivity : 0 < c / 4))] with j h hj
  have hp : 0 < j := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hb : (Nat.choose (j - 1) (t j) : ℝ) * 2 ^ t j * x ^ t j ≤ exp ((j - 1 : ℕ) * (2 * x)) := by
    rw [exp_nat_mul, mul_assoc, ← mul_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _)
    rw [add_pow]
    have hsum := single_le_sum
      (f := fun k ↦ (2 * x) ^ k * (1 : ℝ) ^ (j - 1 - k) * (j - 1).choose k)
      (fun _ _ ↦ by positivity) (mem_range.mpr (by omega : t j < j - 1 + 1))
    simpa [mul_comm] using hsum
  have hle := (le_div_iff₀ (by positivity : 0 < x ^ t j)).mpr hb
  refine (pow_le_pow_left₀ (by positivity) hle 2).trans ?_
  have heq : x ^ t j = exp (t j * log x) := by rw [exp_nat_mul, exp_log hx]
  rw [heq, ← exp_sub, ← exp_nat_mul, exp_le_exp, Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) hx.le
  unfold x at *
  linarith

private theorem edit_lower {d : ℕ → Bit} {t : ℕ → ℕ} {R : ℕ → ℕ → ℕ → Prop}
    (h : editComparison d t R) (S : Finset ℕ) {j : ℕ} (hj : 0 < j) :
    (S.card : ℝ) ^ 2 ≤ 2 ^ (j - t j) * pairCount S (R j) := by
  have hc := card_sq_le_pairCount (block d (j - t j)) S (R j)
    (fun m _ n _ ↦ ((h j hj).2 m n).1)
  simpa [Word, ZMod.card] using hc

private theorem edit_sublinear {d : ℕ → Bit} {t : ℕ → ℕ} {R : ℕ → ℕ → ℕ → Prop}
    (h : editComparison d t R) (hp : comparisonDyadic R) :
    Tendsto (fun j ↦ (t j : ℝ) / j) atTop (𝓝 0) := by
  obtain ⟨S, _, hr, hb⟩ := hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl : 0 < log 2 := log_pos (by norm_num)
  let c := ε * log 2 / 2
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [eventually_gt_atTop 0, ht.eventually_gt_atTop (log 4), hb c hc,
    hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj htj hu hs
  have hs' : (2 : ℝ) ^ j / 2 ≤ (S j).card := by
    have := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hs
    linarith
  have he := (pow_le_pow_left₀ (by positivity) hs' 2).trans
    ((edit_lower h (S j) hj).trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  have hg : (t j : ℝ) * log 2 ≤ log 4 + c * j := by
    apply exp_le_exp.mp
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), exp_add,
      exp_log (by norm_num : (0 : ℝ) < 4)]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ (j - t j) * 2 ^ j)).mp
    rw [mul_right_comm _ _ ((2 : ℝ) ^ t j), ← pow_add, Nat.sub_add_cancel (h j hj).1.le]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  apply (mul_lt_mul_iff_left₀ hl).mp
  unfold c at htj hg
  linarith

theorem editThresholdLaw_proof : editThresholdLaw := by
  classical
  intro d t R h
  constructor
  · intro hp
    refine ⟨?_, edit_sublinear h hp⟩
    obtain ⟨S, hs, hr, hb⟩ := hp
    refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
    filter_upwards [hb c hc, eventually_gt_atTop 0] with j hj hpos
    rw [keptPairs_eq_sum]
    refine le_trans ?_ hj
    unfold pairCount
    refine sum_le_sum fun m _ ↦ Nat.cast_le.mpr (card_le_card ?_)
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn, ((h j hpos).2 m n).1 ?_⟩
    funext i
    exact congrFun he.symm ⟨i.val, by omega⟩
  rintro ⟨⟨S, hs, hr, hb⟩, ht⟩
  refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
  filter_upwards [hb _ (half_pos hc), edit_cost ht (half_pos hc),
    eventually_gt_atTop 0] with j hj hcost hp
  obtain ⟨hle, hsub⟩ := h j hp
  have hn : 0 ≤ keptPairs d j (S j) := by unfold keptPairs; positivity
  have he := pairCount_mono (Subset.rfl : S j ⊆ S j) (fun m _ n _ ↦ (hsub m n).2)
  refine (he.trans (commonSubword_bound d (S j) hle)).trans
    ((mul_le_mul (hcost hle) hj hn (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← exp_add, show c / 2 * j + c / 2 * j = c * j by ring]

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.editThresholdLaw_proof
