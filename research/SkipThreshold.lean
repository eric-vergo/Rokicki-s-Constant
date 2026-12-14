/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SkipThresholdTargets

/-! # The sharp sublinear threshold for skips in dyadic comparisons -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

private theorem skip_pairs_growth {d : ℕ → Bit} {S : Finset ℕ} {j s t : ℕ}
    (ht : t ≤ s) (hj : 2 * t + 1 ≤ j) (hs : (2 : ℝ) ^ j / 2 ≤ S.card)
    {c : ℝ} (hp : pairCount S (skipMatch d j s) ≤ 2 ^ j * exp (c * j)) :
    (t : ℝ) * log 2 ≤ log 4 + c * j := by
  have he := (pow_le_pow_left₀ (by positivity) hs 2).trans
    ((card_sq_le_skipPairs d S j s t ht hj).trans (mul_le_mul_of_nonneg_left hp (by positivity)))
  have hjt : (2 : ℝ) ^ (j - t) * 2 ^ t = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  apply exp_le_exp.mp
  rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), exp_add,
    exp_log (by norm_num : (0 : ℝ) < 4)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ (j - t) * 2 ^ j)).mp
  rw [mul_right_comm _ _ ((2 : ℝ) ^ t), hjt]
  linarith

/-- Even sparse large budgets violate the estimate on a dense retained family. -/
theorem skipDyadic.sublinear {d : ℕ → Bit} {s : ℕ → ℕ} (h : skipDyadic d s) :
    Tendsto (fun j ↦ (s j : ℝ) / j) atTop (𝓝 0) := by
  obtain ⟨S, _, hr, hb⟩ := h
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min ε (1 / 4)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hl : 0 < log 2 := log_pos (by norm_num)
  let c := δ * log 2 / 2
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop 4, ht.eventually_gt_atTop (log 4), hb c hc,
    hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj htj hp hs
  have hs' : (2 : ℝ) ^ j / 2 ≤ (S j).card := by
    have := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hs
    linarith
  let t := min (s j) ((j - 1) / 2)
  have ht' : (t : ℝ) < δ * j := by
    have he := skip_pairs_growth (min_le_left (s j) ((j - 1) / 2))
      (by omega : 2 * t + 1 ≤ j) hs' hp
    apply (mul_lt_mul_iff_left₀ hl).mp
    change (t : ℝ) * log 2 ≤ _ at he
    unfold c at htj he
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  rcases min_choice (s j) ((j - 1) / 2) with ht | ht
  · change t = s j at ht
    rw [← ht]
    exact ht'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · change t = (j - 1) / 2 at ht
    have hle : (j : ℝ) ≤ 4 * t := by exact_mod_cast (show j ≤ 4 * t by omega)
    linarith [mul_le_mul_of_nonneg_right (show δ ≤ 1 / 4 from min_le_right _ _) (Nat.cast_nonneg j)]

private theorem choose_le_exp {x : ℝ} (hx : 0 < x) {n s : ℕ} (hs : s ≤ n) :
    (n.choose s : ℝ) ≤ exp (n * x - s * log x) := by
  rw [exp_sub, exp_nat_mul, exp_nat_mul, exp_log hx, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) n)
  rw [add_pow]
  have h := single_le_sum (f := fun k ↦ x ^ k * (1 : ℝ) ^ (n - k) * n.choose k)
    (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hs))
  simpa [mul_comm] using h

private theorem skip_factor_subexponential {s : ℕ → ℕ}
    (h : Tendsto (fun j ↦ (s j : ℝ) / j) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, (Nat.choose (j - 1 + s j) (s j) : ℝ) ^ 2 * 2 ^ s j ≤ exp (c * j) := by
  let x := c / 4
  have hx : 0 < x := by unfold x; positivity
  let C := 2 * x - 2 * log x + log 2
  have ht := h.mul_const C
  rw [zero_mul] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds (half_pos hc))] with j hj he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at he
  have hb := choose_le_exp hx (show s j ≤ j - 1 + s j by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
    (by positivity : 0 ≤ (2 : ℝ) ^ s j)).trans ?_
  rw [← exp_nat_mul]
  have heq : (2 : ℝ) ^ s j = exp (s j * log 2) := by rw [exp_nat_mul, exp_log (by norm_num)]
  rw [heq, ← exp_add, exp_le_exp, Nat.cast_add, Nat.cast_ofNat]
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) hx.le
  unfold C at he
  unfold x at *
  linarith

theorem keptPairs_le_skipPairs (d : ℕ → Bit) (S : Finset ℕ) {j : ℕ} (hj : 0 < j) (s : ℕ) :
    keptPairs d j S ≤ pairCount S (skipMatch d j s) := by
  classical
  obtain _ | r := j
  · omega
  rw [keptPairs_eq_sum]
  unfold pairCount
  refine sum_le_sum fun m _ ↦ Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  have h : block d (r + 1) m = block d (r + 1) n := he.symm
  let f : Fin r ↪o Fin (r + s) := OrderEmbedding.ofStrictMono (Fin.castAdd s)
    (fun _ _ h ↦ h)
  refine mem_filter.mpr ⟨hn, ?_⟩
  refine ⟨by simpa [block] using congrFun h 0, f, f, fun i ↦ ?_⟩
  change d (m + 1 + i.val) = d (n + 1 + i.val)
  simpa [block, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrFun h i.succ

/-- Sublinear skips are exactly the tolerable budgets on a stream
passing the trimmed dyadic test. -/
theorem skipThresholdLaw_proof : skipThresholdLaw := by
  intro d s
  constructor
  · intro h
    refine ⟨?_, h.sublinear⟩
    obtain ⟨S, hs, hr, hb⟩ := h
    refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
    filter_upwards [hb c hc, eventually_gt_atTop 0] with j hj hp
    exact (keptPairs_le_skipPairs d (S j) hp (s j)).trans hj
  rintro ⟨⟨S, hs, hr, hb⟩, ht⟩
  refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
  filter_upwards [hb _ (half_pos hc), skip_factor_subexponential ht (half_pos hc),
    eventually_gt_atTop 0] with j hj hfactor hp
  have hn : 0 ≤ keptPairs d j (S j) := by unfold keptPairs; positivity
  refine (skipPairLaw_proof d (S j) j (s j) hp).2.trans
    ((mul_le_mul hfactor hj hn (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← exp_add, show c / 2 * j + c / 2 * j = c * j by ring]

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.skipThresholdLaw_proof
