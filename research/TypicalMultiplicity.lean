/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TypicalMultiplicityTargets

/-! # Normality from bounds outside a vanishing fraction of starts -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

private theorem heavyStarts_eq_all (d : ℕ → Bit) (K N : ℕ) {T : ℝ} (ht : T < 1) :
    heavyStarts d K N T = N := by
  unfold heavyStarts
  rw [filter_true_of_mem, card_range]
  intro m hm
  have hp : 0 < count d (block d K m) N := card_pos.mpr ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  exact ht.trans_le (by exact_mod_cast hp)

/-- A diverging length with vanishing exceptional fraction forces normality. -/
theorem typicalDiagonal.normal {d : ℕ → Bit} {k : ℕ → ℕ} (h : typicalDiagonal d k) :
    Normal d := by
  intro L a
  by_cases hL : L = 0
  · subst L
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [count, Subsingleton.elim (block d 0 _) a, (by positivity : (N : ℝ) ≠ 0)]
  have hL := Nat.pos_of_ne_zero hL
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := min_le_right _ _
  let c := min (log 2 / 4) (δ ^ 2 / (256 * L))
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hk := (tendsto_natCast_atTop_atTop.comp h.1).const_mul_atTop (sq_pos_of_pos hδ)
  filter_upwards [eventually_gt_atTop 0, h.1.eventually_ge_atTop L,
    (h.2 c hc).eventually (gt_mem_nhds (by positivity : 0 < δ / 8)),
    h.1.eventually (exp_le_of_large_length δ hδ),
    hk.eventually_ge_atTop (128 * L)] with N hN hkl hh he hb
  rw [Real.dist_eq]
  by_contra! hn
  let K := k N
  let T := N * exp (c * K) / 2 ^ K
  have hupp : (heavyStarts d K N T : ℝ) < δ * N / 8 := by
    rw [mul_div_right_comm]
    exact (div_lt_iff₀ (by positivity : 0 < (N : ℝ))).mp hh
  rcases le_total (δ * N) (4 * K) with hs | hs
  · have hp : 0 < K := hL.trans_le hkl
    have hc' : c < log 2 / 2 := (min_le_left _ _).trans_lt (by linarith)
    have ht : T < 1 := by
      have ht := (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc'
        (by positivity : 0 < (K : ℝ)))).trans_le (he N hN hs)
      rw [lt_div_iff₀ (by positivity : 0 < (N : ℝ))] at ht
      unfold T
      rwa [div_lt_iff₀ (by positivity), one_mul, mul_comm]
    rw [heavyStarts_eq_all d K N ht] at hupp
    nlinarith [show 0 < (N : ℝ) by positivity]
  let M := K / L
  have hm : M * L ≤ K := Nat.div_mul_le_self _ _
  have hmk : K ≤ 2 * (M * L) := by
    have hp : 1 ≤ M := Nat.div_pos hkl hL
    have := Nat.mul_le_mul_right L hp
    have he : K % L + M * L = K := Nat.mod_add_div' K L
    have := Nat.mod_lt K hL
    omega
  have hmr : (M : ℝ) * L ≤ K := by exact_mod_cast hm
  have hkr : (K : ℝ) ≤ 2 * (M * L : ℝ) := by exact_mod_cast hmk
  change 128 * (L : ℝ) ≤ δ ^ 2 * K at hb
  have hbig : 64 ≤ δ ^ 2 * M := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (L : ℝ))).mp
    linarith [mul_le_mul_of_nonneg_left hkr (sq_nonneg δ)]
  apply hupp.not_ge
  refine heavyStartsLaw_proof d L a N M K δ T hm hN hδ hu (by linarith)
    ((min_le_left _ _).trans hn) hbig (by unfold T; positivity) ?_
  unfold T
  rw [div_mul_cancel₀ _ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  calc
    c * K ≤ δ ^ 2 / (256 * L) * (2 * (M * L)) :=
      mul_le_mul (min_le_right _ _) hkr (by positivity) (by positivity)
    _ = δ ^ 2 * M / 128 := by field_simp; ring

/-- The mean normalized multiplicity bounds the upper tail over starts. -/
theorem heavyStarts_le_collisionRatio (d : ℕ → Bit) (K N : ℕ) (hN : 0 < N) (x : ℝ) :
    (heavyStarts d K N (N * exp x / 2 ^ K) : ℝ) / N ≤ collisionRatio d K N / exp x := by
  let T := N * exp x / 2 ^ K
  have he : (heavyStarts d K N T : ℝ) =
      ∑ w : Word K, if T < (count d w N : ℝ) then (count d w N : ℝ) else 0 := by
    have h := sum_by_word d (fun w : Word K ↦ if T < (count d w N : ℝ) then 1 else 0) N
    simpa [heavyStarts, ← sum_filter] using h
  rw [he, sum_div, collisionRatio, mul_sum, sum_div]
  refine sum_le_sum fun w _ ↦ ?_
  split
  · rename_i ht
    unfold T at ht
    rw [div_lt_iff₀ (by positivity)] at ht
    have hs := mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (count d w N) (α := ℝ))
    field_simp
    linarith
  · rw [zero_div]
    positivity

/-- Every normal stream passes the tail test for some diverging length. -/
theorem Normal.exists_typicalDiagonal {d : ℕ → Bit} (h : Normal d) :
    ∃ k, typicalDiagonal d k := by
  obtain ⟨k, hk, hb⟩ := h.exists_bounded_diagonal
  refine ⟨k, hk, fun c hc ↦ ?_⟩
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_nhds.div_atTop ht (a := 2)) ?_ ?_
  · exact Eventually.of_forall fun N ↦ by positivity
  filter_upwards [hb, eventually_gt_atTop 0] with N hN hn
  exact (heavyStarts_le_collisionRatio d (k N) N hn _).trans
    (div_le_div_of_nonneg_right hN (exp_pos _).le)

/-- The next dyadic sample controls intermediate exceptional fractions. -/
theorem typicalDyadic.diagonal {d : ℕ → Bit} (h : typicalDyadic d) :
    typicalDiagonal d (fun N ↦ Nat.log 2 N + 1) := by
  let k (N : ℕ) := Nat.log 2 N + 1
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [eventually_ge_atTop (2 ^ j)] with N hN
    exact Nat.le_succ_of_le ((Nat.le_log_iff_pow_le (by decide)
      (by have := Nat.two_pow_pos j; omega)).2 hN)
  refine ⟨hk, fun c hc ↦ ?_⟩
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop (half_pos hc))
  have hh := ((h _ (half_pos hc)).comp hk).const_mul 2
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun N ↦ by positivity) ?_
  filter_upwards [ht.eventually_ge_atTop 2, eventually_gt_atTop 0] with N h2 hn
  have hm : 2 ^ k N ≤ 2 * N := by
    rw [show k N = Nat.log 2 N + 1 from rfl, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
    exact Nat.pow_log_le_self _ hn.ne'
  have hm' : (2 : ℝ) ^ k N ≤ 2 * N := by exact_mod_cast hm
  change 2 ≤ exp (c / 2 * k N) at h2
  have he : exp (c / 2 * k N) ≤ N * exp (c * k N) / 2 ^ k N := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      (hm'.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← exp_add, show c / 2 * k N + c / 2 * k N = c * k N by ring, mul_comm]
  have hs := heavyStarts_mono d (k N)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le he
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (Nat.cast_le.mpr hs) hm' (by positivity) (by positivity)).trans_eq (by ring)

theorem typicalMultiplicityLaw_proof (d : ℕ → Bit) : typicalMultiplicityLaw d :=
  ⟨⟨fun ⟨_, h⟩ ↦ h.normal, Normal.exists_typicalDiagonal⟩, typicalDyadic.diagonal⟩

/-- A criterion on the actual overlapping odd-prime words. -/
theorem exists_typicalDiagonal_iff_rokickiConstant :
    (∃ k, typicalDiagonal (fun i ↦ (rokickiDigit i : Bit)) k) ↔ rokickiConstant.IsNormal 2 := by
  rw [(typicalMultiplicityLaw_proof _).1, ← exists_collisionDiagonal_iff_normal,
    exists_collisionDiagonal_iff_rokickiConstant]

/-- An upper tail estimate at dyadic samples would suffice for normality of ρ. -/
theorem isNormal_rokickiConstant_of_typicalDyadic
    (h : typicalDyadic (fun i ↦ (rokickiDigit i : Bit))) : rokickiConstant.IsNormal 2 :=
  exists_typicalDiagonal_iff_rokickiConstant.mp ⟨_, h.diagonal⟩

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.typicalMultiplicityLaw_proof
#print axioms RokickiConstant.GapWords.exists_typicalDiagonal_iff_rokickiConstant
#print axioms RokickiConstant.GapWords.isNormal_rokickiConstant_of_typicalDyadic
