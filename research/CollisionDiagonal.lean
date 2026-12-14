/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CollisionDiagonalTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # One moving word length suffices to test binary normality -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

/-- Appending one bit splits each count into two. The normalized second moment
can only increase under this refinement. -/
theorem collisionRatio_mono (d : ℕ → Bit) (N : ℕ) :
    Monotone (fun L ↦ collisionRatio d L N) := by
  refine monotone_nat_of_le_succ fun L ↦ ?_
  let e := Fin.snocEquiv (fun _ : Fin (L + 1) ↦ Bit)
  have he (w : Word L) : count d w N = ∑ b : Bit, count d (e (b, w)) N := by
    simp only [count, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    have h (b : Bit) : block d (L + 1) m = e (b, w) ↔
        d (m + L) = b ∧ block d L m = w := by
      rw [← Equiv.symm_apply_eq e]
      change (d (m + L), block d L m) = (b, w) ↔ _
      simp
    by_cases hm : block d L m = w <;> simp [h, hm]
  change collisionRatio d L N ≤ collisionRatio d (L + 1) N
  rw [collisionRatio, collisionRatio, ← e.sum_comp, Fintype.sum_prod_type, sum_comm,
    pow_succ, mul_assoc, mul_sum (a := (2 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro w _
  rw [he, Nat.cast_sum, sum_div]
  simpa only [card_univ, ZMod.card, Nat.cast_ofNat] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b : Bit ↦ (count d (e (b, w)) N : ℝ) / N)

/-- Even when all sampled words are distinct, each start collides with itself. -/
theorem collisionRatio_ge_of_card (d : ℕ → Bit) (K N : ℕ) :
    (2 : ℝ) ^ K / N ≤ collisionRatio d K N := by
  by_cases hN : N = 0
  · simp [hN, collisionRatio]
  have hc : (N : ℝ) = ∑ w : Word K, (count d w N : ℝ) := by
    simpa using sum_by_word d (fun _ : Word K ↦ (1 : ℝ)) N
  have hs : (N : ℝ) ≤ ∑ w : Word K, (count d w N : ℝ) ^ 2 := by
    rw [hc]
    apply sum_le_sum
    intro w _
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (count d w N)
  simp only [collisionRatio, div_pow, ← sum_div]
  calc
    _ = (2 : ℝ) ^ K * (N / (N : ℝ) ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (sq_nonneg _))
      (by positivity)

/-- For lengths proportional to the sample, self-pairs alone give an exponential bound. -/
theorem exp_le_of_large_length (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ, 0 < N → δ * N ≤ 4 * K →
      exp (log 2 / 2 * K) ≤ (2 : ℝ) ^ K / N := by
  have hl : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  have h := (tendsto_exp_mul_div_rpow_atTop 1 _ hl).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (4 / δ), eventually_gt_atTop 0] with K hk hK N hN hs
  simp only [Function.comp_apply, rpow_one] at hk
  have hle := (div_le_div_iff₀ hδ (by positivity : 0 < (K : ℝ))).mp hk
  have hne : (N : ℝ) ≤ exp (log 2 / 2 * K) :=
    (mul_le_mul_iff_right₀ hδ).mp (by linarith)
  rw [le_div_iff₀ (by positivity : 0 < (N : ℝ))]
  refine (mul_le_mul_of_nonneg_left hne (exp_pos _).le).trans_eq ?_
  rw [← exp_add, show log 2 / 2 * K + log 2 / 2 * K = K * log 2 by ring,
    Real.exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Nonnormality gives a simultaneous exponential lower bound for every sufficiently
large length on the same infinite set of sample sizes. -/
theorem simultaneousGrowth_of_not_normal {d : ℕ → Bit} (h : ¬Normal d) :
    simultaneousGrowth d := by
  obtain ⟨L, hL, δ, hδ, hf⟩ := frequently_collisionGrowth_of_not_normal h
  obtain ⟨B, hB⟩ := eventually_atTop.1 (exp_le_of_large_length δ hδ)
  let c := min (log 2 / 2) (δ ^ 2 / (32 * L))
  have hc : 0 < c := lt_min (half_pos (log_pos (by norm_num))) (by positivity)
  refine ⟨c, hc, max B L, ?_⟩
  apply (hf.and_eventually (eventually_gt_atTop 0)).mono
  rintro N ⟨hn, hN⟩ K hK
  obtain ⟨hk, hkl⟩ := max_le_iff.mp hK
  rcases le_total (δ * N) (4 * K) with hs | hs
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg K))).trans
      ((hB K hk N hN hs).trans (collisionRatio_ge_of_card d K N))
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
  have hs' : (4 : ℝ) * L * M ≤ δ * N := by linarith
  refine le_trans (exp_le_exp.mpr ?_) ((hn M hs').trans (collisionRatio_mono d N hm))
  calc
    c * K ≤ δ ^ 2 / (32 * L) * (2 * (M * L)) :=
      mul_le_mul (min_le_right _ _) hkr (by positivity) (by positivity)
    _ = δ ^ 2 / 16 * M := by field_simp; ring

/-- Arbitrarily sparse fixed lengths are enough. -/
theorem sparseCollision_iff_normal (d : ℕ → Bit) : sparseCollision d ↔ Normal d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, hc, B, hf⟩ := simultaneousGrowth_of_not_normal hn
    obtain ⟨K, hK, hk⟩ := h (c / 2) (by positivity) (B + 1)
    obtain ⟨N, hn, hu⟩ := (hf.and_eventually hk).exists
    have hh := exp_le_exp.mp ((hn K (by omega)).trans hu)
    have hp : 0 < K := by omega
    exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hc)
      (by positivity : 0 < (K : ℝ)))) hh
  · intro h c hc B
    refine ⟨B + 1, by omega, ?_⟩
    exact (h.tendsto_collisionRatio (B + 1)).eventually
      (ge_mem_nhds (Real.one_lt_exp_iff.mpr (by positivity)))

/-- Any particular growing diagonal with subexponential collision ratio suffices. -/
theorem collisionDiagonal.normal {d : ℕ → Bit} {k : ℕ → ℕ} (h : collisionDiagonal d k) :
    Normal d := by
  by_contra hn
  obtain ⟨c, hc, B, hf⟩ := simultaneousGrowth_of_not_normal hn
  obtain ⟨N, hlow, hhigh, hB⟩ := (hf.and_eventually
    ((h.2 (c / 2) (by positivity)).and (h.1.eventually_ge_atTop (B + 1)))).exists
  have hh := exp_le_exp.mp ((hlow (k N) (by omega)).trans hhigh)
  have hp : 0 < k N := by omega
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hc)
    (by positivity : 0 < (k N : ℝ)))) hh

/-- Under normality one can select a length with collision ratio bounded by two.
The selected length may depend on the observed sample. -/
theorem Normal.exists_bounded_diagonal {d : ℕ → Bit} (h : Normal d) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ N : ℕ in atTop, collisionRatio d (k N) N ≤ 2 := by
  classical
  let k (N : ℕ) := Nat.findGreatest (fun L ↦ collisionRatio d L N ≤ 2) N
  have hb (L : ℕ) := (h.tendsto_collisionRatio L).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine ⟨k, tendsto_atTop.2 fun L ↦ ?_, ?_⟩
  · filter_upwards [hb L, eventually_ge_atTop L] with N hN hL
    exact Nat.le_findGreatest hL hN
  · filter_upwards [hb 0] with N hN
    exact Nat.findGreatest_spec (P := fun L ↦ collisionRatio d L N ≤ 2) (Nat.zero_le N) hN

/-- Normality is equivalent to the existence of some successful diagonal. -/
theorem exists_collisionDiagonal_iff_normal (d : ℕ → Bit) :
    (∃ k, collisionDiagonal d k) ↔ Normal d := by
  constructor
  · rintro ⟨k, h⟩
    exact h.normal
  · intro h
    obtain ⟨k, hk, hb⟩ := h.exists_bounded_diagonal
    refine ⟨k, hk, fun c hc ↦ ?_⟩
    have ht := Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop hc)
    filter_upwards [hb, ht.eventually_ge_atTop 2] with N hN hN'
    exact hN.trans hN'

/-- A diagonal on the actual overlapping odd-prime words. -/
theorem exists_collisionDiagonal_iff_rokickiConstant :
    (∃ k, collisionDiagonal (fun i ↦ (rokickiDigit i : Bit)) k) ↔ rokickiConstant.IsNormal 2 := by
  rw [exists_collisionDiagonal_iff_normal, ← subexponentialCollision_iff_normal,
    subexponentialCollision_iff_rokickiConstant]

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.collisionRatio_ge_of_card
#print axioms RokickiConstant.GapWords.simultaneousGrowth_of_not_normal
#print axioms RokickiConstant.GapWords.sparseCollision_iff_normal
#print axioms RokickiConstant.GapWords.exists_collisionDiagonal_iff_rokickiConstant
