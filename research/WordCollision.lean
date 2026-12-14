/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWordNormality

/-! # Exponential collision growth from a single biased binary word -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

private theorem exp_lower (f : ℕ → ℝ) (N : ℕ) {a : ℝ}
    (h : N * a ≤ ∑ j ∈ range N, f j) :
    N * exp a ≤ ∑ j ∈ range N, exp (f j) := by
  calc
    _ ≤ (∑ j ∈ range N, (f j - a + 1)) * exp a := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      exact (mul_le_mul_of_nonneg_right (add_one_le_exp (f j - a)) (exp_pos a).le).trans_eq
        (by rw [← exp_add, sub_add_cancel])

private theorem collision_lower (d : ℕ → Bit) {L : ℕ} (a : Word L) (M N : ℕ)
    (hn : 0 < (N : ℝ)) {t : ℝ} (ht : |2 * t| ≤ 1)
    (hs : N * ((2 * t) ^ 2 * M) ≤ t * ∑ m ∈ range N, chunkScore a M (block d (M * L) m)) :
    exp ((2 * t) ^ 2 * M) ≤ collisionRatio d (M * L) N := by
  let F (v : Word (M * L)) := exp (t * chunkScore a M v)
  let p (v : Word (M * L)) := (count d v N : ℝ) / N
  let E := exp ((2 * t) ^ 2 * M)
  have he : 0 < E := exp_pos _
  have hmean : E ≤ ∑ v, p v * F v := by
    have h := exp_lower (fun m ↦ t * chunkScore a M (block d (M * L) m)) N
      (a := (2 * t) ^ 2 * M) (by rwa [← mul_sum])
    change N * E ≤ ∑ m ∈ range N, F (block d (M * L) m) at h
    rw [sum_by_word] at h
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [mul_sum]
    convert h using 1
    apply sum_congr rfl
    intro v _
    dsimp [p]
    field_simp
  have hsecond : (∑ v, F v ^ 2) ≤ (2 : ℝ) ^ (M * L) * E := by
    convert chunkScore_exp a M ht using 1
    apply sum_congr rfl
    intro v _
    dsimp [F]
    rw [sq, ← exp_add, mul_assoc, two_mul]
  apply (mul_le_mul_iff_left₀ he).mp
  calc
    _ = E ^ 2 := (sq E).symm
    _ ≤ (∑ v, p v * F v) ^ 2 := pow_le_pow_left₀ he.le hmean _
    _ ≤ (∑ v, p v ^ 2) * ∑ v, F v ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ v, p v ^ 2) * (2 ^ (M * L) * E) :=
      mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm _ ((2 : ℝ) ^ (M * L))]; rfl

/-- A frequency bias survives averaging over disjoint chunks, up to the
boundary loss permitted by the sample-size condition. -/
theorem abs_sum_chunkScore_ge (d : ℕ → Bit) {L : ℕ} (a : Word L) (N M : ℕ) {δ : ℝ}
    (hN : 0 < N) (hsize : 4 * L * M ≤ δ * N)
    (hb : δ ≤ |(count d a N : ℝ) / N - 1 / 2 ^ L|) :
    (M : ℝ) * δ * N / 2 ≤ |∑ m ∈ range N, chunkScore a M (block d (M * L) m)| := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let A := (count d a N : ℝ) - N * (1 / 2 ^ L)
  let B := ∑ m ∈ range N, chunkScore a M (block d (M * L) m)
  have ha : δ * N ≤ |A| := by
    rw [← le_div_iff₀ hn, ← abs_of_pos hn, ← abs_div]
    have he : A / N = (count d a N : ℝ) / N - 1 / 2 ^ L := by
      dsimp [A]
      field_simp
    rwa [he]
  have hba : |B - M * A| ≤ M * (2 * L * M : ℝ) := chunkScore_bound d a N M
  have hB : (M : ℝ) * δ * N / 2 ≤ |B| := by
    have hh := abs_sub B (B - M * A)
    rw [sub_sub_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)] at hh
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg M)]
  exact hB

/-- A persistent bias at one length forces exponentially many more equal-word
pairs than the uniform law at every block multiple within the boundary cutoff. -/
theorem collisionGrowthLaw_proof (d : ℕ → Bit) : collisionGrowthLaw d := by
  intro L a N M δ hN hδ hδ₁ hsize hb
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let B := ∑ m ∈ range N, chunkScore a M (block d (M * L) m)
  have hB : (M : ℝ) * δ * N / 2 ≤ |B| := abs_sum_chunkScore_ge d a N M hN hsize hb
  let t := if 0 ≤ B then δ / 8 else -(δ / 8)
  have ht : |t| = δ / 8 := by
    unfold t
    split <;> simp [abs_of_pos (by positivity : 0 < δ / 8)]
  have hBt : t * B = δ / 8 * |B| := by
    unfold t
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by linarith)]; ring
  have hsq : (2 * t) ^ 2 = δ ^ 2 / 16 := by
    rw [mul_pow, ← sq_abs t, ht]
    ring
  rw [← hsq]
  apply collision_lower d a M N hn
  · rw [abs_mul, ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · change _ ≤ t * B
    rw [hsq, hBt]
    linarith [mul_le_mul_of_nonneg_left hB hδ.le]

/-- Normality gives the optimal limiting collision ratio at every fixed length. -/
theorem Normal.tendsto_collisionRatio {d : ℕ → Bit} (h : Normal d) (L : ℕ) :
    Tendsto (collisionRatio d L) atTop (𝓝 1) := by
  have hc := (tendsto_finsetSum univ fun w _ ↦ (h L w).pow 2).const_mul ((2 : ℝ) ^ L)
  have he : (2 : ℝ) ^ L * (∑ _ : Word L, ((1 : ℝ) / 2 ^ L) ^ 2) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [he] at hc
  exact hc

theorem Normal.boundedCollision {d : ℕ → Bit} (h : Normal d) : boundedCollision d := by
  refine ⟨2, by norm_num, fun L _ ↦ ?_⟩
  exact (h.tendsto_collisionRatio L).eventually (ge_mem_nhds (by norm_num))

theorem boundedCollision.sublinearCollision {d : ℕ → Bit} (h : boundedCollision d) :
    sublinearCollision d := by
  obtain ⟨C, hC, h⟩ := h
  intro L hL ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  have hm : 0 < M := by exact_mod_cast (div_pos hC hε).trans hM
  refine ⟨M, hm, ?_⟩
  filter_upwards [h _ (Nat.mul_pos hm hL)] with N hn
  exact hn.trans ((div_lt_iff₀' hε).mp hM).le

theorem sublinearCollision.subexponentialCollision {d : ℕ → Bit} (h : sublinearCollision d) :
    subexponentialCollision d := by
  intro L hL c hc
  obtain ⟨M, hm, hM⟩ := h L hL c hc
  refine ⟨M, hm, ?_⟩
  filter_upwards [hM] with N hn
  exact hn.trans (by linarith [add_one_le_exp (c * M)])

/-- A single infinite set of prefix lengths simultaneously witnesses the lower
bound for all block multiples up to a positive fraction of each prefix. -/
theorem frequently_collisionGrowth_of_not_normal {d : ℕ → Bit} (h : ¬Normal d) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∀ M : ℕ,
      4 * L * M ≤ δ * N → exp (δ ^ 2 / 16 * M) ≤ collisionRatio d (M * L) N := by
  unfold Normal at h
  push Not at h
  obtain ⟨L, a, h⟩ := h
  have hL : 0 < L := by
    by_contra! he
    have : L = 0 := by omega
    subst L
    apply h
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [count, Subsingleton.elim (block d 0 _) a, (by positivity : (N : ℝ) ≠ 0)]
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, he⟩ := h
  refine ⟨L, hL, min ε 1, by positivity, ?_⟩
  apply (he.and_eventually (eventually_gt_atTop 0)).mono
  rintro N ⟨hn, hN⟩ M hsize
  rw [Real.dist_eq] at hn
  exact collisionGrowthLaw_proof d L a N M _ hN (by positivity) (min_le_right _ _)
    hsize ((min_le_left _ _).trans hn)

/-- Even one eventual upper bound for each length and arbitrarily small
positive exponential rate forces every word to have its uniform frequency. -/
theorem subexponentialCollision.normal {d : ℕ → Bit} (h : subexponentialCollision d) :
    Normal d := by
  by_contra hn
  obtain ⟨L, hL, δ, hδ, hf⟩ := frequently_collisionGrowth_of_not_normal hn
  obtain ⟨M, hm, hM⟩ := h L hL (δ ^ 2 / 32) (by positivity)
  have hs : ∀ᶠ N : ℕ in atTop, (4 : ℝ) * L * M ≤ δ * N :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ).eventually_ge_atTop _
  obtain ⟨N, hlow, hhigh, hsize⟩ := (hf.and_eventually (hM.and hs)).exists
  have ht := exp_le_exp.mp ((hlow M hsize).trans hhigh)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (by linarith [sq_pos_of_pos hδ] :
    δ ^ 2 / 32 < δ ^ 2 / 16) (by positivity : 0 < (M : ℝ)))) ht

/-- Subexponential normalized collisions characterize normality of binary digits. -/
theorem subexponentialCollision_iff_normal (d : ℕ → Bit) :
    subexponentialCollision d ↔ Normal d :=
  ⟨subexponentialCollision.normal, fun h ↦ h.boundedCollision.sublinearCollision.subexponentialCollision⟩

/-- The original constant, with the overlapping words starting at the actual odd primes. -/
theorem subexponentialCollision_iff_rokickiConstant :
    subexponentialCollision (fun i ↦ (rokickiDigit i : Bit)) ↔ rokickiConstant.IsNormal 2 := by
  rw [subexponentialCollision_iff_normal, normal_iff_isNormalSeq,
    isNormal_rokickiConstant_iff_isNormalSeq]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (rokickiDigit_le_one _))]

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.collisionGrowthLaw_proof
#print axioms RokickiConstant.GapWords.frequently_collisionGrowth_of_not_normal
#print axioms RokickiConstant.GapWords.subexponentialCollision_iff_rokickiConstant
