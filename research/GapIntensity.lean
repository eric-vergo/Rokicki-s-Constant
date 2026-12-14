/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapIntensityTargets

/-! # Growth of the discounted deficit at an empty forward interval -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem intensityWeight_nonneg (b i L k : ℕ) (x : ℝ) : 0 ≤ intensityWeight b i L k x :=
  pow_nonneg (le_max_right _ _) _

theorem intensityWeight_le_one (b i L k : ℕ) {x : ℝ} (hx : 0 < x) :
    intensityWeight b i L k x ≤ 1 := by
  refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
  refine (sub_le_self _ (by positivity)).trans ?_
  exact sub_le_self _ (by positivity)

/-- A nonzero count at the first prime following the anchor. -/
theorem one_le_futureCount {n : ℕ} {a : ℝ} (h : (blockNumerator n 1 : ℝ) ≤ a) :
    1 ≤ (futureCount n a : ℝ) := by
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have he : blockNumerator n 1 = Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n := by
    simp [blockNumerator]
  suffices 0 < futureCount n a by exact_mod_cast this
  refine card_pos.mpr ⟨blockNumerator n 1, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor h⟩, ?_⟩⟩
  rw [he, Nat.add_sub_of_le hlt.le]
  exact Nat.prime_nth_prime _

theorem residue_or_large {q : ℚ} (hq : (q : ℝ) = primeSeries) (n L : ℕ) :
    (carryResidue q.den n L : ℝ) / q.den = gapTail (n+L) ∨
      (2:ℝ)^L ≤ q.den * gapTail (n+L) := by
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  obtain ⟨z,hz⟩ := integral_gapTail hq n
  have he := residue_identity q.den n L
  rw [hz] at he
  rw [div_eq_iff hp.ne', mul_comm]
  by_cases hm : (carryResidue q.den n L : ℝ) = q.den * gapTail (n+L)
  · exact Or.inl hm
  have hu := lt_of_le_of_ne (residue_le_terminal hq n L) hm
  have hd := sub_pos.mpr hu
  rw [he] at hd
  have ht := pos_of_mul_pos_right hd (by positivity)
  let t := q.den * blockNumerator n L / 2^L
  have hs : ((t:ℕ):ℤ) + 1 < z := by
    exact_mod_cast (show (t:ℝ) + 1 < z by unfold t; linarith)
  have hv : (t:ℝ) + 2 ≤ z := by exact_mod_cast (show (t:ℤ)+2 ≤ z by omega)
  have hw := mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ z - (t:ℝ) - 1 by linarith) (by positivity : 0 ≤ (2:ℝ)^L)
  unfold t at hw
  right
  linarith [(residue_bounds q.den n L).1]

private theorem void_growth {q : ℚ} (hq : (q : ℝ) = primeSeries) (i L k : ℕ) {x : ℝ}
    (hx : 0 < x) (hr : (carryResidue q.den i L : ℝ) / q.den = gapTail (i+L))
    (hg : intensityScale k*x < blockNumerator (i+L) 1) :
    intensityWeight q.den i L k x ≤ intensityWeight q.den (i+1) L k x / 2^k := by
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have hn := (div_le_iff₀ hp).mpr (show (carryResidue q.den (i+1) L:ℝ) ≤
    gapTail (i+1+L)*q.den by rw [mul_comm]; exact residue_le_terminal hq _ _)
  have he := blockNumerator_add_gapTail (i+L) 1
  rw [pow_one, ← Nat.add_right_comm i 1 L] at he
  rw [intensityWeight, intensityWeight, hr, le_div_iff₀ (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [max_mul_of_nonneg _ _ (by norm_num), zero_mul]
  refine max_le_max ?_ le_rfl
  field_simp
  linarith [(div_le_iff₀ hp).mp hn, mul_lt_mul_of_pos_right hg hp,
    congrArg (fun u ↦ u*(q.den:ℝ)) he]

private theorem intensity_step {q : ℚ} (hq : (q : ℝ) = primeSeries) (i L k : ℕ) {x : ℝ}
    (hx : 0 < x) :
    intensityWeight q.den i L k x ≤
      intensityWeight q.den i L k x * futureCount (i+L) (intensityScale k*x) +
        intensityWeight q.den (i+1) L k x / 2^k + q.den * gapTail (i+L) / 2^L := by
  have hw := intensityWeight_nonneg q.den i L k x
  have h₁ := intensityWeight_nonneg q.den (i+1) L k x
  have hp := gapTail_positive (i+L)
  rcases residue_or_large hq i L with hr|hr
  · rcases le_or_gt (blockNumerator (i+L) 1 : ℝ) (intensityScale k*x) with h|h
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_mul_of_one_le_right hw (one_le_futureCount h)) (by positivity)) (by positivity)
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (void_growth hq i L k hx hr h)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) ((intensityWeight_le_one _ _ _ _ hx).trans
      ((one_le_div (by positivity)).mpr hr))

theorem intensityLaw_proof : intensityLaw := by
  intro q hq N L k _ x hx
  let w (i : ℕ) := intensityWeight q.den i L k x
  have ht : ∑ i ∈ Ico N (2*N), (w (i+1)-w i) = w (2*N) - w N := by
    rw [sum_Ico_eq_sub _ (by omega), sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right]
  rw [sum_sub_distrib] at ht
  have hm : ∑ i ∈ Ico N (2*N), w (i+1) ≤ (∑ i ∈ Ico N (2*N), w i) + 1 := by
    have h₀ : 0 ≤ w N := intensityWeight_nonneg _ _ _ _ _
    have h₁ : w (2*N) ≤ 1 := intensityWeight_le_one _ _ _ _ hx
    linarith
  have h := sum_le_sum (s := Ico N (2*N)) (fun i _ ↦ intensity_step hq i L k hx)
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, sum_terminal] at h
  unfold weightMass weightedCount
  have hd := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (2:ℝ)^k)
  rw [add_div] at hd
  have hh : (1:ℝ) / 2^k ≤ 1 := (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  unfold w at hd
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith

end RokickiConstant.GapCarry
