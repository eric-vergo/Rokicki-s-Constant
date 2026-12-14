/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerPeriod
import research.PowerDensity

/-! # Lower mass on a prescribed fraction of the digit indices -/

open Filter Finset Real Topology
namespace RokickiConstant.Stammer
open MarkedMoments

private theorem sign_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |∑ i ∈ range n, (ZMod.χ₄ (oddPrime i) : ℝ)| ≤ ε * n := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (PNT.tendsto_rokickiDigit_mean.const_mul 2)).abs
  norm_num at h
  filter_upwards [eventually_ge_atTop 1, h.eventually_le_const hε] with n hn hu
  have hn' : (0:ℝ) < n := by positivity
  simp_rw [prime_sign_digit]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← mul_div_assoc, show (1:ℝ) = n / (n:ℝ) from (div_self hn'.ne').symm,
    ← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn'] at hu
  exact hu

theorem proportional_index_lower :
    ∀ᶠ n : ℕ in atTop, oddPrime n / (2 * log (oddPrime n)) ≤ (n:ℝ) := by
  have hp : Tendsto (fun x : ℕ ↦ (Nat.count Nat.Prime x : ℝ) * log x / x) atTop
      (𝓝 1) := by
    have h := PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl (by decide) one_pos
    simpa [PNT.classCount, Nat.count_eq_card_filter_range, Nat.mod_one] using h
  filter_upwards [eventually_ge_atTop 2,
    (hp.comp oddPrime_strictMono.tendsto_atTop).eventually_const_le
      (by norm_num : (3:ℝ)/4 < 1)] with n hn h
  have ht : (1:ℝ) < oddPrime n := by exact_mod_cast (prime_oddPrime n).one_lt
  have hl := log_pos ht
  dsimp only [Function.comp_apply] at h
  rw [show Nat.count Nat.Prime (oddPrime n) = n+1 from
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ (by linarith)] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by exact_mod_cast hn) hl.le]

private theorem index_mass {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, |m| ≤ 1 →
      δ * n / 4 ≤ centeredCount (oddPrime n) (oddPrime (n + ⌊δ*n⌋₊)) m := by
  let ε := δ / (4 * (2 + δ))
  have hp : 0 < ε := by unfold ε; positivity
  have he : ε * (2 + δ) = δ / 4 := by unfold ε; field_simp
  have ht : Tendsto (fun n : ℕ ↦ n + ⌊δ*n⌋₊) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n _) tendsto_id
  filter_upwards [sign_bound hp, ht.eventually (sign_bound hp),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/δ)] with n h₀ h₁ hn m hm
  let k := ⌊δ*n⌋₊
  have hk : (k:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have hk' : δ*n/2 ≤ (k:ℝ) := by
    rw [div_le_iff₀ hδ] at hn
    linarith [Nat.lt_floor_add_one (δ*n)]
  have hb : |∑ i ∈ range k, (ZMod.χ₄ (oddPrime (n+i)) : ℝ)| ≤ δ*n/4 := by
    rw [show (∑ i ∈ range k, (ZMod.χ₄ (oddPrime (n+i)) : ℝ)) =
        (∑ i ∈ range (n+k), (ZMod.χ₄ (oddPrime i) : ℝ)) -
        ∑ i ∈ range n, (ZMod.χ₄ (oddPrime i) : ℝ) by rw [sum_range_add]; ring]
    refine (abs_sub _ _).trans ((add_le_add h₁ h₀).trans ?_)
    push_cast
    linarith only [congrArg (fun z : ℝ ↦ z * n) he, mul_le_mul_of_nonneg_left hk hp.le]
  unfold centeredCount
  rw [prime_index_shell_sum, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  have hu := mul_le_mul hm hb (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at hu
  linarith only [hk', (abs_le.mp hu).2]

/-- The smaller of the height and index cutoffs retains a fixed fraction
of the diagonal, simultaneously for all admissible center values. -/
theorem proportional_mass {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hk : 4/δ ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, |m| ≤ 1 →
      let X := oddPrime n
      X / (2 * (K * log X)) ≤ centeredCount X (min (2*X) (oddPrime (n+⌊δ*n⌋₊))) m := by
  filter_upwards [proportional_index_lower, index_mass hδ, oddPrime_strictMono.tendsto_atTop.eventually
    powerDensityLaw_proof] with n hn h hd m hm
  have hp := zero_lt_one.trans_le hK
  have hl : 0 < log (oddPrime n) := log_pos (by exact_mod_cast (prime_oddPrime n).one_lt)
  dsimp only
  rcases le_total (2 * oddPrime n) (oddPrime (n + ⌊δ*n⌋₊)) with ht | ht
  · rw [min_eq_left ht]
    refine le_trans ?_ (hd.2 m hm)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl.le hK) (by norm_num))
  · rw [min_eq_right ht]
    refine le_trans ?_ (h m hm)
    rw [div_le_iff₀ (by positivity)] at hn ⊢
    rw [div_le_iff₀ hδ] at hk
    linarith only [hn, mul_le_mul_of_nonneg_right hk
      (show 0 ≤ (n:ℝ) * log (oddPrime n) by positivity)]

end RokickiConstant.Stammer
