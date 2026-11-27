/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.NumberTheory.Bertrand
import RokickiConstant.General.ErdosPrimeSeries

/-!
# The size of the prime-bit coordinates

For `j ≥ 1` write `a = π(2 ^ j)` and `L = π(2 ^ (j + 1)) - π(2 ^ j)`, where `π` is
`Nat.primeCounting`, which counts the prime `2`. The odd primes below `2 ^ j` are the first
`a - 1` odd primes, and they all have bit `j` equal to `0`. By Bertrand's postulate the next
`L ≥ 1` odd primes lie in `(2 ^ j, 2 ^ (j + 1))`, so they all have bit `j` equal to `1`. By
Dirichlet's theorem both bit values recur later. Hence in one-based positions the binary
expansion of the coordinate `ρⱼ` starts with `a - 1` zeros and then `L` ones, and
$$`2^{-a} < \rho_j < 2^{1-a}, \qquad 1 - 2^{-L} < 2^{a-1} \rho_j < 1.`
In particular `π(2 ^ j)` is recovered from `ρⱼ` by the integer logarithm, and the coordinates
decrease strictly to `0`.

If the dyadic prime counts `L` tend to infinity, the first run determines the coordinate
asymptotically, `2 ^ (a - 1) ρⱼ → 1`. In that case successive terms `2 ^ j ρⱼ` of the weighted
coordinate series have ratio tending to `0`. The remainder of the Erdős prime series after
the `k`-bit section is therefore asymptotic to its first omitted term,
`S - Sₖ ∼ 2 ^ (k - π(2 ^ k))`. The prime number theorem supplies the hypothesis on `L`.

## Main statements

* `RokickiConstant.primeBit_eq_zero_of_add_one_lt`: the first `a - 1` digits of `ρⱼ` are zero.
* `RokickiConstant.primeBit_eq_one_of_le_of_lt`: the next `L` digits of `ρⱼ` are one.
* `Real.one_sub_zpow_lt_zpow_mul_primeBitCoordinate`, `Real.zpow_mul_primeBitCoordinate_lt_one`,
  `Real.zpow_neg_lt_primeBitCoordinate`, `Real.primeBitCoordinate_lt_zpow`: the dyadic bounds.
* `Int.log_primeBitCoordinate`, `Real.floor_neg_logb_primeBitCoordinate_add_one`: recovery of
  `π(2 ^ j)`.
* `Real.strictAnti_primeBitCoordinate`, `Real.tendsto_primeBitCoordinate_atTop`.
* `Real.tendsto_zpow_mul_primeBitCoordinate`: `2 ^ (a - 1) ρⱼ → 1` if `L → ∞`.
* `RokickiConstant.ErdosPrimeSeries.tendsto_primeSeries_sub_bitSection_div`:
  `(S - Sₖ) / 2 ^ (k - π(2 ^ k)) → 1` if `L → ∞`.

## Tags

prime-bit coordinates, binary expansion, prime counting function, Bertrand's postulate
-/

open Filter Finset Real
open scoped Topology

namespace RokickiConstant

/-- The `k`-th odd prime is at most `x` exactly when `x` bounds at least `k + 2` primes. -/
theorem oddPrime_le_iff_add_two_le_primeCounting {k x : ℕ} :
    oddPrime k ≤ x ↔ k + 2 ≤ x.primeCounting := by
  refine ⟨fun h ↦ primeCounting_oddPrime k ▸ Nat.monotone_primeCounting h, fun h ↦ ?_⟩
  exact Nat.lt_succ_iff.mp
    (Nat.nth_lt_of_lt_count (show k + 1 < Nat.count Nat.Prime (x + 1) from h))

/-- Bertrand's postulate, as an increase of the prime count over each doubling. -/
theorem primeCounting_lt_primeCounting_two_mul {n : ℕ} (hn : n ≠ 0) :
    n.primeCounting < (2 * n).primeCounting := by
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  calc n.primeCounting ≤ Nat.count Nat.Prime p := Nat.count_monotone _ (by omega)
    _ < Nat.count Nat.Prime (p + 1) := Nat.count_strict_mono hp (by omega)
    _ ≤ _ := Nat.monotone_primeCounting hp2

/-- The dyadic prime counts increase strictly. -/
theorem primeCounting_two_pow_lt_succ (j : ℕ) :
    (2 ^ j : ℕ).primeCounting < (2 ^ (j + 1) : ℕ).primeCounting := by
  rw [pow_succ']
  exact primeCounting_lt_primeCounting_two_mul (by positivity)

/-- The dyadic prime count at `2 ^ j` is at least `j`. -/
theorem le_primeCounting_two_pow (j : ℕ) : j ≤ (2 ^ j : ℕ).primeCounting := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact ih.trans_lt (primeCounting_two_pow_lt_succ j)

private theorem oddPrime_odd (k : ℕ) : oddPrime k % 2 = 1 := by
  rcases oddPrime_mod_four k with h | h <;> omega

/-- In one-based positions `1, …, π(2 ^ j) - 1` the digits of `ρⱼ` are `0`: these odd primes
are below `2 ^ j`. -/
theorem primeBit_eq_zero_of_add_one_lt {j k : ℕ} (hj : 1 ≤ j)
    (hk : k + 1 < (2 ^ j : ℕ).primeCounting) : primeBit j k = 0 := by
  have hle := oddPrime_le_iff_add_two_le_primeCounting (k := k) (x := 2 ^ j) |>.mpr (by omega)
  have hne : oddPrime k ≠ 2 ^ j := fun h ↦ by
    have := oddPrime_odd k
    rw [h, show j = j - 1 + 1 by omega, pow_succ] at this
    omega
  rw [primeBit, Nat.div_eq_of_lt (lt_of_le_of_ne hle hne)]

/-- In one-based positions `π(2 ^ j), …, π(2 ^ (j + 1)) - 1` the digits of `ρⱼ` are `1`: these
odd primes lie between `2 ^ j` and `2 ^ (j + 1)`. -/
theorem primeBit_eq_one_of_le_of_lt {j k : ℕ}
    (hk₁ : (2 ^ j : ℕ).primeCounting ≤ k + 1) (hk₂ : k + 1 < (2 ^ (j + 1) : ℕ).primeCounting) :
    primeBit j k = 1 := by
  have hle := oddPrime_le_iff_add_two_le_primeCounting (k := k) (x := 2 ^ (j + 1)) |>.mpr (by omega)
  have hlt : 2 ^ j < oddPrime k := by
    by_contra! h
    have := oddPrime_le_iff_add_two_le_primeCounting.mp h
    omega
  have hne : oddPrime k ≠ 2 ^ (j + 1) := fun h ↦ by
    have := oddPrime_odd k
    rw [h, pow_succ] at this
    omega
  have hlt' : oddPrime k < 2 ^ j * 2 := pow_succ 2 j ▸ lt_of_le_of_ne hle hne
  rw [primeBit, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt'),
    Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]

/-- For `j ≥ 1` the digits of `ρⱼ` are not eventually `0`: by Dirichlet's theorem there are
infinitely many primes `p ≡ 2 ^ j + 1 (mod 2 ^ (j + 1))`, and bit `j` of each of them is `1`. -/
theorem primeBit_frequently_ne_zero {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∃ k, N ≤ k ∧ primeBit j k ≠ 0 := by
  have : NeZero (2 ^ (j + 1)) := ⟨by positivity⟩
  have hu : IsUnit ((2 ^ j + 1 : ℕ) : ZMod (2 ^ (j + 1))) := by
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ?_)
    rw [Nat.odd_add_one, Nat.not_odd_iff_even]
    exact (Nat.even_pow' (by omega)).mpr even_two
  obtain ⟨p, hpN, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (oddPrime N)
  have h3 : 3 ≤ p := by
    have := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le N)
    omega
  obtain ⟨k, rfl⟩ := exists_oddPrime_eq hp h3
  have h2 : 1 < 2 ^ j := Nat.one_lt_two_pow (by omega)
  have hmod : oddPrime k % 2 ^ (j + 1) = 2 ^ j + 1 := by
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp hpa, pow_succ]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨k, (oddPrime_strictMono.lt_iff_lt.mp hpN).le, ?_⟩
  rw [primeBit, ← Nat.mod_mul_right_div_self, ← pow_succ, hmod,
    Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
  exact one_ne_zero

end RokickiConstant

section BinaryRuns

variable {d : ℕ → ℕ}

open RokickiConstant

/-- A run of zeros at the start of a binary expansion scales its tail. -/
private theorem two_pow_mul_binaryTail_zero_of_run (hd : ∀ k, d k ≤ 1) {m : ℕ}
    (h : ∀ k < m, d k = 0) : 2 ^ m * binaryTail d 0 = binaryTail d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun k hk ↦ h k (by omega)
    rw [binaryTail_succ hd, h m (by omega)]
    push_cast
    linear_combination 2 * ih'

/-- A run of ones doubles the distance of the tail from `1` at each step. -/
private theorem two_pow_mul_one_sub_binaryTail_of_run (hd : ∀ k, d k ≤ 1) {n l : ℕ}
    (h : ∀ i < l, d (n + i) = 1) : 2 ^ l * (1 - binaryTail d n) = 1 - binaryTail d (n + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have ih' := ih fun i hi ↦ h i (by omega)
    rw [← add_assoc, binaryTail_succ hd, h l (by omega)]
    push_cast
    linear_combination 2 * ih'

end BinaryRuns

namespace Real

open RokickiConstant

/-- Every prime-bit coordinate is positive. -/
theorem primeBitCoordinate_pos (j : ℕ) : 0 < primeBitCoordinate j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [primeBitCoordinate_zero]
    exact one_pos
  rw [primeBitCoordinate, ← binaryTail_zero]
  exact binaryTail_pos (primeBit_le_one j) (primeBit_frequently_ne_zero hj) 0

/-- The scaled coordinate `2 ^ (a - 1) ρⱼ` is `1 - (1 - t) / 2 ^ L` for a tail `t ∈ (0, 1)`. -/
private theorem exists_zpow_mul_primeBitCoordinate_eq {j : ℕ} (hj : 1 ≤ j) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (2 : ℝ) ^ (((2 ^ j : ℕ).primeCounting : ℤ) - 1) * primeBitCoordinate j =
        1 - (1 - t) * (2 : ℝ) ^ (-(((2 ^ (j + 1) : ℕ).primeCounting -
          (2 ^ j : ℕ).primeCounting : ℕ) : ℤ)) := by
  set a := (2 ^ j : ℕ).primeCounting
  set L := (2 ^ (j + 1) : ℕ).primeCounting - a
  have ha : 1 ≤ a := le_primeCounting_two_pow j |>.trans' hj
  have haL : a + L = (2 ^ (j + 1) : ℕ).primeCounting := by
    have := primeCounting_two_pow_lt_succ j
    omega
  have hd := primeBit_le_one j
  refine ⟨binaryTail (primeBit j) (a - 1 + L),
    binaryTail_pos hd (primeBit_frequently_ne_zero hj) _,
    binaryTail_lt_one hd (primeBit_frequently_ne_one hj) _, ?_⟩
  have h₀ := two_pow_mul_binaryTail_zero_of_run hd (m := a - 1) fun k hk ↦
    primeBit_eq_zero_of_add_one_lt hj (by omega)
  have h₁ := two_pow_mul_one_sub_binaryTail_of_run hd (n := a - 1) (l := L) fun i hi ↦
    primeBit_eq_one_of_le_of_lt (by omega) (by omega)
  rw [binaryTail_zero, ← primeBitCoordinate] at h₀
  have hz : (2 : ℝ) ^ ((a : ℤ) - 1) = 2 ^ (a - 1) := by
    rw [← zpow_natCast]
    congr 1
    omega
  rw [hz, h₀, zpow_neg, zpow_natCast, ← h₁]
  field_simp
  ring

/-- **The first run of ones.** `1 - 2 ^ (-L) < 2 ^ (a - 1) ρⱼ` for `j ≥ 1`. -/
theorem one_sub_zpow_lt_zpow_mul_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) :
    1 - (2 : ℝ) ^ (-(((2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting : ℕ) : ℤ)) <
      (2 : ℝ) ^ (((2 ^ j : ℕ).primeCounting : ℤ) - 1) * primeBitCoordinate j := by
  obtain ⟨t, ht₀, ht₁, h⟩ := exists_zpow_mul_primeBitCoordinate_eq hj
  rw [h]
  have : 0 < (2 : ℝ) ^ (-(((2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting : ℕ) : ℤ)) :=
    by positivity
  nlinarith

/-- `2 ^ (a - 1) ρⱼ < 1` for `j ≥ 1`. -/
theorem zpow_mul_primeBitCoordinate_lt_one {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ (((2 ^ j : ℕ).primeCounting : ℤ) - 1) * primeBitCoordinate j < 1 := by
  obtain ⟨t, ht₀, ht₁, h⟩ := exists_zpow_mul_primeBitCoordinate_eq hj
  rw [h]
  have : 0 < (2 : ℝ) ^ (-(((2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting : ℕ) : ℤ)) :=
    by positivity
  nlinarith

/-- **Lower size bound.** `2 ^ (-π(2 ^ j)) < ρⱼ` for `j ≥ 1`. -/
theorem zpow_neg_lt_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ (-((2 ^ j : ℕ).primeCounting : ℤ)) < primeBitCoordinate j := by
  have h := one_sub_zpow_lt_zpow_mul_primeBitCoordinate hj
  have hL : (2 : ℝ) ^ (-(((2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting : ℕ) : ℤ))
      ≤ 1 / 2 := by
    have := primeCounting_two_pow_lt_succ j
    exact (zpow_le_zpow_right₀ one_le_two (show _ ≤ (-1 : ℤ) by omega)).trans_eq (by norm_num)
  have hx : 1 / 2 < (2 : ℝ) ^ (((2 ^ j : ℕ).primeCounting : ℤ) - 1) * primeBitCoordinate j := by
    linarith
  set a : ℤ := ((2 ^ j : ℕ).primeCounting : ℤ)
  have hp : (0 : ℝ) < 2 ^ (-(a - 1)) := by positivity
  have hm : (2 : ℝ) ^ (-(a - 1)) * 2 ^ (a - 1) = 1 := by
    rw [← zpow_add₀ two_ne_zero]
    simp
  have he : (2 : ℝ) ^ (-a) = 2 ^ (-(a - 1)) * (1 / 2) := by
    rw [show -a = -(a - 1) + -1 by ring, zpow_add₀ two_ne_zero]
    norm_num
  rw [he]
  calc 2 ^ (-(a - 1)) * (1 / 2 : ℝ) < 2 ^ (-(a - 1)) * (2 ^ (a - 1) * primeBitCoordinate j) :=
        mul_lt_mul_of_pos_left hx hp
    _ = _ := by rw [← mul_assoc, hm, one_mul]

/-- **Upper size bound.** `ρⱼ < 2 ^ (1 - π(2 ^ j))` for `j ≥ 1`. -/
theorem primeBitCoordinate_lt_zpow {j : ℕ} (hj : 1 ≤ j) :
    primeBitCoordinate j < (2 : ℝ) ^ (1 - ((2 ^ j : ℕ).primeCounting : ℤ)) := by
  have h := zpow_mul_primeBitCoordinate_lt_one hj
  set a : ℤ := ((2 ^ j : ℕ).primeCounting : ℤ)
  have hp : (0 : ℝ) < 2 ^ (a - 1) := by positivity
  rw [show 1 - a = -(a - 1) by ring, zpow_neg, lt_inv_comm₀ (primeBitCoordinate_pos j) hp,
    ← one_div, lt_div_iff₀ (primeBitCoordinate_pos j)]
  simpa [mul_comm] using h

/-- **Recovery of `π(2 ^ j)` by the integer logarithm.** -/
theorem _root_.Int.log_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) :
    Int.log 2 (primeBitCoordinate j) = -((2 ^ j : ℕ).primeCounting : ℤ) := by
  have hp := primeBitCoordinate_pos j
  refine le_antisymm ?_ ?_
  · have := (Int.lt_zpow_iff_log_lt (b := 2) one_lt_two hp).mp
      (by exact_mod_cast (show primeBitCoordinate j < (2 : ℝ) ^ (-(_ : ℤ) + 1) by
        rw [neg_add_eq_sub]; exact primeBitCoordinate_lt_zpow hj))
    omega
  · exact (Int.zpow_le_iff_le_log (b := 2) one_lt_two hp).mp
      (by exact_mod_cast (zpow_neg_lt_primeBitCoordinate hj).le)

/-- **Recovery of `π(2 ^ j)` by the ceiling logarithm.** -/
theorem _root_.Int.clog_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) :
    Int.clog 2 (primeBitCoordinate j) = 1 - ((2 ^ j : ℕ).primeCounting : ℤ) := by
  have hp := primeBitCoordinate_pos j
  refine le_antisymm ?_ ?_
  · exact (Int.le_zpow_iff_clog_le (b := 2) one_lt_two hp).mp
      (by exact_mod_cast (primeBitCoordinate_lt_zpow hj).le)
  · have := (Int.zpow_lt_iff_lt_clog (b := 2) one_lt_two hp).mp
      (by exact_mod_cast (show (2 : ℝ) ^ (1 - (_ : ℤ) - 1) < primeBitCoordinate j by
        rw [sub_sub_cancel_left]; exact zpow_neg_lt_primeBitCoordinate hj))
    omega

/-- **Recovery of `π(2 ^ j)` by the real logarithm.** `π(2 ^ j) = ⌊-log₂ ρⱼ⌋ + 1`. -/
theorem floor_neg_logb_primeBitCoordinate_add_one {j : ℕ} (hj : 1 ≤ j) :
    ⌊-logb 2 (primeBitCoordinate j)⌋ + 1 = ((2 ^ j : ℕ).primeCounting : ℤ) := by
  have h := Real.ceil_logb_natCast (b := 2) (primeBitCoordinate_pos j).le
  rw [Nat.cast_ofNat] at h
  rw [Int.floor_neg, h, Int.clog_primeBitCoordinate hj]
  ring

/-- **The coordinates decrease strictly**, starting from `ρ₀ = 1`. -/
theorem strictAnti_primeBitCoordinate : StrictAnti primeBitCoordinate := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [primeBitCoordinate_zero]
    exact primeBitCoordinate_lt_one le_rfl
  calc primeBitCoordinate (j + 1)
      < (2 : ℝ) ^ (1 - ((2 ^ (j + 1) : ℕ).primeCounting : ℤ)) :=
        primeBitCoordinate_lt_zpow (by omega)
    _ ≤ (2 : ℝ) ^ (-((2 ^ j : ℕ).primeCounting : ℤ)) := by
        have := primeCounting_two_pow_lt_succ j
        exact zpow_le_zpow_right₀ one_le_two (by omega)
    _ < primeBitCoordinate j := zpow_neg_lt_primeBitCoordinate hj

/-- **The coordinates tend to `0`**, since `ρⱼ < 2 ^ (1 - π(2 ^ j)) ≤ 2 ^ (1 - j)`. -/
theorem tendsto_primeBitCoordinate_atTop : Tendsto primeBitCoordinate atTop (𝓝 0) := by
  have hg : Tendsto (fun j : ℕ ↦ 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun j ↦ (primeBitCoordinate_pos j).le) ?_ hg
  filter_upwards [eventually_ge_atTop 1] with j hj
  refine (primeBitCoordinate_lt_zpow hj).le.trans ?_
  calc (2 : ℝ) ^ (1 - ((2 ^ j : ℕ).primeCounting : ℤ)) ≤ 2 ^ (1 - (j : ℤ)) :=
        zpow_le_zpow_right₀ one_le_two (by have := le_primeCounting_two_pow j; omega)
    _ = _ := by
        rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, div_pow, one_pow]
        ring

/-- **Asymptotic size of a coordinate.** If the dyadic prime counts
`π(2 ^ (j + 1)) - π(2 ^ j)` tend to infinity, then `2 ^ (π(2 ^ j) - 1) ρⱼ → 1`. -/
theorem tendsto_zpow_mul_primeBitCoordinate
    (hL : Tendsto (fun j : ℕ ↦ (2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting)
      atTop atTop) :
    Tendsto (fun j : ℕ ↦
      (2 : ℝ) ^ (((2 ^ j : ℕ).primeCounting : ℤ) - 1) * primeBitCoordinate j) atTop (𝓝 1) := by
  have hz : Tendsto (fun j : ℕ ↦ 1 - (2 : ℝ) ^ (-(((2 ^ (j + 1) : ℕ).primeCounting -
      (2 ^ j : ℕ).primeCounting : ℕ) : ℤ))) atTop (𝓝 1) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).comp hL
    simpa [Function.comp_def, zpow_neg, inv_pow] using h.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact (one_sub_zpow_lt_zpow_mul_primeBitCoordinate hj).le
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact (zpow_mul_primeBitCoordinate_lt_one hj).le

end Real

namespace RokickiConstant.ErdosPrimeSeries

open RokickiConstant

/-- The remainder after the `k`-bit section collects the omitted bit coordinates. -/
theorem primeSeries_sub_bitSection (k : ℕ) :
    primeSeries - bitSection k =
      (∑' j : ℕ, (2 : ℝ) ^ (j + k) * primeBitCoordinate (j + k)) / 2 := by
  have h := hasSum_weighted_primeBitCoordinate
  have hk := h.summable.sum_add_tsum_nat_add k
  rw [h.tsum_eq] at hk
  rw [bitSection_eq_sum]
  linarith

/-- A positive series whose successive terms eventually shrink by every positive factor has
tail asymptotic to its first term. -/
private theorem tendsto_tsum_nat_add_div {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hs : Summable u)
    (hr : ∀ ε > 0, ∀ᶠ j in atTop, u (j + 1) ≤ ε * u j) :
    Tendsto (fun k ↦ (∑' i, u (i + k)) / u k) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := min (1 / 2) (δ / 4) with hε
  have hε₀ : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 / 2 := min_le_left _ _
  have hε₂ : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr ε hε₀)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hb (i : ℕ) : u (i + 1 + k) ≤ ε ^ (i + 1) * u k := by
    induction i with
    | zero => simpa [add_comm] using hN k hk
    | succ i ih =>
      calc u (i + 1 + 1 + k) = u (i + 1 + k + 1) := by ring_nf
        _ ≤ ε * u (i + 1 + k) := hN _ (by omega)
        _ ≤ ε * (ε ^ (i + 1) * u k) := by gcongr
        _ = _ := by ring
  have hs' : Summable fun i ↦ u (i + 1 + k) :=
    (summable_nat_add_iff (k + 1)).mpr hs |>.congr fun i ↦ by ring_nf
  have hg : Summable fun i : ℕ ↦ ε ^ (i + 1) * u k :=
    ((summable_geometric_of_lt_one hε₀.le (by linarith)).mul_left (ε * u k)).congr
      fun i ↦ by ring
  have hsplit : ∑' i, u (i + k) = u k + ∑' i, u (i + 1 + k) := by
    rw [((summable_nat_add_iff k).mpr hs).tsum_eq_zero_add]
    simp only [zero_add]
  have hle : ∑' i, u (i + 1 + k) ≤ ε / (1 - ε) * u k := by
    refine (hs'.tsum_le_tsum hb hg).trans_eq ?_
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hε₀.le (by linarith)]
    field_simp
  have h0 : 0 ≤ ∑' i, u (i + 1 + k) := tsum_nonneg fun i ↦ (hu _).le
  have huk := hu k
  rw [Real.dist_eq, hsplit, add_div, div_self huk.ne', add_sub_cancel_left,
    abs_of_nonneg (div_nonneg h0 huk.le), div_lt_iff₀ huk]
  have : ε / (1 - ε) ≤ 2 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- **The bit-truncation error of the Erdős prime series.** If the dyadic prime counts
`π(2 ^ (j + 1)) - π(2 ^ j)` tend to infinity, then
`S - Sₖ ∼ 2 ^ (k - π(2 ^ k))`, where `S = ∑ pₙ / 2 ^ n` and `Sₖ` keeps the lowest `k` bits
of every odd prime. -/
theorem tendsto_primeSeries_sub_bitSection_div
    (hL : Tendsto (fun j : ℕ ↦ (2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting)
      atTop atTop) :
    Tendsto (fun k : ℕ ↦ (primeSeries - bitSection k) /
      (2 : ℝ) ^ ((k : ℤ) - ((2 ^ k : ℕ).primeCounting : ℤ))) atTop (𝓝 1) := by
  set u : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * primeBitCoordinate j with hu_def
  have hu (j : ℕ) : 0 < u j := mul_pos (by positivity) (primeBitCoordinate_pos j)
  have hr : ∀ ε > 0, ∀ᶠ j in atTop, u (j + 1) ≤ ε * u j := by
    intro ε hε
    have h4 : Tendsto (fun j : ℕ ↦ 4 * ((2 : ℝ) ^ ((2 ^ (j + 1) : ℕ).primeCounting -
        (2 ^ j : ℕ).primeCounting))⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
        (by norm_num) (by norm_num)).comp hL).const_mul 4
    filter_upwards [eventually_ge_atTop 1, h4.eventually (ge_mem_nhds hε)] with j hj hjε
    have hmono := primeCounting_two_pow_lt_succ j
    have h₁ := primeBitCoordinate_lt_zpow (j := j + 1) (by omega)
    have h₀ := zpow_neg_lt_primeBitCoordinate hj
    set a := (2 ^ j : ℕ).primeCounting
    set b := (2 ^ (j + 1) : ℕ).primeCounting
    set q : ℝ := ((2 : ℝ) ^ (b - a))⁻¹
    have hpow : (2 : ℝ) ^ (1 - (b : ℤ)) = 2 * q * 2 ^ (-(a : ℤ)) := by
      rw [show (1 : ℤ) - b = 1 + -((b - a : ℕ) : ℤ) + -(a : ℤ) by push_cast [hmono.le]; ring,
        zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one, zpow_neg, zpow_natCast]
    calc u (j + 1) = 2 * 2 ^ j * primeBitCoordinate (j + 1) := by
          simp only [u, pow_succ]; ring
      _ ≤ 2 * 2 ^ j * (2 * q * primeBitCoordinate j) := by
          gcongr
          calc primeBitCoordinate (j + 1) ≤ _ := h₁.le
            _ = 2 * q * 2 ^ (-(a : ℤ)) := hpow
            _ ≤ _ := by gcongr
      _ = (4 * q) * u j := by simp only [u]; ring
      _ ≤ ε * u j := by gcongr; exact (hu j).le
  have hs : Summable u := hasSum_weighted_primeBitCoordinate.summable
  have h := (tendsto_tsum_nat_add_div hu hs hr).mul (Real.tendsto_zpow_mul_primeBitCoordinate hL)
  rw [mul_one] at h
  refine h.congr fun k ↦ ?_
  have hρ := (primeBitCoordinate_pos k).ne'
  rw [primeSeries_sub_bitSection, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_one,
    zpow_natCast, zpow_natCast]
  simp only [u]
  field_simp

end RokickiConstant.ErdosPrimeSeries
