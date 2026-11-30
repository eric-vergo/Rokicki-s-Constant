/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdDecoding
import research.PrimeSeriesTailBound

/-! # Effective interval for finite sections of the positive threshold expansion -/

open Finset
namespace RokickiConstant.ErdosPrimeSeries

/-- Quotient numerator at a strict prime - height cutoff. The initial 2 remains fully retained. -/
def quotientPrefix (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => if x.Prime then 2 * quotientPrefix k x + (if x = 2 then 0 else x / 2 ^ k)
    else quotientPrefix k x

private noncomputable def qterm (k n : ℕ) : ℝ :=
  ((if Nat.nth Nat.Prime n = 2 then 0 else Nat.nth Nat.Prime n / 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)

private theorem qsum (k : ℕ) (hk : 1 ≤ k) :
    HasSum (qterm k) ((primeSeries - bitSection k) / 2 ^ k) := by
  have he := (hasSum_thresholdMass hk).tsum_eq
  rw [positiveThresholdIdentity k hk, mul_div_cancel_left₀ _ (by positivity), he]
  have H : Summable fun n : ℕ ↦ ((oddPrime n / 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 2) := by
    apply Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.div_le_self (oddPrime n) (2 ^ k))
        (by positivity)) ((summable_nat_add_iff 1).mpr summable_primeSeries)
  have hh : (fun n ↦ qterm k (n + 1)) = (fun n : ℕ ↦ ((oddPrime n / 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 2)) := by
    funext n
    have hn : oddPrime n ≠ 2 := by rcases RokickiConstant.oddPrime_mod_four n with h | h <;> omega
    change ((if oddPrime n = 2 then 0 else oddPrime n / 2 ^ k : ℕ) : ℝ) / _ = _
    simp [hn]
  have hz : qterm k 0 = 0 := by simp [qterm,Nat.nth_prime_zero_eq_two]
  have ht := (hasSum_nat_add_iff (f := qterm k) 1).mp (hh ▸ H.hasSum)
  simpa only [Finset.sum_range_one, hz, add_zero, zero_add, hh] using ht

private theorem quotientPrefix_spec (k x : ℕ) :
    (∑ n ∈ range (Nat.count Nat.Prime x), qterm k n) =
      (quotientPrefix k x : ℝ) / 2 ^ Nat.count Nat.Prime x := by
  induction x with
  | zero => simp [quotientPrefix]
  | succ x ih =>
    by_cases hx : x.Prime
    · simp only [Nat.count_succ, hx, ite_true, Finset.sum_range_succ, ih]
      simp only [qterm,
        Nat.nth_count hx, quotientPrefix, hx, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [pow_succ]
      field_simp
    · simpa [Nat.count_succ,hx,quotientPrefix] using ih

/-- A finite interval for the normalized omitted value. The cutoff contains N + 1 primes.
Multiplying the residual by 2 ^ k bounds it by the tail of the full prime series. -/
theorem quotientPrefix_enclosure {k N x : ℕ} (hk : 1 ≤ k)
    (hcount : Nat.count Nat.Prime x = N + 1) :
    (primeSeries - bitSection k) / 2 ^ k - (quotientPrefix k x : ℝ) / 2 ^ (N + 1) ∈
      Set.Icc 0 (16 * (((N : ℝ) + 4) ^ 2 + 2 * (N + 4) + 3) / (2 ^ (N + 1) * 2 ^ k)) := by
  let f (n : ℕ) := (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)
  let s := N + 1
  have hs := (qsum k hk).summable.sum_add_tsum_nat_add s
  have hprefix := quotientPrefix_spec k x
  rw [hcount] at hprefix
  rw [(qsum k hk).tsum_eq, hprefix] at hs
  have hf := summable_primeSeries.sum_add_tsum_nat_add s
  have hfull := (primeSeries_sub_prefix N).2
  change (∑ i ∈ range s, f i) + (∑' i, f (i + s)) = primeSeries at hf
  have hbound (n : ℕ) : qterm k n ≤ f n / 2 ^ k := by
    have ht : (if Nat.nth Nat.Prime n = 2 then 0 else Nat.nth Nat.Prime n / 2 ^ k) * 2 ^ k ≤
        Nat.nth Nat.Prime n := by
      split_ifs
      · simp
      · exact Nat.div_mul_le_self _ _
    have hc := (show ((if Nat.nth Nat.Prime n = 2 then 0 else Nat.nth Nat.Prime n / 2 ^ k : ℕ) : ℝ) *
        2 ^ k ≤ (Nat.nth Nat.Prime n : ℝ) by exact_mod_cast ht)
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [qterm,f]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hle := ((summable_nat_add_iff s).mpr (qsum k hk).summable).tsum_le_tsum
    (fun i ↦ hbound (i + s)) (((summable_nat_add_iff s).mpr summable_primeSeries).div_const (2 ^ k : ℝ))
  change _ ≤ ∑' i, f (i + s) / 2 ^ k at hle
  rw [tsum_div_const] at hle
  have hpos : 0 ≤ ∑' i, qterm k (i + s) := tsum_nonneg fun i ↦ by unfold qterm; positivity
  change primeSeries - (∑ i ∈ range s, f i) ≤ _ at hfull
  have hfull' := div_le_div_of_nonneg_right (show (∑' i, f (i + s)) ≤ _ by linarith)
    (by positivity : 0 ≤ (2:ℝ) ^ k)
  rw [div_div] at hfull'
  change _ - _ ∈ Set.Icc _ _
  constructor <;> linarith

/-- At depth three the normalized omitted value starts with binary ones at positions
4, 6 and 9. The first 22 primes, all below 80, certify the complete prefix. -/
theorem threshold_prefix_eight :
    ⌊512 * ((primeSeries - bitSection 3) / 8)⌋ = 41 := by
  have hh : Nat.count Nat.Prime 80 = 22 ∧ quotientPrefix 3 80 = 339147 := by decide +kernel
  obtain ⟨hl,hu⟩ := quotientPrefix_enclosure (k := 3) (N := 21) (by decide) hh.1
  rw [hh.2] at hl hu
  apply Int.floor_eq_iff.mpr
  norm_num at hl hu ⊢
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Kernel reduction computes prime counts by trial division.
/-- At depth three, height multipliers 25 and 26 share position 46 and the actual digit
there is zero. The exact floor uses all 62 primes below the strict cutoff 300. -/
theorem threshold_collision_eight :
    (200 : ℕ).primeCounting = 46 ∧ (208 : ℕ).primeCounting = 46 ∧
    ⌊(2 : ℝ) ^ 46 * ((primeSeries - bitSection 3) / 8)⌋ = 5690123605722 := by
  have hh : Nat.count Nat.Prime 300 = 62 ∧ quotientPrefix 3 300 = 372907940624652086 := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨hl,hu⟩ := quotientPrefix_enclosure (k := 3) (N := 61) (by decide) hh.1
  rw [hh.2] at hl hu
  apply Int.floor_eq_iff.mpr
  norm_num at hl hu ⊢
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Kernel reduction computes prime counts by trial division.
/-- All comparisons between consecutive positive multipliers preceding 25 and 26
are strict. Thus the equal counts at 200 and 208 are the first duplicate. -/
theorem first_threshold_collision_eight :
    ∀ m : Fin 24, ((m.val + 1) * 8).primeCounting < ((m.val + 2) * 8).primeCounting := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks all 46 binary positions and the first 24 prime counts.
/-- The first 24 one positions of the actual 46-bit prefix are the predicted
prime counts; the 25th is at position 45 while the prediction is 46. -/
theorem maximal_initial_markers_eight :
    let u := ⌊(2 : ℝ) ^ 46 * ((primeSeries - bitSection 3) / 8)⌋.toNat
    ((List.range 46).map (· + 1)).filter (fun i ↦ u.testBit (46 - i)) =
      (List.range 24).map (fun j ↦ ((j + 1) * 8).primeCounting) ++ [45] ∧
    (25 * 8 : ℕ).primeCounting = 46 := by
  dsimp only
  rw [threshold_collision_eight.2.2]
  decide +kernel

end RokickiConstant.ErdosPrimeSeries
