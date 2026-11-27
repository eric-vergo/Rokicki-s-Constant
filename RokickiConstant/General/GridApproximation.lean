/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RokickiConstant.General.Diophantine
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.Irrational

/-!
# Approximation on denominator grids

For any irrational real and any fixed grid of denominators `q * b ^ N`, the upper limit
of the Nth root of the nearest error is exactly `1 / b`. Rounding at two consecutive
scales gives the lower estimate along a subsequence.

A binary word of `L` zeros followed by one gives a pointwise lower bound valid for every
numerator when `2 * q ≤ 2 ^ L`. For Rokicki's constant this gives the full root limit
under an explicit hypothesis on the waiting time to the word.
-/

namespace RokickiConstant

open Real Filter Topology

private theorem abs_sub_grid_eq (x : ℝ) {q b : ℕ} (hq₀ : (0 : ℝ) < q)
    (hb₀ : (0 : ℝ) < b) (N : ℕ) :
    |x - round (q * (b : ℝ) ^ N * x) / (q * (b : ℝ) ^ N)| =
      |q * (b : ℝ) ^ N * x - round (q * (b : ℝ) ^ N * x)| / (q * (b : ℝ) ^ N) := by
  rw [show x - round (q * (b : ℝ) ^ N * x) / (q * (b : ℝ) ^ N) =
      (q * (b : ℝ) ^ N * x - round (q * (b : ℝ) ^ N * x)) / (q * (b : ℝ) ^ N) by
        field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * (b : ℝ) ^ N)]

private theorem grid_error_rpow_le_inv (x : ℝ) {q b N : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hn : N ≠ 0) : |x - round (q * (b : ℝ) ^ N * x) / (q * (b : ℝ) ^ N)| ^
      ((N : ℝ)⁻¹) ≤ (b : ℝ)⁻¹ := by
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  apply le_trans _ (le_of_eq (Real.pow_rpow_inv_natCast (inv_nonneg.mpr hb₀.le) hn))
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
  rw [abs_sub_grid_eq x hq₀ hb₀, div_le_iff₀ (by positivity), inv_pow]
  calc
    _ ≤ 1 / 2 := abs_sub_round _
    _ ≤ (q : ℝ) := by linarith
    _ = _ := by field_simp

/-- Infinitely many multiples `b ^ N * x` of an irrational number are at distance at least
`1 / (b + 1)` from the integers. -/
theorem frequently_one_div_base_add_one_le {x : ℝ} (hx : Irrational x) {b : ℕ} (hb : 2 ≤ b) :
    ∃ᶠ N : ℕ in atTop, 1 / ((b : ℝ) + 1) ≤ |(b : ℝ) ^ N * x - round ((b : ℝ) ^ N * x)| := by
  let u (n : ℕ) := (b : ℝ) ^ n * x
  let A (n : ℕ) := round (u n)
  have hu (n : ℕ) : u (n+1) = b * u n := by simp [u, pow_succ]; ring
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < b := by linarith
  change ∃ᶠ n in atTop, 1 / ((b : ℝ) + 1) ≤ |u n - A n|
  by_contra h
  rw [Filter.not_frequently] at h
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  have hsmall {n} (hn : M ≤ n) := lt_of_not_ge (hM n hn)
  have hstep (n) (hn : M ≤ n) : A (n + 1) = b * A n := by
    have hn₀ := abs_lt.mp (hsmall hn)
    have hn₁ := abs_lt.mp (hsmall (n := n+1) (by omega))
    rw [hu] at hn₁
    have hscale : (b : ℝ) * (1 / (b + 1)) + 1 / (b + 1) = 1 := by field_simp
    have h₀ := mul_lt_mul_of_pos_left hn₀.1 hpos
    have h₁ := mul_lt_mul_of_pos_left hn₀.2 hpos
    have hd : |((A (n+1) - b * A n : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith only [hn₁.1, hn₁.2, h₀, h₁, hscale]
    have hd' : |A (n+1) - b * A n| < 1 := by exact_mod_cast hd
    obtain ⟨hl, hh⟩ := abs_lt.mp hd'
    omega
  have hA (k : ℕ) : A (M+k) = (b : ℤ) ^ k * A M := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, hstep _ (by omega), ih, pow_succ]; ring
  have hne : u M - A M ≠ 0 := by
    intro he
    apply hx.ne_rational (A M) ((b : ℤ) ^ M)
    push_cast
    apply (eq_div_iff (by positivity)).2
    simpa [u, mul_comm] using sub_eq_zero.mp he
  have hpos' := abs_pos.mpr hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ((b : ℝ)+1) / |u M - A M|) hb'
  have hbnd := (div_lt_iff₀ hpos').mp hk
  have hmk := hsmall (n := M+k) (by omega)
  rw [hA, show u (M+k) = (b : ℝ) ^ k * u M by simp [u, pow_add]; ring] at hmk
  push_cast at hmk
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hpos _)] at hmk
  linarith


/-- The upper limit of the Nth root of the nearest grid error equals the inverse base. -/
theorem limsup_grid_error_rpow {x : ℝ} (hx : Irrational x) {q b : ℕ} (hq : 0 < q) (hb : 2 ≤ b) :
    limsup (fun N : ℕ ↦ |x - round (q * (b : ℝ) ^ N * x) / (q * (b : ℝ) ^ N)| ^
      ((N : ℝ)⁻¹)) atTop = (b : ℝ)⁻¹ := by
  let D (N : ℕ) := |x - round (q * (b : ℝ) ^ N * x) / (q * (b : ℝ) ^ N)|
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := by linarith
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  let R (N : ℕ) := D N ^ ((N : ℝ)⁻¹)
  change limsup R atTop = (b : ℝ)⁻¹
  have hupper : ∀ᶠ N in atTop, R N ≤ (b : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact grid_error_rpow_le_inv x hq (by omega) (by omega)
  have hlo : IsCoboundedUnder (· ≤ ·) atTop R :=
    isCoboundedUnder_le_of_le atTop fun N ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine le_antisymm (limsup_le_of_le hlo hupper)
    ((le_limsup_iff hlo (isBoundedUnder_of_eventually_le hupper)).2 ?_)
  intro y hy
  let C : ℝ := 1 / (((b : ℝ) + 1) * q)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim : Tendsto (fun N : ℕ ↦ C ^ ((N : ℝ)⁻¹) * (b : ℝ)⁻¹) atTop (𝓝 ((b : ℝ)⁻¹)) := by
    have h := (tendsto_const_nhds (x := C)).rpow
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hC.ne')
    simpa using h.mul_const (b : ℝ)⁻¹
  have hg := frequently_one_div_base_add_one_le (hx.natCast_mul hq.ne') hb
  apply ((hg.and_eventually (hlim.eventually (lt_mem_nhds hy))).and_eventually
    (eventually_ge_atTop 1)).mono
  rintro N ⟨⟨hjump, hlow⟩, hN⟩
  rw [show (b : ℝ) ^ N * (q * x) = q * (b : ℝ) ^ N * x by ring] at hjump
  have hbase : C * ((b : ℝ)⁻¹) ^ N ≤ D N := by
    rw [show D N = _ from abs_sub_grid_eq x hq₀ hb₀ N, le_div_iff₀ (by positivity), inv_pow]
    apply le_trans (le_of_eq _) hjump
    dsimp [C]
    field_simp
  apply hlow.trans_le
  have h := Real.rpow_le_rpow (mul_nonneg hC.le (by positivity)) hbase
    (by positivity : 0 ≤ (N : ℝ)⁻¹)
  rwa [Real.mul_rpow hC.le (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h


/-- For the original constant the upper limit is unconditional for every fixed positive factor
and every integer base at least two. -/
theorem limsup_rokickiConstant_grid_error_rpow {q b : ℕ} (hq : 0 < q) (hb : 2 ≤ b) :
    limsup (fun N : ℕ ↦ |rokickiConstant -
      round (q * (b : ℝ) ^ N * rokickiConstant) / (q * (b : ℝ) ^ N)| ^
      ((N : ℝ)⁻¹)) atTop = (b : ℝ)⁻¹ :=
  limsup_grid_error_rpow irrational_rokickiConstant' hq hb

/-- A zero word ending in a one separates a binary series from every grid numerator. -/
theorem grid_bound_of_word {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) {q N s L : ℕ}
    (hq : 0 < q) (hL : 2 * q ≤ 2 ^ L)
    (hz : ∀ i < L, d (N + s + i) = 0) (ho : d (N + s + L) = 1) (a : ℤ) :
    1 / 2 ^ (N + s + L + 1) ≤
      |(∑' k, (d k : ℝ) / 2 ^ (k + 1)) - a / (q * 2 ^ N)| := by
  let x := ∑' k, (d k : ℝ) / 2 ^ (k + 1)
  let u := binaryTail d (N + s)
  obtain ⟨b, hb⟩ := exists_two_pow_mul_tsum_sub_binaryTail_eq_intCast hd (N + s)
  change 2 ^ (N + s) * x - u = b at hb
  have hu := one_div_two_pow_le_binaryTail hd ho
  change 1 / 2 ^ (L + 1) ≤ u at hu
  have hv := binaryTail_le_one_div_two_pow hd hz
  change u ≤ 1 / 2 ^ L at hv
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hL' : 2 * (q : ℝ) ≤ 2 ^ L := by exact_mod_cast hL
  have hsmall : u ≤ 1 / (2 * (q : ℝ)) :=
    hv.trans (one_div_le_one_div_of_le (by positivity) hL')
  let k : ℤ := q * b - 2 ^ s * a
  have hsep : u ≤ |(k : ℝ) / q + u| := by
    rcases le_or_gt 0 k with hk | hk
    · have hk' : 0 ≤ (k : ℝ) / q := div_nonneg (by exact_mod_cast hk) hqr.le
      exact (by linarith : u ≤ (k : ℝ) / q + u).trans (le_abs_self _)
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have h' := div_le_div_of_nonneg_right hk' hqr.le
      rw [neg_div] at h'
      have h2 : 2 * (1 / (2 * (q : ℝ))) = 1 / q := by field_simp
      exact (by linarith : u ≤ -((k : ℝ) / q + u)).trans (neg_le_abs _)
  have he : x - a / (q * 2 ^ N) = ((k : ℝ) / q + u) / 2 ^ (N + s) := by
    apply (eq_div_iff (by positivity)).2
    dsimp [k]
    push_cast
    rw [sub_mul, ← hb, pow_add]
    field_simp
    ring
  change _ ≤ |x - a / (q * 2 ^ N)|
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (N + s))]
  calc
    _ = (1 / 2 ^ (L + 1)) / 2 ^ (N + s) := by
      rw [div_div, ← pow_add]
      congr 2
      omega
    _ ≤ _ := div_le_div_of_nonneg_right (hu.trans hsep) (by positivity)

/-- A word within `W` digits gives an explicit lower bound for the actual prime series. -/
theorem grid_bound_of_nearby_word {q N W L : ℕ}
    (hq : 0 < q) (hL : 2 * q ≤ 2 ^ L)
    (hword : ∃ s ≤ W, (∀ i < L, rokickiDigit (N + s + i) = 0) ∧
      rokickiDigit (N + s + L) = 1) (a : ℤ) :
    1 / 2 ^ (N + W + L + 1) ≤ |rokickiConstant - a / (q * 2 ^ N)| := by
  obtain ⟨s, hs, hz, ho⟩ := hword
  exact (one_div_pow_le_one_div_pow_of_le (by norm_num : (1:ℝ) ≤ 2)
    (by omega : N + s + L + 1 ≤ N + W + L + 1)).trans
    (grid_bound_of_word rokickiDigit_le_one hq hL hz ho a)
/-- Sublinear waiting time for one fixed word gives the full exponential rate on the grid. -/
theorem tendsto_grid_error_rpow_of_nearby_words {q L : ℕ} {W : ℕ → ℕ}
    (hq : 0 < q) (hL : 2 * q ≤ 2 ^ L)
    (hW : Tendsto (fun N : ℕ ↦ (W N : ℝ) / N) atTop (𝓝 0))
    (hwords : ∀ᶠ N in atTop, ∃ s ≤ W N, (∀ i < L, rokickiDigit (N + s + i) = 0) ∧
      rokickiDigit (N + s + L) = 1) :
    Tendsto (fun N : ℕ ↦ |rokickiConstant -
      round (q * 2 ^ N * rokickiConstant) / (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  have hratio : Tendsto (fun N : ℕ ↦ ((N + W N + L + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hW).add
      (tendsto_const_div_atTop_nhds_zero_nat ((L : ℝ) + 1))
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    push_cast
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
    ring
  have hlower : Tendsto (fun N : ℕ ↦ (1 / 2 ^ (N + W N + L + 1) : ℝ) ^ ((N : ℝ)⁻¹)) atTop
      (𝓝 ((1 / 2 : ℝ))) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).rpow hratio (Or.inl (by norm_num))
    rw [Real.rpow_one] at h
    refine h.congr (fun N ↦ ?_)
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, div_pow, one_pow]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [hwords] with N hn
    exact Real.rpow_le_rpow (by positivity) (grid_bound_of_nearby_word hq hL hn _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Nat.cast_ofNat, one_div] using
      (grid_error_rpow_le_inv rokickiConstant (N := N) hq (by decide : 0 < 2) (by omega))

end RokickiConstant
