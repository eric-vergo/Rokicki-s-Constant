/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Approximation by fractions with an odd-period denominator times a power of two

Let `x` be a real number whose doubling orbit `Int.fract (2 ^ n * x)` has Cesàro mean `1 / 2`.
Fix `q` dividing `2 ^ m - 1` for an odd `m`. This file shows that the grid `ℤ / (q * 2 ^ N)`
approximates `x` to exponent at most `1`: for every `ε > 0`, eventually every grid point misses
`x` by more than `2 ^ (-(1 + ε) N)`. The nearest grid point misses by `2 ^ (-N + o(N))`.

The argument compares two averages over a window of `L` consecutive doubling steps, where `L` is
a multiple of `m` and a fixed small proportion of `N`. If `|2 ^ N x - a / q|` were smaller than
`2 ^ (-ε N)`, the fractional parts `Int.fract (2 ^ (N + j) * x)` for `j < L` would follow the
orbit of `a / q` within an error tending to zero. If `q` does not divide `a`, that orbit stays in
`[1 / q, 1 - 1 / q]` and repeats every `m` steps. The sum over one period is an integer divided
by `q`. Since `q * m` is odd, that sum differs from `m / 2` by at least `1 / (2 * q)`. If `q`
divides `a`, the orbit is constantly `0` or `1`. Either way the window mean stays away from
`1 / 2`, while the Cesàro hypothesis forces the window mean to tend to `1 / 2`.

## Main statements

* `eventually_abs_sum_range_add_sub_le`: a Cesàro mean controls the window sums of length at
  most `N` starting at `N`, up to `o(N)`.
* `eventually_lt_abs_sub_div_mul_two_pow`: the lower bound for every grid point.
* `tendsto_abs_sub_round_div_mul_two_pow_rpow_inv`: the `N`-th root of the distance to the
  nearest grid point tends to `1 / 2`.

## Tags

dyadic approximation, irrationality exponent, doubling map, Cesàro mean
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Finset Topology

section Window

/-- **Window sums from a Cesàro mean.** If the prefix means of `T` tend to `μ`, then for every
`η > 0` and all large `N`, every window `T N, …, T (N + L - 1)` with `L ≤ N` has sum within
`η * N` of `L * μ`. -/
theorem eventually_abs_sum_range_add_sub_le {T : ℕ → ℝ} {μ : ℝ}
    (hT : Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, T n) / N) atTop (𝓝 μ)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ L ≤ N, |∑ j ∈ range L, T (N + j) - L * μ| ≤ η * N := by
  have hS : ∀ᶠ n : ℕ in atTop, |∑ k ∈ range n, T k - n * μ| ≤ η / 4 * n := by
    filter_upwards [Metric.tendsto_nhds.mp hT (η / 4) (by positivity), eventually_gt_atTop 0]
      with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.dist_eq, show (∑ k ∈ range n, T k) / n - μ = (∑ k ∈ range n, T k - n * μ) / n by
      field_simp, abs_div, abs_of_pos hn', div_lt_iff₀ hn'] at hn
    exact hn.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hS
  filter_upwards [eventually_ge_atTop N₀] with N hN L hL
  have h₁ := hN₀ (N + L) (by omega)
  have h₂ := hN₀ N hN
  rw [sum_range_add] at h₁
  push_cast at h₁
  have hLN : η * L ≤ η * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hL) hη.le
  calc |∑ j ∈ range L, T (N + j) - L * μ|
      = |(∑ k ∈ range N, T k + ∑ j ∈ range L, T (N + j) - (N + L) * μ) -
          (∑ k ∈ range N, T k - N * μ)| := by ring_nf
    _ ≤ |∑ k ∈ range N, T k + ∑ j ∈ range L, T (N + j) - (N + L) * μ| +
          |∑ k ∈ range N, T k - N * μ| := abs_sub _ _
    _ ≤ η / 4 * (N + L) + η / 4 * N := add_le_add h₁ h₂
    _ ≤ η * N := by nlinarith

end Window

section Orbit

variable {q m : ℕ}

/-- If `q` divides `2 ^ m - 1`, the doubling orbit of `a / q` repeats every `m` steps. -/
theorem Int.fract_two_pow_add_mul_div (hq : q ∣ 2 ^ m - 1) (a : ℤ) (j : ℕ) :
    Int.fract (2 ^ (j + m) * (a / q : ℝ)) = Int.fract (2 ^ j * (a / q : ℝ)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  obtain ⟨c, hc⟩ := hq
  have h2 : (2 : ℝ) ^ m = q * c + 1 := by
    have := Nat.one_le_two_pow (n := m)
    exact_mod_cast (show 2 ^ m = q * c + 1 by omega)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  rw [show (2 : ℝ) ^ (j + m) * (a / q) = 2 ^ j * (a / q) + ((2 ^ j * a * c : ℤ) : ℝ) by
    push_cast
    rw [pow_add, h2]
    field_simp
    ring, Int.fract_add_intCast]

/-- The doubling orbit of `a / q` lies on the grid `ℤ / q`. -/
private theorem Int.fract_two_pow_mul_div_eq (a : ℤ) (j : ℕ) :
    Int.fract (2 ^ j * (a / q : ℝ)) = ((2 ^ j * a % q : ℤ) : ℝ) / q := by
  rw [← Int.fract_div_intCast_eq_div_intCast_mod]
  push_cast
  ring_nf

/-- For odd `q` not dividing `a`, the doubling orbit of `a / q` stays in `[1 / q, 1 - 1 / q]`. -/
theorem Int.fract_two_pow_mul_div_mem_Icc (hq : Odd q) {a : ℤ} (ha : ¬(q : ℤ) ∣ a) (j : ℕ) :
    Int.fract (2 ^ j * (a / q : ℝ)) ∈ Set.Icc (1 / q : ℝ) (1 - 1 / q) := by
  have hq0 : 0 < q := hq.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hcop : IsCoprime (q : ℤ) (2 ^ j) := by
    have : Nat.Coprime q (2 ^ j) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hq)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  have hne : 2 ^ j * a % q ≠ 0 := fun h ↦ ha (hcop.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h))
  have hnn := Int.emod_nonneg (2 ^ j * a) (show (q : ℤ) ≠ 0 by exact_mod_cast hq0.ne')
  have hlt := Int.emod_lt_of_pos (2 ^ j * a) (show (0 : ℤ) < q by exact_mod_cast hq0)
  have h₁ : (1 : ℝ) ≤ ((2 ^ j * a % q : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ j * a % q)
  have h₂ : ((2 ^ j * a % q : ℤ) : ℝ) ≤ q - 1 := by
    have : 2 ^ j * a % q ≤ q - 1 := by omega
    exact_mod_cast this
  rw [Int.fract_two_pow_mul_div_eq]
  constructor
  · exact div_le_div_of_nonneg_right h₁ hq'.le
  · rw [one_sub_div hq'.ne']
    exact div_le_div_of_nonneg_right h₂ hq'.le

/-- For odd `q` and odd `m`, the sum of `m` consecutive points of the doubling orbit of `a / q`
differs from `m / 2` by at least `1 / (2 * q)`. -/
theorem one_div_two_mul_le_abs_sum_fract_two_pow_mul_div_sub (hq : Odd q) (hm : Odd m) (a : ℤ) :
    1 / (2 * q) ≤ |∑ j ∈ range m, Int.fract (2 ^ j * (a / q : ℝ)) - m / 2| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  set B : ℤ := ∑ j ∈ range m, 2 ^ j * a % q
  have hsum : ∑ j ∈ range m, Int.fract (2 ^ j * (a / q : ℝ)) = B / q := by
    simp only [Int.fract_two_pow_mul_div_eq, B]
    push_cast
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hodd : ((q * m : ℕ) : ℤ) % 2 = 1 := by
    exact_mod_cast Nat.odd_iff.mp (hq.mul hm)
  have hint : (1 : ℝ) ≤ |((2 * B - (q * m : ℕ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by omega : 2 * B - ((q * m : ℕ) : ℤ) ≠ 0)
  rw [hsum, show (B : ℝ) / q - m / 2 = ((2 * B - (q * m : ℕ) : ℤ) : ℝ) / (2 * q) by
    push_cast
    field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * q)]
  exact div_le_div_of_nonneg_right hint (by positivity)

end Orbit

section Tracking

/-- If `w` is at distance at least `1 / q` from the integers and `|z - w| ≤ θ < 1 / q`, the
fractional parts of `z` and `w` differ by at most `θ`. -/
private theorem abs_fract_sub_fract_le {z w θ : ℝ} {q : ℕ}
    (hw : Int.fract w ∈ Set.Icc (1 / q : ℝ) (1 - 1 / q)) (hθ : θ < 1 / q) (hzw : |z - w| ≤ θ) :
    |Int.fract z - Int.fract w| ≤ θ := by
  have hfl : ⌊z⌋ = ⌊w⌋ := by
    rw [Int.floor_eq_iff]
    have h₁ := Int.floor_add_fract w
    have h₂ := abs_le.mp hzw
    constructor <;> linarith [hw.1, hw.2]
  rwa [Int.fract, Int.fract, hfl, sub_sub_sub_cancel_right]

/-- Above an integer `b`, within distance `θ < 1`, the fractional part is the distance to `b`. -/
private theorem abs_fract_le_of_le {z θ : ℝ} {b : ℤ} (hθ : θ < 1) (hbz : (b : ℝ) ≤ z)
    (hzb : z - b ≤ θ) : |Int.fract z - 0| ≤ θ := by
  have hfr : Int.fract z = z - b :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, b, by ring⟩
  rw [sub_zero, hfr, abs_of_nonneg (by linarith)]
  exact hzb

/-- Below an integer `b`, within distance `θ < 1`, the fractional part is `1` minus the distance
to `b`. -/
private theorem abs_fract_sub_one_le_of_lt {z θ : ℝ} {b : ℤ} (hθ : θ < 1) (hzb : z < b)
    (hbz : b - z ≤ θ) : |Int.fract z - 1| ≤ θ := by
  have hfr : Int.fract z = z - (b - 1) :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, b - 1, by push_cast; ring⟩
  rw [hfr, show z - (b - 1) - 1 = -(b - z) by ring, abs_neg, abs_of_pos (by linarith)]
  exact hbz

/-- A function with period `m` sums to `k` times its period sum over `m * k` terms. -/
private theorem sum_range_mul_of_periodic {s : ℕ → ℝ} {m : ℕ} (hs : ∀ j, s (j + m) = s j)
    (k : ℕ) : ∑ j ∈ range (m * k), s j = k * ∑ j ∈ range m, s j := by
  have hper (i j : ℕ) : s (m * i + j) = s j := by
    induction i with
    | zero => simp
    | succ i ih => rw [show m * (i + 1) + j = m * i + j + m by ring, hs, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    simp only [hper]
    push_cast
    ring

/-- **Window mean of a tracked periodic orbit.** If `T` follows an `m`-periodic `s` within `θ` for
`m * k` steps and the period sum of `s` is at least `γ` away from `m / 2`, the window sum of `T`
is at least `k * (γ - m * θ)` away from half its length. -/
private theorem mul_sub_le_abs_sum_sub {T s : ℕ → ℝ} {m k : ℕ} {γ θ : ℝ}
    (hs : ∀ j, s (j + m) = s j) (hgap : γ ≤ |∑ j ∈ range m, s j - m / 2|)
    (htrack : ∀ j < m * k, |T j - s j| ≤ θ) :
    k * (γ - m * θ) ≤ |∑ j ∈ range (m * k), T j - (m * k : ℕ) * (1 / 2)| := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have herr : |∑ j ∈ range (m * k), (T j - s j)| ≤ (m * k : ℕ) * θ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ range (m * k), |T j - s j| ≤ ∑ _j ∈ range (m * k), θ :=
          sum_le_sum fun j hj ↦ htrack j (mem_range.mp hj)
      _ = _ := by simp
  have hmain : ∑ j ∈ range (m * k), s j - (m * k : ℕ) * (1 / 2) =
      k * (∑ j ∈ range m, s j - m / 2) := by
    rw [sum_range_mul_of_periodic hs]
    push_cast
    ring
  have hsplit : ∑ j ∈ range (m * k), T j - (m * k : ℕ) * (1 / 2) =
      (∑ j ∈ range (m * k), s j - (m * k : ℕ) * (1 / 2)) + ∑ j ∈ range (m * k), (T j - s j) := by
    rw [sum_sub_distrib]
    ring
  have hlow := abs_sub_abs_le_abs_sub (∑ j ∈ range (m * k), s j - (m * k : ℕ) * (1 / 2))
    (-∑ j ∈ range (m * k), (T j - s j))
  rw [abs_neg, sub_neg_eq_add, ← hsplit, hmain, abs_mul, abs_of_nonneg hk] at hlow
  push_cast at herr
  nlinarith

end Tracking

section Approximation

variable {x : ℝ} {q m : ℕ}

/-- For `0 < ε`, the scaled bound `2 ^ L * 2 ^ (-ε N)` with `L ≤ ε N / 2` is at most
`2 ^ (-ε N / 2)`. -/
private theorem two_pow_mul_rpow_le {ε : ℝ} {L N : ℕ} (hL : (L : ℝ) ≤ ε / 2 * N) :
    (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (ε * N) ≤ (1 / 2 : ℝ) ^ (ε / 2 * N) := by
  have h₁ : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (ε / 2 * N) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hL
  have h₂ : (1 / 2 : ℝ) ^ (ε * N) = (1 / 2 : ℝ) ^ (ε / 2 * N) * (1 / 2 : ℝ) ^ (ε / 2 * N) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  have h₃ : (2 : ℝ) ^ (ε / 2 * N) * (1 / 2 : ℝ) ^ (ε / 2 * N) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (ε * N)
      ≤ (2 : ℝ) ^ (ε / 2 * N) * (1 / 2 : ℝ) ^ (ε * N) := by gcongr
    _ = (1 / 2 : ℝ) ^ (ε / 2 * N) := by rw [h₂, ← mul_assoc, h₃, one_mul]

/-- **No good approximations from the grid `ℤ / (q * 2 ^ N)`.** Let the doubling orbit of `x`
have Cesàro mean `1 / 2` and let `q` divide `2 ^ m - 1` for an odd `m`. For every `ε > 0` and all
large `N`, every `a / (q * 2 ^ N)` misses `x` by more than `2 ^ (-(1 + ε) N)`. -/
theorem eventually_lt_abs_sub_div_mul_two_pow
    (hx : Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Int.fract (2 ^ n * x)) / N) atTop (𝓝 (1 / 2)))
    (hm : Odd m) (hq : q ∣ 2 ^ m - 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℤ, (1 / 2 : ℝ) ^ ((1 + ε) * N) < |x - a / (q * 2 ^ N)| := by
  have hm0 : 0 < m := hm.pos
  have hqodd : Odd q := by
    refine Odd.of_dvd_nat ?_ hq
    have := Nat.one_le_two_pow (n := m)
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    rw [Nat.odd_iff]
    omega
  have hq0 : 0 < q := hqodd.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  set γ : ℝ := 1 / (2 * q) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (max (2 * m / ε) m)
  have hKm : (m : ℝ) ≤ K := (le_max_right _ _).trans hK
  have hKm' : m ≤ K := by exact_mod_cast hKm
  have hK0 : 0 < K := hm0.trans_le hKm'
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hmK : (m : ℝ) / K ≤ ε / 2 := by
    rw [div_le_iff₀ hK']
    have := (le_max_left _ _).trans hK
    rw [div_le_iff₀ hε] at this
    linarith
  have hW := eventually_abs_sum_range_add_sub_le hx (η := γ / (4 * K)) (by positivity)
  have hdecay : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (ε / 2 * N)) atTop (𝓝 0) := by
    simp_rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  have hsmall := hdecay.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / q : ℝ) (γ / (2 * m)) by
    positivity))
  filter_upwards [hW, hsmall, eventually_ge_atTop K] with N hWN hsN hNK a
  by_contra hcon
  push Not at hcon
  set k := N / K with hk
  set L := m * k with hL
  set θ : ℝ := (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (ε * N) with hθ
  have hLN : L ≤ N := (Nat.mul_le_mul_right k hKm').trans (Nat.mul_div_le N K)
  have hLε : (L : ℝ) ≤ ε / 2 * N := by
    have h₁ : L * K ≤ m * N := by
      rw [hL, mul_assoc]
      exact Nat.mul_le_mul_left m (Nat.div_mul_le_self N K)
    have h₂ : (L : ℝ) * K ≤ m * N := by exact_mod_cast h₁
    calc (L : ℝ) ≤ m / K * N := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hK']
          linarith
      _ ≤ ε / 2 * N := by gcongr
  have hθs : θ ≤ (1 / 2 : ℝ) ^ (ε / 2 * N) := two_pow_mul_rpow_le hLε
  have hθq : θ < 1 / q := hθs.trans_lt (hsN.trans_le (min_le_left _ _))
  have hθm : m * θ ≤ γ / 2 := by
    have := hθs.trans (hsN.trans_le (min_le_right _ _)).le
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)] at this
    linarith
  have hθ1 : θ < 1 := hθq.trans_le (by
    rw [div_le_one hq']
    exact_mod_cast hq0)
  -- The scaled approximation `|2 ^ N x - a / q| ≤ 2 ^ (-ε N)`.
  have hy : |2 ^ N * x - a / q| ≤ (1 / 2 : ℝ) ^ (ε * N) := by
    have hsplit : (1 / 2 : ℝ) ^ ((1 + ε) * N) = (1 / 2) ^ N * (1 / 2 : ℝ) ^ (ε * N) := by
      rw [add_mul, one_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
    have heq : 2 ^ N * x - a / q = 2 ^ N * (x - a / (q * 2 ^ N)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ N * |x - a / (q * 2 ^ N)| ≤ 2 ^ N * (1 / 2 : ℝ) ^ ((1 + ε) * N) := by
          gcongr
      _ = (1 / 2 : ℝ) ^ (ε * N) := by
          rw [hsplit, ← mul_assoc, one_div_pow, mul_one_div_cancel (by positivity), one_mul]
  -- Each step of the window doubles the error, which stays below `θ`.
  have hstep (j : ℕ) (hj : j < L) :
      |2 ^ (N + j) * x - 2 ^ j * (a / q)| ≤ θ := by
    rw [show (2 : ℝ) ^ (N + j) * x - 2 ^ j * (a / q) = 2 ^ j * (2 ^ N * x - a / q) by ring,
      abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ j * |2 ^ N * x - a / q| ≤ 2 ^ L * (1 / 2 : ℝ) ^ (ε * N) := by
          gcongr
          exact one_le_two
      _ = θ := rfl
  -- Some `m`-periodic orbit far from mean `1 / 2` is tracked throughout the window.
  have hhalf : γ ≤ |∑ j ∈ range m, (0 : ℝ) - m / 2| ∧ γ ≤ |∑ j ∈ range m, (1 : ℝ) - m / 2| := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hγle : γ ≤ m / 2 := by
      rw [hγ, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    simp only [sum_const, card_range, nsmul_eq_mul, mul_zero, zero_sub, abs_neg, mul_one]
    rw [show (m : ℝ) - m / 2 = m / 2 by ring, abs_of_nonneg (by positivity)]
    exact ⟨hγle, hγle⟩
  obtain ⟨s, hs, hgap, htrack⟩ : ∃ s : ℕ → ℝ, (∀ j, s (j + m) = s j) ∧
      γ ≤ |∑ j ∈ range m, s j - m / 2| ∧
      ∀ j < L, |Int.fract (2 ^ (N + j) * x) - s j| ≤ θ := by
    by_cases ha : (q : ℤ) ∣ a
    · obtain ⟨b, rfl⟩ := ha
      have hb (j : ℕ) : (2 : ℝ) ^ j * (((q * b : ℤ) : ℝ) / q) = ((2 ^ j * b : ℤ) : ℝ) := by
        push_cast
        field_simp
      by_cases hxb : (b : ℝ) ≤ 2 ^ N * x
      · refine ⟨fun _ ↦ 0, fun _ ↦ rfl, hhalf.1, fun j hj ↦ ?_⟩
        have h := hstep j hj
        rw [hb] at h
        refine abs_fract_le_of_le hθ1 ?_ ((le_abs_self _).trans h)
        push_cast
        rw [show (2 : ℝ) ^ (N + j) * x = 2 ^ j * (2 ^ N * x) by ring]
        exact mul_le_mul_of_nonneg_left hxb (by positivity)
      · push Not at hxb
        refine ⟨fun _ ↦ 1, fun _ ↦ rfl, hhalf.2, fun j hj ↦ ?_⟩
        have h := hstep j hj
        rw [hb, abs_sub_comm] at h
        refine abs_fract_sub_one_le_of_lt hθ1 ?_ ((le_abs_self _).trans h)
        push_cast
        rw [show (2 : ℝ) ^ (N + j) * x = 2 ^ j * (2 ^ N * x) by ring]
        exact mul_lt_mul_of_pos_left hxb (by positivity)
    · refine ⟨fun j ↦ Int.fract (2 ^ j * (a / q : ℝ)), fun j ↦ Int.fract_two_pow_add_mul_div hq a j,
        one_div_two_mul_le_abs_sum_fract_two_pow_mul_div_sub hqodd hm a, fun j hj ↦ ?_⟩
      exact abs_fract_sub_fract_le (Int.fract_two_pow_mul_div_mem_Icc hqodd ha j) hθq
        (hstep j hj)
  -- The window mean is both close to and far from `1 / 2`.
  have hfar := mul_sub_le_abs_sum_sub (T := fun j ↦ Int.fract (2 ^ (N + j) * x)) hs hgap htrack
  have hnear := hWN L hLN
  have hk1 : 1 ≤ k := (Nat.one_le_div_iff hK0).mpr hNK
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hNk : (N : ℝ) < K * (k + 1) := by exact_mod_cast Nat.lt_mul_div_succ N hK0
  have hηN : γ / (4 * K) * N < γ * (k + 1) / 4 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  simp only [hL] at hnear
  nlinarith

/-- **Distance to the nearest grid point.** Let the doubling orbit of `x` have Cesàro mean `1 / 2`
and let `q` divide `2 ^ m - 1` for an odd `m`. The `N`-th root of the distance from `x` to the
nearest point of `ℤ / (q * 2 ^ N)` tends to `1 / 2`. -/
theorem tendsto_abs_sub_round_div_mul_two_pow_rpow_inv
    (hx : Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Int.fract (2 ^ n * x)) / N) atTop (𝓝 (1 / 2)))
    (hm : Odd m) (hq : q ∣ 2 ^ m - 1) :
    Tendsto (fun N : ℕ ↦ |x - round (q * 2 ^ N * x) / (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop
      (𝓝 (1 / 2)) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := Nat.one_lt_two_pow hm.pos.ne'
    simp at hq
    omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  set D : ℕ → ℝ := fun N ↦ |x - round (q * 2 ^ N * x) / (q * 2 ^ N)|
  have hD (N : ℕ) : D N ≤ 1 / (2 * q) * (1 / 2) ^ N := by
    have hpos : (0 : ℝ) < q * 2 ^ N := by positivity
    have heq : x - round (q * 2 ^ N * x) / (q * 2 ^ N) =
        (q * 2 ^ N * x - round (q * 2 ^ N * x)) / (q * 2 ^ N) := by
      field_simp
    simp only [D]
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |(q : ℝ) * 2 ^ N * x - round ((q : ℝ) * 2 ^ N * x)| ≤ 1 / 2 := abs_sub_round _
      _ = 1 / (2 * q) * (1 / 2) ^ N * (q * 2 ^ N) := by
        field_simp
        rw [← mul_pow]
        norm_num
  have hupper : Tendsto (fun N : ℕ ↦ (1 / (2 * q) * (1 / 2 : ℝ) ^ N) ^ ((N : ℝ)⁻¹)) atTop
      (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := 1 / (2 * (q : ℝ)))).rpow
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl (by positivity))
    rw [Real.rpow_zero] at h
    have h' := h.mul_const (1 / 2 : ℝ)
    rw [one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
    rfl
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hc : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) ^ (1 + ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have := (continuousAt_const.rpow (continuousAt_const.add continuousAt_id)
        (Or.inl (by norm_num)) : ContinuousAt (fun ε : ℝ ↦ (1 / 2 : ℝ) ^ (1 + ε)) 0).tendsto
      rw [add_zero, Real.rpow_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hbε, hε⟩ :=
      ((hc.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    filter_upwards [eventually_lt_abs_sub_div_mul_two_pow hx hm hq hε, eventually_ge_atTop 1]
      with N hN hN1
    have hlow := hN (round (q * 2 ^ N * x))
    have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := by
      have : (0 : ℝ) < N := by exact_mod_cast hN1
      positivity
    refine hbε.trans ?_
    have := Real.rpow_lt_rpow (by positivity) hlow hN'
    rwa [← Real.rpow_mul (by norm_num), mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast (by omega : N ≠ 0)), mul_one] at this
  · filter_upwards [hupper.eventually (gt_mem_nhds hb)] with N hN
    exact (Real.rpow_le_rpow (abs_nonneg _) (hD N) (by positivity)).trans_lt hN

end Approximation
