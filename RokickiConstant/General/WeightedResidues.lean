/-
Copyright (c) 2026 Eric Vergo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import RokickiConstant.General.SingleClass

/-!
# Weighted residues of the primes coprime to `q`

Let `q ≥ 1`, let `r₀ < r₁ < ⋯` be the primes coprime to `q`, let `b ≥ 2` and let `w` be rational
weights on the units modulo `q`. This file studies the **weighted residue constant**
$$`\sum_{n \geq 0} \frac{w(r_n \bmod q)}{b^{n+1}}.`
Assuming Shiu's theorem on strings of congruent consecutive primes (`ShiuHypothesis`, a `Prop`
hypothesis: it is not in Mathlib), this number is rational exactly when `w` is constant, and the
only rational linear relation among `1` and the unit-class constants
`xᵤ = ∑ₙ [rₙ ≡ u] / b ^ (n + 1)` is `∑ᵤ xᵤ = 1 / (b - 1)`.

The argument is a zero-run criterion. If `d` is a sequence of integers in `[0, B]` with runs of
zeros of every length and a positive term beyond every index, then `∑ₙ d n / b ^ (n + 1)` is
irrational: a rational value `u / v` makes every tail a positive element of `(1 / v) ℤ`, while a
tail starting at `L` zeros is at most `B / b ^ L`. Rational weights reduce to this case by
clearing denominators and subtracting the least weight, and Shiu's theorem supplies the runs.

Some consequences need no hypothesis: each unit-class constant is irrational for `q ≥ 3`
(its digits agree with those of `Real.classConstant` after a shift), hence the rationality
criterion holds for the moduli with two unit classes, `q = 3, 4, 6`. For `q = 4` the primes
coprime to `q` are the odd primes, and the unit-class constant of `3` in base `2` is Rokicki's
constant.

## Main definitions

* `seriesTail b d N`: the tail `∑ₙ d (N + n) / b ^ (n + 1)`.
* `RokickiConstant.coprimePrime q n`: the `n`-th prime coprime to `q`.
* `RokickiConstant.ShiuHypothesis q`: for every `a` coprime to `q` and every `L`, some `L`
  consecutive primes are all `≡ a (mod q)`.
* `Real.weightedResidueConstant q b w` and `Real.unitClassConstant q b u`.

## Main statements

* `irrational_tsum_div_pow_of_zero_runs`: the zero-run criterion.
* `irrational_tsum_comp_div_pow`, `exists_tsum_comp_div_pow_eq_ratCast_iff`: rational weights
  along a sequence in a finite alphabet in which every letter has runs of every length.
* `Nat.nth_count_add_eq_nth_add`, `RokickiConstant.exists_forall_coprimePrime_add_eq`,
  `RokickiConstant.coprimePrime_four`: index bridges between the enumerations.
* `RokickiConstant.ShiuHypothesis.exists_weightedResidueConstant_eq_ratCast_iff`: under Shiu,
  rational exactly for constant weights.
* `RokickiConstant.ShiuHypothesis.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff` and
  `RokickiConstant.ShiuHypothesis.linearIndependent_unitClassConstant`: all rational linear
  relations among `1` and the unit-class constants.
* `Real.irrational_unitClassConstant`, `Real.exists_weightedResidueConstant_four_eq_ratCast_iff`,
  `Real.unitClassConstant_four_three_two`: unconditional results and the bridge to `ρ`.

## References

* D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. (2) 61 (2000), 359–373.

## Tags

irrational, consecutive primes, Shiu, residue classes, linear independence
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset

section ZeroRun

variable {b : ℕ} {d : ℕ → ℝ} {B : ℝ}

/-- The series `∑ₙ B / 2 / 2 ^ n` converges. -/
private theorem summable_div_two_div_two_pow (B : ℝ) : Summable fun n : ℕ ↦ B / 2 / 2 ^ n :=
  summable_geometric_two.mul_left (B / 2) |>.congr fun n ↦ by rw [one_div_pow]; field_simp

/-- A series `∑ₙ d n / b ^ (n + 1)` with `|d n| ≤ B` and `b ≥ 2` converges. -/
theorem summable_div_pow_of_abs_le (hb : 2 ≤ b) (hdB : ∀ n, |d n| ≤ B) :
    Summable fun n : ℕ ↦ d n / b ^ (n + 1) := by
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ B / 2 / 2 ^ n)
    (summable_div_two_div_two_pow B) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < b ^ (n + 1))]
  calc |d n| / b ^ (n + 1) ≤ B / b ^ (n + 1) := by gcongr; exact hdB n
    _ ≤ B / 2 ^ (n + 1) :=
        div_le_div_of_nonneg_left ((abs_nonneg _).trans (hdB n)) (by positivity)
          (pow_le_pow_left₀ zero_le_two h2 _)
    _ = B / 2 / 2 ^ n := by rw [pow_succ]; ring

/-- The tail `∑ₙ d (N + n) / b ^ (n + 1)` of a base-`b` series with real coefficients. -/
noncomputable def seriesTail (b : ℕ) (d : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑' n : ℕ, d (N + n) / b ^ (n + 1)

/-- The tail at `0` is the whole series. -/
theorem seriesTail_zero : seriesTail b d 0 = ∑' n : ℕ, d n / b ^ (n + 1) := by
  simp only [seriesTail, zero_add]

/-- The tail recursion `T (N + 1) = b · T N - d N`. -/
theorem seriesTail_succ (hb : 2 ≤ b) (hdB : ∀ n, |d n| ≤ B) (N : ℕ) :
    seriesTail b d (N + 1) = b * seriesTail b d N - d N := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hs : Summable fun n : ℕ ↦ d (N + n) / b ^ (n + 1) :=
    summable_div_pow_of_abs_le hb fun n ↦ hdB (N + n)
  rw [seriesTail, seriesTail, hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  simp only [add_zero, zero_add, pow_one]
  rw [mul_div_cancel₀ _ hb0, add_sub_cancel_left]
  refine tsum_congr fun n ↦ ?_
  rw [show N + (n + 1) = N + 1 + n by ring, pow_succ (b : ℝ) (n + 1)]
  field_simp

/-- A tail of a series with coefficients in `[0, B]` lies in `[0, B]`. -/
theorem seriesTail_mem_Icc (hb : 2 ≤ b) (hd0 : ∀ n, 0 ≤ d n) (hdB : ∀ n, d n ≤ B) (N : ℕ) :
    seriesTail b d N ∈ Set.Icc 0 B := by
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hs : Summable fun n : ℕ ↦ d (N + n) / b ^ (n + 1) :=
    summable_div_pow_of_abs_le hb fun n ↦ by
      rw [abs_of_nonneg (hd0 _)]; exact hdB _
  refine ⟨tsum_nonneg fun n ↦ div_nonneg (hd0 _) (by positivity), ?_⟩
  calc seriesTail b d N ≤ ∑' n : ℕ, B / 2 / 2 ^ n := by
        refine hs.tsum_le_tsum (fun n ↦ ?_) (summable_div_two_div_two_pow B)
        calc d (N + n) / b ^ (n + 1) ≤ B / b ^ (n + 1) := by gcongr; exact hdB _
          _ ≤ B / 2 ^ (n + 1) :=
              div_le_div_of_nonneg_left ((hd0 0).trans (hdB 0)) (by positivity)
                (pow_le_pow_left₀ zero_le_two h2 _)
          _ = B / 2 / 2 ^ n := by rw [pow_succ]; ring
    _ = B := tsum_geometric_two' B

/-- A tail is positive if some later coefficient is positive. -/
theorem seriesTail_pos (hb : 2 ≤ b) (hd0 : ∀ n, 0 ≤ d n) (hdB : ∀ n, d n ≤ B) {N n : ℕ}
    (hn : N ≤ n) (hpos : 0 < d n) : 0 < seriesTail b d N := by
  have hs : Summable fun n : ℕ ↦ d (N + n) / b ^ (n + 1) :=
    summable_div_pow_of_abs_le hb fun n ↦ by
      rw [abs_of_nonneg (hd0 _)]; exact hdB _
  refine hs.tsum_pos (fun n ↦ div_nonneg (hd0 _) (by positivity)) (n - N) ?_
  rw [Nat.add_sub_cancel' hn]
  positivity

/-- After a run of `L` zero coefficients, the tail is multiplied by `b ^ L`. -/
theorem seriesTail_add_of_forall_eq_zero (hb : 2 ≤ b) (hdB : ∀ n, |d n| ≤ B) {N L : ℕ}
    (hz : ∀ i < L, d (N + i) = 0) :
    seriesTail b d (N + L) = b ^ L * seriesTail b d N := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, seriesTail_succ hb hdB, ih fun i hi ↦ hz i (by omega), hz L (by omega),
      pow_succ]
    ring

/-- **Zero-run irrationality criterion.** Let `b ≥ 2` and let `d` be a sequence of integers in
`[0, B]` that contains a run of `L` consecutive zeros for every `L`, and has a positive term
beyond every index. Then `∑ₙ d n / b ^ (n + 1)` is irrational.

If the value were `u / v`, every tail would lie in `(1 / v) ℤ` (by the tail recursion) and would
be positive; a tail starting at a run of `L` zeros is at most `B / b ^ L < 1 / v` for large `L`. -/
theorem irrational_tsum_div_pow_of_zero_runs {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℤ} {B : ℤ}
    (hd0 : ∀ n, 0 ≤ d n) (hdB : ∀ n, d n ≤ B) (hrun : ∀ L, ∃ k, ∀ i < L, d (k + i) = 0)
    (hpos : ∀ N, ∃ n, N ≤ n ∧ 0 < d n) :
    Irrational (∑' n : ℕ, (d n : ℝ) / b ^ (n + 1)) := by
  set e : ℕ → ℝ := fun n ↦ (d n : ℝ)
  have he0 (n : ℕ) : 0 ≤ e n := by simp only [e]; exact_mod_cast hd0 n
  have heB (n : ℕ) : e n ≤ B := by simp only [e]; exact_mod_cast hdB n
  have heB' (n : ℕ) : |e n| ≤ B := by rw [abs_of_nonneg (he0 n)]; exact heB n
  rintro ⟨r, hr⟩
  -- every tail times `r.den` is an integer
  have hint (N : ℕ) : ∃ m : ℤ, (r.den : ℝ) * seriesTail b e N = m := by
    induction N with
    | zero =>
      refine ⟨r.num, ?_⟩
      have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num r)
      push_cast at h
      rw [seriesTail_zero, ← hr, mul_comm, h]
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨b * m - r.den * d N, ?_⟩
      rw [seriesTail_succ hb heB', mul_sub, ← mul_assoc, mul_comm (r.den : ℝ) b, mul_assoc, hm]
      push_cast
      ring
  have hv : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (r.den : ℝ) * B < b ^ L := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((r.den : ℝ) * B)
      (show (1 : ℝ) < b by exact_mod_cast (by omega : 1 < b))
    exact ⟨L, hL⟩
  obtain ⟨k, hk⟩ := hrun L
  obtain ⟨n, hkn, hn⟩ := hpos k
  obtain ⟨m, hm⟩ := hint k
  have hpos' : 0 < (r.den : ℝ) * seriesTail b e k :=
    mul_pos hv (seriesTail_pos hb he0 heB hkn (by simp only [e]; exact_mod_cast hn))
  have hlt : (r.den : ℝ) * seriesTail b e k < 1 := by
    have hshift := seriesTail_add_of_forall_eq_zero hb heB' (N := k) (L := L)
      fun i hi ↦ by simp [e, hk i hi]
    have hle := (seriesTail_mem_Icc hb he0 heB (k + L)).2
    have hbL : (0 : ℝ) < b ^ L := by positivity
    rw [hshift] at hle
    have : (r.den : ℝ) * seriesTail b e k * b ^ L ≤ r.den * B := by nlinarith
    nlinarith
  rw [hm] at hpos' hlt
  have h1 : (0 : ℤ) < m := by exact_mod_cast hpos'
  have h2 : m < 1 := by exact_mod_cast hlt
  omega

/-- The geometric series `∑ₙ c / b ^ (n + 1) = c / (b - 1)`. -/
theorem tsum_const_div_pow {b : ℕ} (hb : 2 ≤ b) (c : ℝ) :
    ∑' n : ℕ, c / b ^ (n + 1) = c / (b - 1) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hr : (1 / b : ℝ) < 1 := (div_lt_one hb0).2 hb1
  calc ∑' n : ℕ, c / b ^ (n + 1) = ∑' n : ℕ, c / b * (1 / b) ^ n := by
        refine tsum_congr fun n ↦ ?_
        rw [one_div_pow, pow_succ]
        field_simp
    _ = c / (b - 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
        have : (b : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- A series splits as a partial sum plus a scaled tail. -/
theorem tsum_div_pow_eq_sum_add_seriesTail {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℝ} {B : ℝ}
    (hdB : ∀ n, |d n| ≤ B) (j : ℕ) :
    ∑' n : ℕ, d n / b ^ (n + 1) =
      ∑ n ∈ range j, d n / b ^ (n + 1) + seriesTail b d j / b ^ j := by
  rw [← (summable_div_pow_of_abs_le hb hdB).sum_add_tsum_nat_add j, seriesTail, ← tsum_div_const]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [add_comm n j, show j + n + 1 = (n + 1) + j by ring, pow_add]
  field_simp

/-- **Irrationality is a tail property.** If two bounded rational coefficient sequences agree
after shifts, `d (j + i) = d' (K + i)`, and `∑ₙ d n / b ^ (n + 1)` is irrational, then so is
`∑ₙ d' n / b ^ (n + 1)`. -/
theorem Irrational.tsum_div_pow_of_shift_eq {b : ℕ} (hb : 2 ≤ b) {d d' : ℕ → ℚ} {B : ℝ}
    (hdB : ∀ n, |(d n : ℝ)| ≤ B) (hdB' : ∀ n, |(d' n : ℝ)| ≤ B) {j K : ℕ}
    (hjK : ∀ i, d (j + i) = d' (K + i))
    (h : Irrational (∑' n : ℕ, (d n : ℝ) / b ^ (n + 1))) :
    Irrational (∑' n : ℕ, (d' n : ℝ) / b ^ (n + 1)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hT : seriesTail b (fun n ↦ (d n : ℝ)) j = seriesTail b (fun n ↦ (d' n : ℝ)) K :=
    tsum_congr fun i ↦ by dsimp only; rw [hjK]
  rw [tsum_div_pow_eq_sum_add_seriesTail hb hdB j] at h
  rw [tsum_div_pow_eq_sum_add_seriesTail hb hdB' K]
  rintro ⟨r, hr⟩
  refine h ⟨∑ n ∈ range j, d n / b ^ (n + 1) +
    (r - ∑ n ∈ range K, d' n / b ^ (n + 1)) * b ^ K / b ^ j, ?_⟩
  push_cast
  rw [hr, hT]
  field_simp
  ring

end ZeroRun

section Alphabet

variable {α : Type*} [Finite α] {b : ℕ}

/-- A series whose coefficients are weights of letters of a finite alphabet converges. -/
theorem summable_comp_div_pow (hb : 2 ≤ b) (s : ℕ → α) (w : α → ℝ) :
    Summable fun n : ℕ ↦ w (s n) / b ^ (n + 1) := by
  have := Fintype.ofFinite α
  exact summable_div_pow_of_abs_le hb (B := ∑ a, |w a|) fun n ↦
    single_le_sum (f := fun a ↦ |w a|) (fun a _ ↦ abs_nonneg _) (mem_univ (s n))

/-- A common denominator for finitely many rational weights. -/
theorem exists_natCast_mul_eq_intCast (w : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ W : α → ℤ, ∀ a, (D : ℚ) * w a = W a := by
  have := Fintype.ofFinite α
  refine ⟨∏ a, (w a).den, prod_pos fun a _ ↦ (w a).den_pos,
    fun a ↦ (w a).num * ((∏ a, (w a).den) / (w a).den : ℕ), fun a ↦ ?_⟩
  obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun a ↦ (w a).den) (mem_univ a)
  dsimp only
  rw [hm, Nat.mul_div_cancel_left _ (w a).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- **Rational weights along a sequence with long homogeneous runs.** Let `s` be a sequence in a
finite alphabet in which every letter has a run of every length `L`, let `w` be rational weights
and `b ≥ 2`. Then `∑ₙ w (s n) / b ^ (n + 1)` is irrational unless `w` is constant.

Clearing denominators and subtracting the minimum weight gives nonnegative bounded integer
coefficients, which vanish on the runs of a minimizing letter and are positive on the runs of any
other letter; `irrational_tsum_div_pow_of_zero_runs` applies. -/
theorem irrational_tsum_comp_div_pow (hb : 2 ≤ b) {s : ℕ → α}
    (hs : ∀ a L, ∃ k, ∀ i < L, s (k + i) = a) {w : α → ℚ} (hw : ∃ a a', w a ≠ w a') :
    Irrational (∑' n : ℕ, (w (s n) : ℝ) / b ^ (n + 1)) := by
  have : Nonempty α := ⟨s 0⟩
  obtain ⟨D, hD, W, hW⟩ := exists_natCast_mul_eq_intCast w
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min W
  obtain ⟨a₁, ha₁⟩ := Finite.exists_max W
  have hWinj (a a' : α) (h : W a = W a') : w a = w a' := by
    have h' : (D : ℚ) * w a = D * w a' := by rw [hW, hW, h]
    exact mul_left_cancel₀ (by exact_mod_cast hD.ne') h'
  obtain ⟨a, ha⟩ : ∃ a, W a₀ < W a := by
    obtain ⟨a, a', h⟩ := hw
    by_cases h₀ : W a = W a₀
    · exact ⟨a', lt_of_le_of_ne (ha₀ a') fun h' ↦ h (hWinj _ _ (h₀.trans h'))⟩
    · exact ⟨a, lt_of_le_of_ne (ha₀ a) (Ne.symm h₀)⟩
  set d : ℕ → ℤ := fun n ↦ W (s n) - W a₀
  have hirr : Irrational (∑' n : ℕ, (d n : ℝ) / b ^ (n + 1)) := by
    refine irrational_tsum_div_pow_of_zero_runs hb (B := W a₁ - W a₀)
      (fun n ↦ sub_nonneg.2 (ha₀ _)) (fun n ↦ sub_le_sub_right (ha₁ _) _)
      (fun L ↦ ?_) fun N ↦ ?_
    · obtain ⟨k, hk⟩ := hs a₀ L
      exact ⟨k, fun i hi ↦ by simp [d, hk i hi]⟩
    · obtain ⟨k, hk⟩ := hs a (N + 1)
      exact ⟨k + N, by omega, by simp [d, hk N (by omega), ha]⟩
  have hsplit : ∑' n : ℕ, (d n : ℝ) / b ^ (n + 1) =
      D * ∑' n : ℕ, (w (s n) : ℝ) / b ^ (n + 1) - W a₀ / (b - 1) := by
    rw [← tsum_const_div_pow hb, ← tsum_mul_left,
      ← ((summable_comp_div_pow hb s fun a ↦ (w a : ℝ)).mul_left _).tsum_sub
        (summable_comp_div_pow hb s fun _ ↦ (W a₀ : ℝ))]
    refine tsum_congr fun n ↦ ?_
    have h := congrArg (Rat.cast : ℚ → ℝ) (hW (s n))
    push_cast at h
    simp only [d]
    push_cast
    rw [← h]
    ring
  rintro ⟨r, hr⟩
  refine hirr ⟨D * r - W a₀ / (b - 1), ?_⟩
  rw [hsplit, ← hr]
  push_cast
  ring

omit [Finite α] in
/-- With constant weights `c`, the series is `c / (b - 1)`. -/
theorem tsum_comp_div_pow_of_forall_eq (hb : 2 ≤ b) (s : ℕ → α) {w : α → ℚ} {c : ℚ}
    (hw : ∀ a, w a = c) : ∑' n : ℕ, (w (s n) : ℝ) / b ^ (n + 1) = (c / (b - 1) : ℚ) := by
  simp only [hw]
  rw [tsum_const_div_pow hb]
  push_cast
  rfl

/-- **Rationality criterion for weighted run sequences.** Along a sequence in a finite alphabet in
which every letter has runs of every length, `∑ₙ w (s n) / b ^ (n + 1)` with rational weights is
rational if and only if `w` is constant. -/
theorem exists_tsum_comp_div_pow_eq_ratCast_iff (hb : 2 ≤ b) {s : ℕ → α}
    (hs : ∀ a L, ∃ k, ∀ i < L, s (k + i) = a) (w : α → ℚ) :
    (∃ r : ℚ, ∑' n : ℕ, (w (s n) : ℝ) / b ^ (n + 1) = r) ↔ ∀ a a', w a = w a' := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ ⟨_, tsum_comp_div_pow_of_forall_eq hb s
    (c := w (s 0)) fun a ↦ h a (s 0)⟩⟩
  by_contra hw
  simp only [not_forall] at hw
  exact irrational_tsum_comp_div_pow hb hs hw ⟨r, hr.symm⟩

end Alphabet

namespace Nat

/-- The element after `nth P n` satisfying `P` is `nth P (n + 1)`. -/
theorem nth_succ_le_of_nth_lt {P : ℕ → Prop} (hP : (Set.ofPred P).Infinite)
    {n m : ℕ} (hm : P m) (h : nth P n < m) : nth P (n + 1) ≤ m := by
  classical
  rw [← nth_count hm] at h ⊢
  have := (nth_strictMono hP).lt_iff_lt.1 h
  exact (nth_strictMono hP).monotone (by omega)

/-- **Index bridge between enumerations.** Let `Q` imply `P`, both infinite. If the `L`
consecutive `P`-elements `nth P k, …, nth P (k + L - 1)` all satisfy `Q`, they are also
consecutive `Q`-elements, starting at index `count Q (nth P k)`. -/
theorem nth_count_add_eq_nth_add {P Q : ℕ → Prop} [DecidablePred Q]
    (hP : (Set.ofPred P).Infinite) (hQ : (Set.ofPred Q).Infinite) (hQP : ∀ n, Q n → P n) {k L : ℕ}
    (h : ∀ i < L, Q (nth P (k + i))) :
    ∀ i < L, nth Q (count Q (nth P k) + i) = nth P (k + i) := by
  intro i
  induction i with
  | zero => exact fun _ ↦ nth_count (h 0 (by omega))
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    have hlt : nth P (k + i) < nth P (k + (i + 1)) := nth_strictMono hP (by omega)
    refine le_antisymm ?_ ?_
    · exact nth_succ_le_of_nth_lt hQ (h _ hi) (ih ▸ hlt)
    · rw [← add_assoc]
      refine nth_succ_le_of_nth_lt (P := P) hP (hQP _ (nth_mem_of_infinite hQ _)) ?_
      rw [← ih]
      exact nth_strictMono hQ (by omega)

end Nat

namespace RokickiConstant

/-- The primes coprime to a positive `q` form an infinite set. -/
theorem infinite_setOf_prime_and_coprime {q : ℕ} (hq : q ≠ 0) :
    {p : ℕ | p.Prime ∧ p.Coprime q}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max a q + 1)
  refine ⟨p, ⟨hpp, (Nat.Prime.coprime_iff_not_dvd hpp).2 fun hd ↦ ?_⟩, by omega⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd
  omega

/-- The `n`-th prime coprime to `q`, counting from `n = 0`. For `q = 4` these are the odd
primes, `coprimePrime 4 n = oddPrime n` (`coprimePrime_four`). -/
noncomputable def coprimePrime (q n : ℕ) : ℕ := Nat.nth (fun p ↦ p.Prime ∧ p.Coprime q) n

variable {q : ℕ}

/-- `coprimePrime q n` is prime. -/
theorem prime_coprimePrime (hq : q ≠ 0) (n : ℕ) : (coprimePrime q n).Prime :=
  (Nat.nth_mem_of_infinite (infinite_setOf_prime_and_coprime hq) n).1

/-- `coprimePrime q n` is coprime to `q`. -/
theorem coprime_coprimePrime (hq : q ≠ 0) (n : ℕ) : (coprimePrime q n).Coprime q :=
  (Nat.nth_mem_of_infinite (infinite_setOf_prime_and_coprime hq) n).2

/-- The primes coprime to `q` are enumerated in increasing order. -/
theorem coprimePrime_strictMono (hq : q ≠ 0) : StrictMono (coprimePrime q) :=
  Nat.nth_strictMono (infinite_setOf_prime_and_coprime hq)

/-- If the consecutive primes `p_k, …, p_{k+L-1}` are coprime to `q`, they are consecutive
primes coprime to `q`: `coprimePrime q (j + i) = p_{k+i}` for `i < L`, with `j` independent
of `i`. -/
theorem exists_coprimePrime_add_eq (hq : q ≠ 0) {k L : ℕ}
    (h : ∀ i < L, (Nat.nth Nat.Prime (k + i)).Coprime q) :
    ∃ j, ∀ i < L, coprimePrime q (j + i) = Nat.nth Nat.Prime (k + i) :=
  ⟨_, Nat.nth_count_add_eq_nth_add Nat.infinite_setOfPred_prime
    (infinite_setOf_prime_and_coprime hq) (fun _ h ↦ h.1)
    fun i hi ↦ ⟨Nat.prime_nth_prime _, h i hi⟩⟩

/-- **Index bridge**: from some point on, the primes coprime to `q` are the primes shifted by a
fixed amount, `coprimePrime q (j + i) = p_{q+i}` for all `i`. -/
theorem exists_forall_coprimePrime_add_eq (hq : q ≠ 0) :
    ∃ j, ∀ i, coprimePrime q (j + i) = Nat.nth Nat.Prime (q + i) := by
  have hcop (i : ℕ) : (Nat.nth Nat.Prime (q + i)).Coprime q := by
    refine (Nat.Prime.coprime_iff_not_dvd (Nat.prime_nth_prime _)).2 fun hd ↦ ?_
    have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd
    have h₂ := Nat.add_two_le_nth_prime (q + i)
    omega
  refine ⟨Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) (Nat.nth Nat.Prime q), fun i ↦ ?_⟩
  exact Nat.nth_count_add_eq_nth_add (L := i + 1) Nat.infinite_setOfPred_prime
    (infinite_setOf_prime_and_coprime hq) (fun _ h ↦ h.1)
    (fun i _ ↦ ⟨Nat.prime_nth_prime _, hcop i⟩) i (by omega)

/-- The primes after `p_0 = 2` are different from `2`. -/
theorem nth_prime_one_add_ne_two (i : ℕ) : Nat.nth Nat.Prime (1 + i) ≠ 2 := by
  have := oddPrime_mod_four i
  rw [oddPrime, add_comm] at this
  omega

/-- **Index bridge for Rokicki's constant**: the primes coprime to `4` are the odd primes,
`coprimePrime 4 n = oddPrime n = p_{n+1}`. -/
theorem coprimePrime_four (n : ℕ) : coprimePrime 4 n = oddPrime n := by
  have hcop (i : ℕ) : (Nat.nth Nat.Prime (1 + i)).Coprime 4 :=
    ((Nat.coprime_primes (Nat.prime_nth_prime _) Nat.prime_two).2
      (nth_prime_one_add_ne_two i)).pow_right 2
  have hc : Nat.count (fun p ↦ p.Prime ∧ p.Coprime 4) (Nat.nth Nat.Prime 1) = 0 := by
    rw [Nat.nth_prime_one_eq_three]
    simp [Nat.count_succ, even_iff_two_dvd, Nat.not_prime_one]
  have := Nat.nth_count_add_eq_nth_add (L := n + 1) Nat.infinite_setOfPred_prime
    (infinite_setOf_prime_and_coprime (q := 4) (by norm_num)) (fun _ h ↦ h.1)
    (k := 1) (fun i _ ↦ ⟨Nat.prime_nth_prime _, hcop i⟩) n (by omega)
  rw [hc, zero_add] at this
  rw [coprimePrime, this, oddPrime, add_comm]

/-- The residue class of `coprimePrime q n` as a unit modulo `q`. -/
noncomputable def coprimePrimeUnit (q : ℕ) [NeZero q] (n : ℕ) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime (coprimePrime q n) (coprime_coprimePrime (NeZero.ne q) n)

@[simp]
theorem coe_coprimePrimeUnit [NeZero q] (n : ℕ) :
    (coprimePrimeUnit q n : ZMod q) = coprimePrime q n :=
  rfl

/-- **Shiu's theorem**, as a hypothesis on the modulus `q`: for every residue `a` coprime to `q`
and every length `L`, some `L` consecutive primes `p_k, p_{k+1}, …, p_{k+L-1}` are all congruent
to `a` modulo `q`. Here `p_k = Nat.nth Nat.Prime k` is the `k`-th prime, `p_0 = 2`.

D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. (2) 61 (2000), 359–373,
proves this, with infinitely many such strings, for every modulus `q` and residue `a` coprime to
it; the cases `q ≤ 2` are elementary (`shiuHypothesis_two`). It is not in Mathlib. The case
`L ≤ 1` is Dirichlet's theorem (`exists_forall_lt_nth_prime_modEq_of_le_one`). -/
def ShiuHypothesis (q : ℕ) : Prop :=
  ∀ a : ℕ, a.Coprime q → ∀ L : ℕ, ∃ k : ℕ, ∀ i < L, Nat.nth Nat.Prime (k + i) ≡ a [MOD q]

/-- Under Shiu's theorem, every unit class modulo `q` has runs of every length among the
consecutive primes coprime to `q`. -/
theorem ShiuHypothesis.exists_run [NeZero q] (h : ShiuHypothesis q) (u : (ZMod q)ˣ) (L : ℕ) :
    ∃ k, ∀ i < L, coprimePrimeUnit q (k + i) = u := by
  obtain ⟨k, hk⟩ := h (u : ZMod q).val (ZMod.val_coe_unit_coprime u) L
  have hcop (i : ℕ) (hi : i < L) : (Nat.nth Nat.Prime (k + i)).Coprime q := by
    have := (hk i hi).gcd_eq
    rw [Nat.Coprime, this]
    exact ZMod.val_coe_unit_coprime u
  obtain ⟨j, hj⟩ := exists_coprimePrime_add_eq (NeZero.ne q) hcop
  refine ⟨j, fun i hi ↦ Units.ext ?_⟩
  rw [coe_coprimePrimeUnit, hj i hi, (ZMod.natCast_eq_natCast_iff _ _ _).2 (hk i hi),
    ZMod.natCast_zmod_val]

/-- The case `L ≤ 1` of `ShiuHypothesis` is Dirichlet's theorem on primes in arithmetic
progressions. -/
theorem exists_forall_lt_nth_prime_modEq_of_le_one (hq : q ≠ 0) {a : ℕ} (ha : a.Coprime q)
    {L : ℕ} (hL : L ≤ 1) : ∃ k : ℕ, ∀ i < L, Nat.nth Nat.Prime (k + i) ≡ a [MOD q] := by
  have : NeZero q := ⟨hq⟩
  obtain ⟨p, -, hp, hpa⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime a q).2 ha) 0
  refine ⟨Nat.count Nat.Prime p, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  rw [add_zero, Nat.nth_count hp]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hpa

/-- Shiu's hypothesis for `q = 2` is elementary: all primes after `p_0 = 2` are odd. -/
theorem shiuHypothesis_two : ShiuHypothesis 2 := by
  intro a ha L
  refine ⟨1, fun i _ ↦ ?_⟩
  have hodd := (Nat.prime_nth_prime (1 + i)).eq_two_or_odd.resolve_left
    (nth_prime_one_add_ne_two i)
  have ha' : a % 2 = 1 := by
    by_contra h
    have h2a : 2 ∣ a := by omega
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm ha) h2a
    omega
  exact hodd.trans ha'.symm

end RokickiConstant

namespace Real

open RokickiConstant

variable {q : ℕ} [NeZero q] {b : ℕ}

/-- The **weighted residue constant** of modulus `q`, base `b` and rational weights `w` on the
units modulo `q`: `∑ₙ w (rₙ mod q) / b ^ (n + 1)`, where `r₀ < r₁ < ⋯` are the primes coprime
to `q`. -/
noncomputable def weightedResidueConstant (q : ℕ) [NeZero q] (b : ℕ) (w : (ZMod q)ˣ → ℚ) : ℝ :=
  ∑' n : ℕ, (w (coprimePrimeUnit q n) : ℝ) / b ^ (n + 1)

/-- The **unit-class constant** `∑ₙ [rₙ ≡ u (mod q)] / b ^ (n + 1)` of a unit `u` modulo `q`,
where `r₀ < r₁ < ⋯` are the primes coprime to `q`. For `q = 4`, `u = 3` it is Rokicki's digit
sequence read in base `b` (`unitClassConstant_four_three`). -/
noncomputable def unitClassConstant (q : ℕ) [NeZero q] (b : ℕ) (u : (ZMod q)ˣ) : ℝ :=
  weightedResidueConstant q b fun v ↦ if v = u then 1 else 0

/-- With constant weight `c` the weighted residue constant is `c / (b - 1)`. -/
theorem weightedResidueConstant_const (hb : 2 ≤ b) (c : ℚ) :
    weightedResidueConstant q b (fun _ ↦ c) = (c / (b - 1) : ℚ) :=
  tsum_comp_div_pow_of_forall_eq hb (coprimePrimeUnit q) (w := fun _ ↦ c) fun _ ↦ rfl

/-- The weighted residue constant is the corresponding combination of unit-class constants. -/
theorem weightedResidueConstant_eq_sum (hb : 2 ≤ b) (w : (ZMod q)ˣ → ℚ) :
    weightedResidueConstant q b w = ∑ u, (w u : ℝ) * unitClassConstant q b u := by
  simp only [unitClassConstant, weightedResidueConstant, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun u _ ↦ (summable_comp_div_pow hb (coprimePrimeUnit q)
    (fun v ↦ ((if v = u then 1 else 0 : ℚ) : ℝ))).mul_left _]
  refine tsum_congr fun n ↦ ?_
  rw [sum_eq_single (coprimePrimeUnit q n) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp [div_eq_mul_inv]

/-- The weighted residue constant is `ℚ`-linear in the weights. -/
theorem weightedResidueConstant_mul_add_mul (hb : 2 ≤ b) (c c' : ℚ) (w w' : (ZMod q)ˣ → ℚ) :
    weightedResidueConstant q b (fun u ↦ c * w u + c' * w' u) =
      c * weightedResidueConstant q b w + c' * weightedResidueConstant q b w' := by
  simp only [weightedResidueConstant_eq_sum hb, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  push_cast
  ring

/-- The unit-class constants sum to `1 / (b - 1)`. -/
theorem sum_unitClassConstant (hb : 2 ≤ b) :
    ∑ u : (ZMod q)ˣ, unitClassConstant q b u = 1 / (b - 1) := by
  have h := weightedResidueConstant_eq_sum (q := q) hb fun _ ↦ 1
  rw [weightedResidueConstant_const hb] at h
  simpa using h.symm

/-- **Unit-class constants are irrational**, unconditionally: for `q ≥ 3`, every unit `u` modulo
`q` and every base `b ≥ 2`. The digits agree with those of `classConstant q u b` after a shift
(`exists_forall_coprimePrime_add_eq`), and that constant is irrational. -/
theorem irrational_unitClassConstant (hq : 3 ≤ q) (hb : 2 ≤ b) (u : (ZMod q)ˣ) :
    Irrational (unitClassConstant q b u) := by
  set a := (u : ZMod q).val
  have ha : a.Coprime q := ZMod.val_coe_unit_coprime u
  obtain ⟨j, hj⟩ := exists_forall_coprimePrime_add_eq (NeZero.ne q)
  have h := irrational_classConstant hq ha hb
  set d : ℕ → ℚ := fun k ↦ if Nat.nth Nat.Prime k % q = a % q then 1 else 0
  set d' : ℕ → ℚ := fun n ↦ if coprimePrimeUnit q n = u then 1 else 0
  have hd (k : ℕ) : |(d k : ℝ)| ≤ 1 := by simp only [d]; split_ifs <;> simp
  have hd' (n : ℕ) : |(d' n : ℝ)| ≤ 1 := by simp only [d']; split_ifs <;> simp
  have hc : classConstant q a b = ∑' k : ℕ, (d k : ℝ) / b ^ (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    simp only [d]
    split_ifs <;> simp
  rw [hc] at h
  refine h.tsum_div_pow_of_shift_eq hb hd hd' (j := q) (K := j) fun i ↦ ?_
  simp only [d]
  congr 1
  rw [Units.ext_iff, coe_coprimePrimeUnit, hj i, eq_iff_iff, ← ZMod.natCast_zmod_val (u : ZMod q),
    ZMod.natCast_eq_natCast_iff']

/-- **Moduli with two unit classes, unconditionally.** If `q ≥ 3` has exactly the units `1` and
`u` (that is, `q ∈ {3, 4, 6}`), a weighted residue constant with rational weights is rational if
and only if the two weights agree. -/
theorem exists_weightedResidueConstant_eq_ratCast_iff_of_two_units (hq : 3 ≤ q) (hb : 2 ≤ b)
    {u : (ZMod q)ˣ} (hu₁ : u ≠ 1) (hu : ∀ v : (ZMod q)ˣ, v = 1 ∨ v = u) (w : (ZMod q)ˣ → ℚ) :
    (∃ r : ℚ, weightedResidueConstant q b w = r) ↔ ∀ v v', w v = w v' := by
  have hsplit : weightedResidueConstant q b w =
      ((w 1 / (b - 1) : ℚ) : ℝ) + ((w u - w 1 : ℚ) : ℝ) * unitClassConstant q b u := by
    have hs := sum_unitClassConstant (q := q) hb
    rw [weightedResidueConstant_eq_sum hb]
    have huniv : (univ : Finset (ZMod q)ˣ) = {1, u} := by
      ext v
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact hu v
    rw [huniv, sum_pair hu₁.symm] at hs ⊢
    have hb1 : (b : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    push_cast
    rw [div_eq_mul_one_div, ← hs]
    ring
  constructor
  · rintro ⟨r, hr⟩ v v'
    by_contra hne
    have hne' : w u - w 1 ≠ 0 := by
      intro h0
      rcases hu v with rfl | rfl <;> rcases hu v' with rfl | rfl <;>
        simp_all [sub_eq_zero]
    refine irrational_unitClassConstant hq hb u ⟨(r - w 1 / (b - 1)) / (w u - w 1), ?_⟩
    have hne'' : ((w u - w 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne'
    rw [hr] at hsplit
    push_cast at hsplit hne'' ⊢
    field_simp
    linarith
  · intro h
    have : w = fun _ ↦ w 1 := funext fun v ↦ h v 1
    rw [this, weightedResidueConstant_const hb]
    exact ⟨_, rfl⟩

/-- The unit `3` modulo `4`. -/
def unitThreeModFour : (ZMod 4)ˣ := ZMod.unitOfCoprime 3 (by norm_num)

/-- **Index bridge for Rokicki's digits**: the unit-class constant of `3` modulo `4` in base `b`
is Rokicki's digit sequence read in base `b`. -/
theorem unitClassConstant_four_three (b : ℕ) :
    unitClassConstant 4 b unitThreeModFour = rokickiConstantBase b := by
  refine tsum_congr fun n ↦ ?_
  have hd : rokickiDigit n = if oddPrime n % 4 = 3 then 1 else 0 := rfl
  have hiff : coprimePrimeUnit 4 n = unitThreeModFour ↔ oddPrime n % 4 = 3 := by
    rw [Units.ext_iff, coe_coprimePrimeUnit, coprimePrime_four, unitThreeModFour,
      ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff']
  rw [hd]
  by_cases h : oddPrime n % 4 = 3
  · simp [h, hiff.2 h]
  · simp [h, mt hiff.1 h]

/-- **Rokicki's constant is a unit-class constant**: `ρ = ∑ₙ [rₙ ≡ 3 (mod 4)] / 2 ^ (n + 1)`
over the primes `rₙ` coprime to `4`. -/
theorem unitClassConstant_four_three_two :
    unitClassConstant 4 2 unitThreeModFour = rokickiConstant := by
  rw [unitClassConstant_four_three, rokickiConstantBase_two]

/-- The units modulo `4` are `1` and `3`. -/
theorem eq_one_or_eq_unitThreeModFour (v : (ZMod 4)ˣ) : v = 1 ∨ v = unitThreeModFour := by
  have hc := ZMod.val_coe_unit_coprime v
  have hl := ZMod.val_lt (v : ZMod 4)
  have h : (v : ZMod 4).val = 1 ∨ (v : ZMod 4).val = 3 := by
    interval_cases h : (v : ZMod 4).val <;> revert hc <;> decide
  rcases h with h | h
  · left
    rw [Units.ext_iff, ← ZMod.natCast_zmod_val (v : ZMod 4), h]
    rfl
  · right
    rw [Units.ext_iff, ← ZMod.natCast_zmod_val (v : ZMod 4), h]
    rfl

/-- **Weighted residues modulo `4`, unconditionally**: for rational weights `w₁, w₃` on the
odd primes `≡ 1` and `≡ 3 (mod 4)` and any base `b ≥ 2`, the number
`∑ₙ w (pₙ₊₂ mod 4) / b ^ (n + 1)` is rational if and only if `w₁ = w₃`. -/
theorem exists_weightedResidueConstant_four_eq_ratCast_iff (hb : 2 ≤ b) (w : (ZMod 4)ˣ → ℚ) :
    (∃ r : ℚ, weightedResidueConstant 4 b w = r) ↔ ∀ v v', w v = w v' :=
  exists_weightedResidueConstant_eq_ratCast_iff_of_two_units (by norm_num) hb
    (u := unitThreeModFour) (by decide) eq_one_or_eq_unitThreeModFour w

end Real

namespace RokickiConstant.ShiuHypothesis

open Real

variable {q : ℕ} [NeZero q] {b : ℕ}

/-- **Weighted residues under Shiu's theorem**: a weighted residue constant with nonconstant
rational weights is irrational. -/
theorem irrational_weightedResidueConstant (h : ShiuHypothesis q) (hb : 2 ≤ b)
    {w : (ZMod q)ˣ → ℚ} (hw : ∃ u v, w u ≠ w v) : Irrational (weightedResidueConstant q b w) :=
  irrational_tsum_comp_div_pow hb h.exists_run hw

/-- **Rationality criterion for weighted residues** under Shiu's theorem: for `b ≥ 2` and
rational weights `w` on the units modulo `q`, `∑ₙ w (rₙ mod q) / b ^ (n + 1)` over the primes
`rₙ` coprime to `q` is rational if and only if `w` is constant. -/
theorem exists_weightedResidueConstant_eq_ratCast_iff (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (w : (ZMod q)ˣ → ℚ) :
    (∃ r : ℚ, weightedResidueConstant q b w = r) ↔ ∀ u v, w u = w v :=
  exists_tsum_comp_div_pow_eq_ratCast_iff hb h.exists_run w

/-- **All rational linear relations among `1` and the unit-class constants**, under Shiu's
theorem: `c₀ + ∑ᵤ cᵤ xᵤ = 0` holds exactly when all `cᵤ` equal some `t` and `c₀ = -t / (b - 1)`,
that is, exactly for the rational multiples of `∑ᵤ xᵤ = 1 / (b - 1)` (`sum_unitClassConstant`). -/
theorem ratCast_add_sum_mul_unitClassConstant_eq_zero_iff (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (c₀ : ℚ) (c : (ZMod q)ˣ → ℚ) :
    (c₀ : ℝ) + ∑ u, (c u : ℝ) * unitClassConstant q b u = 0 ↔
      ∃ t : ℚ, (∀ u, c u = t) ∧ c₀ = -t / (b - 1) := by
  rw [← weightedResidueConstant_eq_sum hb]
  constructor
  · intro H
    have hc := (h.exists_weightedResidueConstant_eq_ratCast_iff hb c).1
      ⟨-c₀, by push_cast; linarith⟩
    refine ⟨c 1, fun u ↦ hc u 1, ?_⟩
    have hc' : c = fun _ ↦ c 1 := funext fun u ↦ hc u 1
    rw [hc', weightedResidueConstant_const hb] at H
    have H' : c₀ + c 1 / (b - 1) = 0 := by exact_mod_cast H
    rw [neg_div]
    linarith
  · rintro ⟨t, ht, rfl⟩
    have hc' : c = fun _ ↦ t := funext ht
    rw [hc', weightedResidueConstant_const hb]
    push_cast
    ring

/-- **Linear independence of the unit-class constants**, under Shiu's theorem: omitting any one
unit `u₀`, the number `1` and the unit-class constants `xᵤ`, `u ≠ u₀`, are linearly independent
over `ℚ`. -/
theorem linearIndependent_unitClassConstant (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (u₀ : (ZMod q)ˣ) :
    LinearIndependent ℚ fun i : Option {u // u ≠ u₀} ↦
      i.elim (1 : ℝ) fun u ↦ unitClassConstant q b u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  set c : (ZMod q)ˣ → ℚ := fun u ↦ if hu : u = u₀ then 0 else g (some ⟨u, hu⟩)
  have hsum : ∑ u, (c u : ℝ) * unitClassConstant q b u =
      ∑ u : {u // u ≠ u₀}, g (some u) • unitClassConstant q b u := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ u₀]
    simp only [c, dite_true, Rat.cast_zero, zero_mul, zero_add, Rat.smul_def]
    exact sum_congr rfl fun u _ ↦ by simp [u.2]
  obtain ⟨t, ht, h0⟩ := (h.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff hb (g none) c).1
    (by rw [hsum]; simpa [Rat.smul_def] using hg)
  have ht0 : t = 0 := by rw [← ht u₀]; simp [c]
  rintro (_ | u)
  · rw [h0, ht0]
    simp
  · have := ht u
    simpa [c, u.2, ht0] using this

end RokickiConstant.ShiuHypothesis
