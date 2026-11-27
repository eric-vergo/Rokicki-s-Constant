/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.CrossBaseRunGrowthTargets
import RokickiConstant.General.Automatic
import RokickiConstant.General.Diophantine

/-!
# Dyadic binary coefficients force constant blocks of prime digits

Let `b = 2 ^ k` with `k ≥ 2`, write `Xᵢ` for the binary tails of `ρ` and `Yₗ` for the base-`b`
tails of `F(1 / b)`, both read from the prime digits `d = rokickiDigit`. A relation
`A ± 2 ^ u ρ = m 2 ^ v F(1 / b)` makes `± X_{kl - v + u} - m Yₗ` an integer whenever `v ≤ k l`
(`exists_mul_binaryTail_sub_eq_intCast`).

A run of `L` zeros at `l` gives `0 ≤ Yₗ ≤ b ^ (-L)`, a run of ones gives
`0 ≤ 1 - (b - 1) Yₗ ≤ b ^ (-L)`. With `m < 2 ^ c`, the binary tail after `k l - v + u` is
therefore within `2 ^ (c - k L)` of an integer, so `k L - c` binary digits are constant there:

* sign `+`: a zero run produces a zero run (`rokickiDigit_eq_zero_of_relation_pos`);
* sign `-`: a zero run produces a run of ones (`rokickiDigit_eq_one_of_relation_neg`), and if
  `b - 1 ∣ m` a run of ones produces a zero run (`rokickiDigit_eq_zero_of_relation_neg`).

`forall_block_of_transport` iterates such a transport of runs on padded intervals: a constant
interval `[j - D, j + 1 + D)` grows into constant blocks `[j k ^ n, (j + 1) k ^ n)` for every `n`.
A positive mean of the digits forbids an all-zero block for large `n`
(`eventually_exists_ne_zero_of_tendsto_mean`), which proves the staged statements from zero runs
of every length and a positive digit density (`positiveDyadicObstruction_of_runs`,
`negativeDyadicObstruction_of_runs`). For the negative sign the digit alternates between
generations, and the even generations are all zero.
-/

open Filter Finset Real
open scoped Topology

namespace RokickiConstant.CrossBase

section Tails

variable {d : ℕ → ℕ}

/-- A binary tail below `2 ^ (-M)` begins with `M` zeros. -/
theorem eq_zero_of_binaryTail_lt (hd : ∀ k, d k ≤ 1) {n M : ℕ}
    (h : binaryTail d n < 1 / 2 ^ M) {j : ℕ} (hj : j < M) : d (n + j) = 0 := by
  by_contra hne
  have h₁ := one_div_two_pow_le_binaryTail hd (show d (n + j) = 1 by have := hd (n + j); omega)
  have hle : (1 : ℝ) / 2 ^ M ≤ 1 / 2 ^ (j + 1) :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)
  linarith

/-- A binary tail above `1 - 2 ^ (-M)` begins with `M` ones. -/
theorem eq_one_of_one_sub_lt_binaryTail (hd : ∀ k, d k ≤ 1) {n M : ℕ}
    (h : 1 - 1 / 2 ^ M < binaryTail d n) {j : ℕ} (hj : j < M) : d (n + j) = 1 := by
  by_contra hne
  have h₀ := binaryTail_le_one_sub_one_div_two_pow hd
    (show d (n + j) = 0 by have := hd (n + j); omega)
  have hle : (1 : ℝ) / 2 ^ M ≤ 1 / 2 ^ (j + 1) :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)
  linarith

/-- Digits in `{0, 1}` keep every base-`b` tail at most `1 / (b - 1)`. -/
theorem sub_one_mul_expansionTail_le_one {b : ℕ} (hb : 2 ≤ b) (hd : ∀ k, d k ≤ 1) (n : ℕ) :
    ((b : ℝ) - 1) * expansionTail b d n ≤ 1 := by
  have hd' (k : ℕ) : (b - 1) * d k < b := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd k) with h | h <;> rw [h] <;> omega
  have he : expansionTail b (fun k ↦ (b - 1) * d k) n = ((b : ℝ) - 1) * expansionTail b d n := by
    rw [expansionTail, expansionTail, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, mul_div_assoc]
  exact he ▸ (expansionTail_mem_Icc hb hd' n).2

/-- Passing a run of `L` zeros multiplies the base-`b` tail by `b ^ L`. -/
theorem expansionTail_add_of_forall_eq_zero {b : ℕ} (hb : 2 ≤ b) (hd : ∀ k, d k < b) {l L : ℕ}
    (h : ∀ j < L, d (l + j) = 0) :
    expansionTail b d (l + L) = b ^ L * expansionTail b d l := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, expansionTail_succ hb hd, ih fun j hj ↦ h j (by omega), h L (by omega)]
    push_cast
    ring

/-- Passing a run of `L` ones multiplies the distance `1 - (b - 1) Yₗ` from the all-ones tail
by `b ^ L`. -/
theorem one_sub_mul_expansionTail_add_of_forall_eq_one {b : ℕ} (hb : 2 ≤ b)
    (hd : ∀ k, d k < b) {l L : ℕ} (h : ∀ j < L, d (l + j) = 1) :
    1 - ((b : ℝ) - 1) * expansionTail b d (l + L) =
      b ^ L * (1 - ((b : ℝ) - 1) * expansionTail b d l) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, expansionTail_succ hb hd, h L (by omega), pow_succ]
    have := ih fun j hj ↦ h j (by omega)
    push_cast
    linear_combination (b : ℝ) * this

end Tails

section Transport

/-- With binary coefficient `s 2 ^ u`, the shifted binary tail of `ρ` and `m` times an aligned
sparse tail differ by an integer. -/
theorem exists_mul_binaryTail_sub_eq_intCast {k v m u i l : ℕ} {A s : ℤ} (hk : 2 ≤ k)
    (hil : i + v = k * l) (h : relation k v m A (s * 2 ^ u)) :
    ∃ z : ℤ, s * binaryTail rokickiDigit (i + u) -
      m * expansionTail (2 ^ k) rokickiDigit l = z := by
  let b : ℕ := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  let P : ℕ := ∑ j ∈ range l, rokickiDigit j * b ^ (l - 1 - j)
  have hp : (b : ℝ) ^ l * rokickiConstantBase b - expansionTail b rokickiDigit l = P := by
    have hh := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (rokickiDigit_le_one j).trans_lt
      (by omega : 1 < b)) l
    simpa [P, rokickiConstantBase] using hh
  have hx := two_pow_mul_rokickiConstant_sub_oeisA362583 (i + u)
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at hx
  have hpw : (2 : ℝ) ^ i * 2 ^ v = (b : ℝ) ^ l := by simp [b, ← pow_add, ← pow_mul, hil]
  change (A : ℝ) + ((s * 2 ^ u : ℤ) : ℝ) * rokickiConstant =
    m * (2 : ℝ) ^ v * rokickiConstantBase b at h
  push_cast at h
  refine ⟨(m : ℤ) * P - s * oeisA362583 (i + u) - A * 2 ^ i, ?_⟩
  change (s : ℝ) * binaryTail rokickiDigit (i + u) - m * expansionTail b rokickiDigit l = _
  push_cast
  rw [pow_add] at hx
  linear_combination (-(s : ℝ)) * hx + (m : ℝ) * hp + (2 : ℝ) ^ i * h +
    (m : ℝ) * rokickiConstantBase b * hpw

/-- Splitting `b ^ L = 2 ^ (k L)` at a shorter exponent `c`. -/
private theorem cast_two_pow_pow_eq {k L c : ℕ} (hc : c ≤ k * L) :
    ((2 ^ k : ℕ) : ℝ) ^ L = 2 ^ c * 2 ^ (k * L - c) := by
  rw [← pow_add, Nat.add_sub_cancel' hc, Nat.cast_pow, Nat.cast_two, ← pow_mul]

/-- A quantity `Z ≥ 0` with `2 ^ c 2 ^ M Z ≤ 1` stays below `2 ^ (-M)` after multiplication by
any `q < 2 ^ c`. -/
private theorem mul_lt_one_div_two_pow {q c M : ℕ} {Z : ℝ} (hq : q < 2 ^ c) (hZ : 0 ≤ Z)
    (h : 2 ^ c * 2 ^ M * Z ≤ 1) : q * Z < 1 / 2 ^ M := by
  have hq' : (q : ℝ) + 1 ≤ 2 ^ c := by exact_mod_cast hq
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  rw [lt_div_iff₀ hM]
  rcases (mul_nonneg hM.le hZ).eq_or_lt with h₀ | hpos
  · rw [show (q : ℝ) * Z * 2 ^ M = q * (2 ^ M * Z) by ring, ← h₀]
    simp
  · nlinarith [mul_le_mul_of_nonneg_right hq' hpos.le]

/-- A number in `(0, 1)` minus a number in `[0, 1)` is an integer only if it is `0`. -/
private theorem eq_zero_of_sub_eq_intCast {x y : ℝ} {w : ℤ} (hx : x ∈ Set.Ioo 0 1) (hy : 0 ≤ y)
    (hy' : y < 1) (h : x - y = w) : w = 0 := by
  have h₁ : w < 1 := by exact_mod_cast (show (w : ℝ) < 1 by linarith [hx.2])
  have h₂ : -1 < w := by exact_mod_cast (show (-1 : ℝ) < w by linarith [hx.1])
  omega

/-- The negative of a number in `(0, 1)` minus a number in `[0, 1)` is an integer only if it
is `-1`. -/
private theorem eq_neg_one_of_neg_sub_eq_intCast {x y : ℝ} {w : ℤ} (hx : x ∈ Set.Ioo 0 1)
    (hy : 0 ≤ y) (hy' : y < 1) (h : -x - y = w) : w = -1 := by
  have h₁ : w < 0 := by exact_mod_cast (show (w : ℝ) < 0 by linarith [hx.1])
  have h₂ : -2 < w := by exact_mod_cast (show (-2 : ℝ) < w by linarith [hx.2])
  omega

/-- `2 ^ (-M) ≤ 1`. -/
private theorem one_div_two_pow_le_one (M : ℕ) : (1 : ℝ) / 2 ^ M ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

/-- After a zero run of length `L`, `m` times the sparse tail is below `2 ^ (c - k L)`. -/
private theorem mul_expansionTail_lt_of_forall_eq_zero {k m c l L : ℕ} (hk : 2 ≤ k)
    (hc : m < 2 ^ c) (hcL : c ≤ k * L) (hrun : ∀ j < L, rokickiDigit (l + j) = 0) :
    0 ≤ (m : ℝ) * expansionTail (2 ^ k) rokickiDigit l ∧
      (m : ℝ) * expansionTail (2 ^ k) rokickiDigit l < 1 / 2 ^ (k * L - c) := by
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  have hdb (n : ℕ) : rokickiDigit n < 2 ^ k := (rokickiDigit_le_one n).trans_lt (by omega)
  have hY₀ := (expansionTail_mem_Icc hb hdb l).1
  have hT := (expansionTail_mem_Icc hb hdb (l + L)).2
  rw [expansionTail_add_of_forall_eq_zero hb hdb hrun, cast_two_pow_pow_eq hcL] at hT
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hY₀, mul_lt_one_div_two_pow hc hY₀ hT⟩

/-- With coefficient `+2 ^ u`, a zero run of length `L` at an aligned index `l` produces
`k L - c` zeros after the binary index `k l - v + u`, once `m < 2 ^ c`. -/
theorem rokickiDigit_eq_zero_of_relation_pos {k v m u c l L : ℕ} {A : ℤ} (hk : 2 ≤ k)
    (hc : m < 2 ^ c) (h : relation k v m A ((2 : ℤ) ^ u)) (hl : v ≤ k * l)
    (hrun : ∀ j < L, rokickiDigit (l + j) = 0) {j : ℕ} (hj : j + c < k * L) :
    rokickiDigit (k * l - v + u + j) = 0 := by
  obtain ⟨z, hz⟩ := exists_mul_binaryTail_sub_eq_intCast (s := 1) hk (Nat.sub_add_cancel hl)
    (by rwa [one_mul])
  rw [Int.cast_one, one_mul] at hz
  obtain ⟨hy₀, hy⟩ := mul_expansionTail_lt_of_forall_eq_zero hk hc (by omega : c ≤ k * L) hrun
  have hz₀ := eq_zero_of_sub_eq_intCast (binaryTail_rokickiDigit_mem_Ioo _) hy₀
    (hy.trans_le (one_div_two_pow_le_one _)) hz
  rw [hz₀, Int.cast_zero, sub_eq_zero] at hz
  exact eq_zero_of_binaryTail_lt rokickiDigit_le_one (hz ▸ hy) (by omega : j < k * L - c)

/-- With coefficient `-2 ^ u`, a zero run produces a run of ones. -/
theorem rokickiDigit_eq_one_of_relation_neg {k v m u c l L : ℕ} {A : ℤ} (hk : 2 ≤ k)
    (hc : m < 2 ^ c) (h : relation k v m A (-((2 : ℤ) ^ u))) (hl : v ≤ k * l)
    (hrun : ∀ j < L, rokickiDigit (l + j) = 0) {j : ℕ} (hj : j + c < k * L) :
    rokickiDigit (k * l - v + u + j) = 1 := by
  obtain ⟨z, hz⟩ := exists_mul_binaryTail_sub_eq_intCast (s := -1) hk (Nat.sub_add_cancel hl)
    (by rwa [neg_one_mul])
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hz
  obtain ⟨hy₀, hy⟩ := mul_expansionTail_lt_of_forall_eq_zero hk hc (by omega : c ≤ k * L) hrun
  have hz₁ := eq_neg_one_of_neg_sub_eq_intCast (binaryTail_rokickiDigit_mem_Ioo _) hy₀
    (hy.trans_le (one_div_two_pow_le_one _)) hz
  rw [hz₁, Int.cast_neg, Int.cast_one] at hz
  exact eq_one_of_one_sub_lt_binaryTail rokickiDigit_le_one (by linarith)
    (by omega : j < k * L - c)

/-- With coefficient `-2 ^ u` and `b - 1 ∣ m`, a run of ones produces a zero run. -/
theorem rokickiDigit_eq_zero_of_relation_neg {k v m u c l L : ℕ} {A : ℤ} (hk : 2 ≤ k)
    (hc : m < 2 ^ c) (hm : 2 ^ k - 1 ∣ m) (h : relation k v m A (-((2 : ℤ) ^ u)))
    (hl : v ≤ k * l) (hrun : ∀ j < L, rokickiDigit (l + j) = 1) {j : ℕ} (hj : j + c < k * L) :
    rokickiDigit (k * l - v + u + j) = 0 := by
  obtain ⟨z, hz⟩ := exists_mul_binaryTail_sub_eq_intCast (s := -1) hk (Nat.sub_add_cancel hl)
    (by rwa [neg_one_mul])
  obtain ⟨q, rfl⟩ := hm
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  have hdb (n : ℕ) : rokickiDigit n < 2 ^ k := (rokickiDigit_le_one n).trans_lt (by omega)
  have hb₁ : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hb
    linarith
  have hle := sub_one_mul_expansionTail_le_one hb rokickiDigit_le_one (l + L)
  have hT₀ := (expansionTail_mem_Icc hb hdb (l + L)).1
  have hW := one_sub_mul_expansionTail_add_of_forall_eq_one hb hdb hrun
  rw [cast_two_pow_pow_eq (by omega : c ≤ k * L)] at hW
  have hW₁ : 2 ^ c * 2 ^ (k * L - c) *
      (1 - (((2 ^ k : ℕ) : ℝ) - 1) * expansionTail (2 ^ k) rokickiDigit l) ≤ 1 := by
    rw [← hW]
    nlinarith
  have hW₀ : 0 ≤ 1 - (((2 ^ k : ℕ) : ℝ) - 1) * expansionTail (2 ^ k) rokickiDigit l := by
    refine (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ c * 2 ^ (k * L - c))).mp ?_
    rw [← hW]
    linarith
  have hq : q < 2 ^ c := (Nat.le_mul_of_pos_left q (by omega : 0 < 2 ^ k - 1)).trans_lt hc
  have hy := mul_lt_one_div_two_pow hq hW₀ hW₁
  have hcast : (((2 ^ k - 1) * q : ℕ) : ℝ) = (((2 ^ k : ℕ) : ℝ) - 1) * q := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_one]
  rw [hcast, Int.cast_neg, Int.cast_one] at hz
  have hz' : binaryTail rokickiDigit (k * l - v + u) -
      q * (1 - (((2 ^ k : ℕ) : ℝ) - 1) * expansionTail (2 ^ k) rokickiDigit l) =
      ((-(z + q) : ℤ) : ℝ) := by
    rw [Int.cast_neg, Int.cast_add, Int.cast_natCast]
    linear_combination (-1 : ℝ) * hz
  have hz₀ := eq_zero_of_sub_eq_intCast (binaryTail_rokickiDigit_mem_Ioo _)
    (mul_nonneg (Nat.cast_nonneg _) hW₀) (hy.trans_le (one_div_two_pow_le_one _)) hz'
  rw [hz₀, Int.cast_zero, sub_eq_zero] at hz'
  exact eq_zero_of_binaryTail_lt rokickiDigit_le_one (hz' ▸ hy) (by omega : j < k * L - c)

end Transport

section Blocks

/-- **Magnified blocks.** Suppose a constant run of `d` with value `e n` at an index `l` with
`v ≤ k l` forces the value `e (n + 1)` on the `k L - c` digits after `k l - v + u`. Then a constant
interval `[j₀ - D, j₀ + 1 + D)` with value `e 0` and enough padding `D` grows into the constant
blocks `[j₀ k ^ n, (j₀ + 1) k ^ n)` with values `e n`. -/
theorem forall_block_of_transport {d e : ℕ → ℕ} {k v u c D j₀ : ℕ} (hk : 2 ≤ k)
    (hD : u + v + c ≤ (k - 1) * D) (hj₀ : D + v ≤ j₀)
    (H : ∀ n l L, v ≤ k * l → (∀ i < L, d (l + i) = e n) →
      ∀ i, i + c < k * L → d (k * l - v + u + i) = e (n + 1))
    (h₀ : ∀ i < 2 * D + 1, d (j₀ - D + i) = e 0) (n : ℕ) :
    ∀ i < k ^ n, d (j₀ * k ^ n + i) = e n := by
  have hpos (n : ℕ) : 0 < k ^ n := Nat.pow_pos (by omega)
  have key (n : ℕ) : ∀ i < k ^ n + 2 * D, d (j₀ * k ^ n - D + i) = e n := by
    induction n with
    | zero =>
      intro i hi
      simpa using h₀ i (by simp at hi; omega)
    | succ n ih =>
      intro i hi
      set s := j₀ * k ^ n with hs
      have hsj : j₀ ≤ s := Nat.le_mul_of_pos_right _ (hpos n)
      have hl : v ≤ k * (s - D) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      have H' := H n (s - D) (k ^ n + 2 * D) hl ih
      have hks : j₀ * k ^ (n + 1) = k * s := by rw [hs, pow_succ]; ring
      have e₁ : k * (s - D) = k * s - k * D := Nat.mul_sub k s D
      have e₂ : k * (k ^ n + 2 * D) = k ^ (n + 1) + 2 * (k * D) := by ring
      have e₃ : (k - 1) * D = k * D - D := Nat.sub_one_mul k D
      have e₄ : k * (D + v) ≤ k * s := Nat.mul_le_mul_left k (by omega)
      have e₅ : k * (D + v) = k * D + k * v := Nat.mul_add k D v
      have e₆ : v ≤ k * v := Nat.le_mul_of_pos_left v (by omega)
      have e₇ : D ≤ k * D := Nat.le_mul_of_pos_left D (by omega)
      rw [e₁, e₂] at H'
      rw [e₃] at hD
      rw [hks]
      have := H' (k * s - D + i - (k * s - k * D - v + u)) (by omega)
      rwa [show k * s - k * D - v + u + (k * s - D + i - (k * s - k * D - v + u)) =
        k * s - D + i by omega] at this
  intro i hi
  have hDj : D ≤ j₀ * k ^ n := (show D ≤ j₀ by omega).trans (Nat.le_mul_of_pos_right _ (hpos n))
  simpa [show j₀ * k ^ n - D + (i + D) = j₀ * k ^ n + i by omega] using key n (i + D) (by omega)

end Blocks

/-- **Positive sign.** Zero runs of every length and a positive density of the prime digits
exclude every relation `A + 2 ^ u ρ = m 2 ^ v F(2 ^ (-k))` with `m > 0`. -/
theorem positiveDyadicObstruction_of_runs {δ : ℝ} (hδ : 0 < δ)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, (rokickiDigit i : ℝ)) / N) atTop (𝓝 δ))
    (hrun : ∀ L, ∃ n, ∀ i < L, rokickiDigit (n + i) = 0) : positiveDyadicObstruction := by
  intro k v m u hk _ A h
  let D := u + v + m + 1
  have hD : u + v + m ≤ (k - 1) * D := (show u + v + m ≤ D by omega).trans
    (Nat.le_mul_of_pos_left D (by omega))
  obtain ⟨n, hn⟩ := hrun (v + 2 * D + 1)
  have hblock := forall_block_of_transport (d := rokickiDigit) (e := fun _ ↦ 0)
    (j₀ := n + v + D) hk hD (by omega)
    (fun _ l L hl hrun' _ hi ↦ rokickiDigit_eq_zero_of_relation_pos hk Nat.lt_two_pow_self h hl
      hrun' hi)
    (fun i hi ↦ by rw [show n + v + D - D + i = n + (v + i) by omega]; exact hn (v + i) (by omega))
  obtain ⟨N, r, hr, hne⟩ := (eventually_exists_ne_zero_of_tendsto_mean hδ hmean hk
    (show 0 < n + v + D by omega)).exists
  exact hne (hblock N r hr)

/-- **Negative sign.** Zero runs of every length and a positive density of the prime digits
exclude every relation `A - 2 ^ u ρ = m 2 ^ v F(2 ^ (-k))` with `2 ^ k - 1 ∣ m`. -/
theorem negativeDyadicObstruction_of_runs {δ : ℝ} (hδ : 0 < δ)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, (rokickiDigit i : ℝ)) / N) atTop (𝓝 δ))
    (hrun : ∀ L, ∃ n, ∀ i < L, rokickiDigit (n + i) = 0) : negativeDyadicObstruction := by
  intro k v m u hk _ hm A h
  let D := u + v + m + 1
  have hD : u + v + m ≤ (k - 1) * D := (show u + v + m ≤ D by omega).trans
    (Nat.le_mul_of_pos_left D (by omega))
  obtain ⟨n, hn⟩ := hrun (v + 2 * D + 1)
  have step (g l L : ℕ) (hl : v ≤ k * l) (hrun' : ∀ i < L, rokickiDigit (l + i) = g % 2) (i : ℕ)
      (hi : i + m < k * L) : rokickiDigit (k * l - v + u + i) = (g + 1) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one g with hg | hg
    · rw [Nat.succ_mod_two_eq_one_iff.mpr hg]
      exact rokickiDigit_eq_one_of_relation_neg hk Nat.lt_two_pow_self h hl (hg ▸ hrun') hi
    · rw [Nat.succ_mod_two_eq_zero_iff.mpr hg]
      exact rokickiDigit_eq_zero_of_relation_neg hk Nat.lt_two_pow_self hm h hl (hg ▸ hrun') hi
  have hblock := forall_block_of_transport (d := rokickiDigit) (e := fun g ↦ g % 2)
    (j₀ := n + v + D) hk hD (by omega) step
    (fun i hi ↦ by rw [show n + v + D - D + i = n + (v + i) by omega]; exact hn (v + i) (by omega))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_exists_ne_zero_of_tendsto_mean hδ hmean hk
    (show 0 < n + v + D by omega))
  obtain ⟨r, hr, hne⟩ := hN (2 * N) (by omega)
  exact hne (by simpa using hblock (2 * N) r hr)

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.positiveDyadicObstruction_of_runs
#print axioms RokickiConstant.CrossBase.negativeDyadicObstruction_of_runs
