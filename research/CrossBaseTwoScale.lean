/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.CrossBaseGridCoverage

/-! # Two successive base-four scales of a relation with sparse coefficient 341

Write `X n` for the binary tail of the original value after `n` digits and `Y n` for the base-four
tail of the sparse value. Suppose `A + Bρ = 341 · 2 ^ v · F(1/4)` with `B ≠ 0`.

A constant prime-digit run at a binary index `i` with `i + 3v` divisible by four makes `341 Y l`
approach a positive integer `a` from below, where `i + v = 2l`. Since `4 ^ 5 = 3 · 341 + 1` and
every tail lies in `[0, 1/3]`, each block of five sparse digits after `l` reads `3a` in base four,
and the same integer `a` recurs after the block with error multiplied by `4 ^ 5`. The digits are
zero or one, so the binary reading `c` of the block is fixed with `0 < c < 31`, and `31 X l`
lies within `31 · 2 ^ (-5K)` of `c` after `K` blocks.

The second scale `l + v = 2h` puts `10571 Y h` within `|B| · 31 · 2 ^ (-5K)` of an integer `H`
congruent to `Bc` modulo 31, approached from either side. Ten lifted residues then lie in the
permitted third of the grid of denominator `10571 = 341 · 31`, so the finite certificate
`dvd_of_liftedOrbit_341` gives `31 ∣ H`, hence `31 ∣ B`.

The integer `a` is congruent to `A · 2 ^ i` modulo `B` and `341`, hence modulo 31. Since `3a` has
five base-four digits from `{0, 1}` and is divisible by three, exactly three of them are ones.
Halving modulo 31 rotates five-bit words, so `3A` modulo 31 has exactly three ones as well.
-/

open Real

namespace RokickiConstant.CrossBase

/-- The binary reading of the base-four numeral of a natural number below `4 ^ 5`. -/
private def binaryOfBaseFour (n : ℕ) : ℕ :=
  16 * (n / 256 % 4) + 8 * (n / 64 % 4) + 4 * (n / 16 % 4) + 2 * (n / 4 % 4) + n % 4

private theorem rokickiDigit_lt_four (n : ℕ) : rokickiDigit n < 4 :=
  (rokickiDigit_le_one n).trans_lt (by norm_num)

/-- Five base-four digits of the sparse tail. -/
private theorem expansionTail_four_add_five (l : ℕ) :
    (1024 : ℝ) * expansionTail 4 rokickiDigit l =
      ((256 * rokickiDigit l + 64 * rokickiDigit (l + 1) + 16 * rokickiDigit (l + 2) +
        4 * rokickiDigit (l + 3) + rokickiDigit (l + 4) : ℕ) : ℝ) +
        expansionTail 4 rokickiDigit (l + 5) := by
  have h (n : ℕ) := expansionTail_succ (b := 4) (by norm_num) rokickiDigit_lt_four n
  have h₀ : expansionTail 4 rokickiDigit (l + 1) = _ := h l
  have h₁ : expansionTail 4 rokickiDigit (l + 2) = _ := h (l + 1)
  have h₂ : expansionTail 4 rokickiDigit (l + 3) = _ := h (l + 2)
  have h₃ : expansionTail 4 rokickiDigit (l + 4) = _ := h (l + 3)
  have h₄ : expansionTail 4 rokickiDigit (l + 5) = _ := h (l + 4)
  push_cast at h₀ h₁ h₂ h₃ h₄ ⊢
  linear_combination -(h₄ + 4 * h₃ + 16 * h₂ + 64 * h₁ + 256 * h₀)

/-- The same five digits read in binary. -/
private theorem binaryTail_add_five (l : ℕ) :
    (32 : ℝ) * binaryTail rokickiDigit l =
      ((16 * rokickiDigit l + 8 * rokickiDigit (l + 1) + 4 * rokickiDigit (l + 2) +
        2 * rokickiDigit (l + 3) + rokickiDigit (l + 4) : ℕ) : ℝ) +
        binaryTail rokickiDigit (l + 5) := by
  have h (n : ℕ) := binaryTail_succ rokickiDigit_le_one n
  have h₀ : binaryTail rokickiDigit (l + 1) = _ := h l
  have h₁ : binaryTail rokickiDigit (l + 2) = _ := h (l + 1)
  have h₂ : binaryTail rokickiDigit (l + 3) = _ := h (l + 2)
  have h₃ : binaryTail rokickiDigit (l + 4) = _ := h (l + 3)
  have h₄ : binaryTail rokickiDigit (l + 5) = _ := h (l + 4)
  push_cast at h₀ h₁ h₂ h₃ h₄ ⊢
  linear_combination -(h₄ + 2 * h₃ + 4 * h₂ + 8 * h₁ + 16 * h₀)

/-- Five digits from `{0, 1}` whose positive base-four value is divisible by three: the binary
reading is a numerator strictly between 0 and 31, and the base-four value is a three-ones
residue modulo 31. -/
private theorem baseFour_block (d₀ d₁ d₂ d₃ d₄ : Fin 2)
    (h : (256 * d₀.val + 64 * d₁.val + 16 * d₂.val + 4 * d₃.val + d₄.val) % 3 = 0)
    (h₀ : 0 < 256 * d₀.val + 64 * d₁.val + 16 * d₂.val + 4 * d₃.val + d₄.val) :
    binaryOfBaseFour (256 * d₀.val + 64 * d₁.val + 16 * d₂.val + 4 * d₃.val + d₄.val) =
        16 * d₀.val + 8 * d₁.val + 4 * d₂.val + 2 * d₃.val + d₄.val ∧
      0 < 16 * d₀.val + 8 * d₁.val + 4 * d₂.val + 2 * d₃.val + d₄.val ∧
      16 * d₀.val + 8 * d₁.val + 4 * d₂.val + 2 * d₃.val + d₄.val < 31 ∧
      ((256 * d₀.val + 64 * d₁.val + 16 * d₂.val + 4 * d₃.val + d₄.val : ℕ) : ℤ) % 31 ∈
        threeOnesResidues := by
  revert d₀ d₁ d₂ d₃ d₄
  decide

/-- One block of five sparse digits: the integer `a` recurs with the error multiplied by `4 ^ 5`,
and the binary reading of the block is the fixed numerator `binaryOfBaseFour (3 * a)`. -/
private theorem block {l a : ℕ} {e : ℝ} (ha : 0 < a)
    (he : (a : ℝ) - 341 * expansionTail 4 rokickiDigit l = e) (he₀ : 0 < e) (he₁ : 1024 * e < 1) :
    (a : ℝ) - 341 * expansionTail 4 rokickiDigit (l + 5) = 1024 * e ∧
      (32 : ℝ) * binaryTail rokickiDigit l =
        binaryOfBaseFour (3 * a) + binaryTail rokickiDigit (l + 5) ∧
      0 < binaryOfBaseFour (3 * a) ∧ binaryOfBaseFour (3 * a) < 31 ∧
      (3 * a : ℤ) % 31 ∈ threeOnesResidues := by
  have hY := expansionTail_four_add_five l
  have hX := binaryTail_add_five l
  set P := 256 * rokickiDigit l + 64 * rokickiDigit (l + 1) + 16 * rokickiDigit (l + 2) +
    4 * rokickiDigit (l + 3) + rokickiDigit (l + 4) with hP
  have hd := rokickiDigit_le_one
  have hd₀ := hd l
  have hd₁ := hd (l + 1)
  have hd₂ := hd (l + 2)
  have hd₃ := hd (l + 3)
  have hd₄ := hd (l + 4)
  have hy₀ := expansionTail_rokickiDigit_mem_Icc (b := 4) (by norm_num) l
  have hy₅ := expansionTail_rokickiDigit_mem_Icc (b := 4) (by norm_num) (l + 5)
  norm_num at hy₀ hy₅
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hPa : P = 3 * a := by
    have hlt : (P : ℝ) < 3 * a + 1 := by linarith
    have hgt : (3 * a : ℝ) < P + 1 := by linarith
    have hlt' : P < 3 * a + 1 := by exact_mod_cast hlt
    have hgt' : 3 * a < P + 1 := by exact_mod_cast hgt
    omega
  obtain ⟨hc, hc₀, hc₁, hm⟩ := baseFour_block ⟨_, Nat.lt_succ_of_le hd₀⟩
    ⟨_, Nat.lt_succ_of_le hd₁⟩ ⟨_, Nat.lt_succ_of_le hd₂⟩ ⟨_, Nat.lt_succ_of_le hd₃⟩
    ⟨_, Nat.lt_succ_of_le hd₄⟩ (by simp only; omega) (by simp only; omega)
  simp only [← hP, hPa] at hc hc₀ hc₁ hm
  refine ⟨?_, ?_, by omega, by omega, by exact_mod_cast hm⟩
  · have hPa' : (P : ℝ) = 3 * a := by exact_mod_cast hPa
    linarith
  · rw [hc, hX]

/-- After `K + 1` blocks of five sparse digits, `31 X l` lies within `31 / 32 ^ (K + 1)` of the
binary numerator of the block. -/
private theorem blocks {a : ℕ} (ha : 0 < a) (K : ℕ) : ∀ {l : ℕ} {e : ℝ},
    (a : ℝ) - 341 * expansionTail 4 rokickiDigit l = e → 0 < e → 1024 ^ (K + 1) * e < 1 →
      |31 * binaryTail rokickiDigit l - binaryOfBaseFour (3 * a)| * 32 ^ (K + 1) ≤ 31 := by
  induction K with
  | zero =>
    intro l e he he₀ he₁
    obtain ⟨-, hX, -, hc, -⟩ := block ha he he₀ (by simpa using he₁)
    have hx := binaryTail_mem_Icc rokickiDigit_le_one (l + 5)
    have hc' : (binaryOfBaseFour (3 * a) : ℝ) ≤ 31 := by exact_mod_cast hc.le
    have hc₀ : (0 : ℝ) ≤ binaryOfBaseFour (3 * a) := Nat.cast_nonneg _
    have key : (31 * binaryTail rokickiDigit l - binaryOfBaseFour (3 * a)) * 32 =
        31 * binaryTail rokickiDigit (l + 5) - binaryOfBaseFour (3 * a) := by linarith
    rw [zero_add, pow_one, ← abs_of_pos (by norm_num : (0 : ℝ) < 32), ← abs_mul, key,
      abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | succ K ih =>
    intro l e he he₀ he₁
    have hp : (1 : ℝ) ≤ 1024 ^ (K + 1) := one_le_pow₀ (by norm_num)
    have he₂ : (1024 : ℝ) ^ (K + 1 + 1) * e = 1024 ^ (K + 1) * (1024 * e) := by ring
    have h₁ : 1024 * e < 1 := by nlinarith
    obtain ⟨he', hX, -⟩ := block ha he he₀ h₁
    have hih := ih he' (by positivity) (he₂ ▸ he₁)
    have key : (31 * binaryTail rokickiDigit l - binaryOfBaseFour (3 * a)) * 32 =
        31 * binaryTail rokickiDigit (l + 5) - binaryOfBaseFour (3 * a) := by linarith
    calc |31 * binaryTail rokickiDigit l - binaryOfBaseFour (3 * a)| * 32 ^ (K + 1 + 1)
        = |(31 * binaryTail rokickiDigit l - binaryOfBaseFour (3 * a)) * 32| * 32 ^ (K + 1) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32), pow_succ _ (K + 1)]; ring
      _ ≤ 31 := by rw [key]; exact hih

/-- One lifted residue on the grid of denominator `10571`, for a sparse tail on either side of
the grid point within `1 / (3 · 4 ^ 9)`. -/
private theorem lifted_residue {h j : ℕ} {H : ℤ} (hj : j < 10)
    (hH : |10571 * expansionTail 4 rokickiDigit h - H| * (3 * 4 ^ 9) < 1) :
    ∃ R P : ℕ, (4 : ℤ) ^ j * H = R + 10571 * P ∧ R * 3 ≤ 10571 := by
  obtain ⟨P, hP⟩ := exists_pow_mul_expansionTail_eq_add (b := 4) (by norm_num) h j
  have hy := expansionTail_rokickiDigit_mem_Icc (b := 4) (by norm_num) (h + j)
  norm_num at hy hP
  let R : ℤ := 4 ^ j * H - 10571 * P
  have hR : (R : ℝ) = 10571 * expansionTail 4 rokickiDigit (h + j) -
      4 ^ j * (10571 * expansionTail 4 rokickiDigit h - H) := by
    push_cast [R]
    linear_combination (10571 : ℝ) * hP
  have hpow : (4 : ℝ) ^ j ≤ 4 ^ 9 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : |(4 : ℝ) ^ j * (10571 * expansionTail 4 rokickiDigit h - H)| * 3 < 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_right hpow
      (abs_nonneg (10571 * expansionTail 4 rokickiDigit h - H))
    nlinarith
  have hb := abs_lt.mp (show |(4 : ℝ) ^ j * (10571 * expansionTail 4 rokickiDigit h - H)| < 1 / 3
    by linarith)
  have hR₀ : (-1 : ℝ) < 3 * R := by linarith
  have hR₁ : (3 * R : ℝ) < 10572 := by linarith
  have hR₀' : (-1 : ℤ) < 3 * R := by exact_mod_cast hR₀
  have hR₁' : 3 * R < (10572 : ℤ) := by exact_mod_cast hR₁
  refine ⟨R.toNat, P, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (by omega)]
    ring
  · omega

/-- On the lifted grid of denominator `10571`, a sparse tail within `1 / (3 · 4 ^ 9)` of a
grid point on either side has a numerator divisible by 31. -/
private theorem dvd_of_abs_sub_lt {h : ℕ} {H : ℤ}
    (hH : |10571 * expansionTail 4 rokickiDigit h - H| * (3 * 4 ^ 9) < 1) : 31 ∣ H := by
  obtain ⟨R₀, P₀, h₀, hR₀⟩ := lifted_residue (j := 0) (by norm_num) hH
  rw [pow_zero, one_mul] at h₀
  have hH₀ : 0 ≤ H := by rw [h₀]; positivity
  have hy := expansionTail_rokickiDigit_mem_Icc (b := 4) (by norm_num) h
  norm_num at hy
  have hb := (abs_lt.mp (show |10571 * expansionTail 4 rokickiDigit h - H| < 1 by
    nlinarith [abs_nonneg (10571 * expansionTail 4 rokickiDigit h - H)])).1
  have hH₁ : (H : ℝ) < 3525 := by linarith
  have hH₁' : H < 3525 := by exact_mod_cast hH₁
  have hlt : H.toNat < 10571 := by omega
  have horb : ∀ j < 10, (4 ^ j * H.toNat % 10571) * 3 ≤ 10571 := by
    intro j hj
    obtain ⟨R, P, hRP, hR⟩ := lifted_residue hj hH
    have hnat : 4 ^ j * H.toNat = R + 10571 * P := by
      exact_mod_cast (show ((4 ^ j * H.toNat : ℕ) : ℤ) = R + 10571 * P by
        push_cast; rw [Int.toNat_of_nonneg hH₀, hRP])
    rw [hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hR
  have hd := dvd_of_liftedOrbit_341 hlt horb
  rw [← Int.toNat_of_nonneg hH₀]
  exact_mod_cast hd

/-- The common core of both obstructions: an aligned first-scale numerator `a` with its
congruence to the intercept, the block residue of `3 * a` and divisibility of `B`. -/
private theorem core (h₀ : ConsecutivePrimesRuns 4 1) (h₁ : ConsecutivePrimesRuns 4 3)
    {v : ℕ} {A B : ℤ} (hB : B ≠ 0) (hrel : relation 2 v 341 A B) :
    31 ∣ B ∧ ∃ i a : ℕ, (∃ N P : ℕ, (a : ℤ) = B * N + A * 2 ^ i - 341 * P) ∧
      (3 * a : ℤ) % 31 ∈ threeOnesResidues := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (93 * 4 ^ 9 * |(B : ℝ)|) (by norm_num : (1 : ℝ) < 32)
  have hε : (0 : ℝ) < 1 / 1024 ^ (K + 1) := by positivity
  obtain ⟨i, l, a, hil, ⟨t, ht⟩, ha, hcong, he⟩ :=
    exists_nat_sub_mul_expansionTail_mem_Ioo (k := 2) le_rfl hB hrel h₀ h₁ hε
      (M := 4) (w := 3 * v) (by norm_num) fun i ⟨t, ht⟩ ↦ ⟨2 * t - v, by omega⟩
  rw [show (2 : ℕ) ^ 2 = 4 from rfl] at he
  push_cast at he hcong
  have hlh : l + v = 2 * t := by omega
  set e := (a : ℝ) - 341 * expansionTail 4 rokickiDigit l with he_def
  have he₁ : (1024 : ℝ) ^ (K + 1) * e < 1 := by
    have := he.2
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hp : (1 : ℝ) ≤ 1024 ^ K := one_le_pow₀ (by norm_num)
  have h1024 : 1024 * e < 1 := by
    have : (1024 : ℝ) ^ (K + 1) = 1024 ^ K * 1024 := pow_succ _ _
    nlinarith [he.1]
  obtain ⟨-, -, hc₀, hc, hres⟩ := block ha rfl he.1 h1024
  have hbl := blocks ha K rfl he.1 he₁
  obtain ⟨N, P, hNP⟩ := exists_mul_binaryTail_sub_mul_expansionTail_eq (k := 2) le_rfl hlh hrel
  rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hNP
  push_cast at hNP
  set c := binaryOfBaseFour (3 * a)
  set u := |31 * binaryTail rokickiDigit l - c|
  let z : ℤ := 341 * P - B * N - A * 2 ^ l
  let H : ℤ := B * c - 31 * z
  have hdiff : 10571 * expansionTail 4 rokickiDigit t - H =
      B * (31 * binaryTail rokickiDigit l - c) := by
    push_cast [H, z]
    linear_combination (-31 : ℝ) * hNP
  have hH : |10571 * expansionTail 4 rokickiDigit t - H| * (3 * 4 ^ 9) < 1 := by
    rw [hdiff, abs_mul]
    have hu : 0 ≤ u := abs_nonneg _
    have hB' : 0 ≤ |(B : ℝ)| := abs_nonneg _
    have h32 : (32 : ℝ) ^ (K + 1) = 32 ^ K * 32 := pow_succ _ _
    have hpos : (0 : ℝ) < 32 ^ K := by positivity
    have hm := mul_le_mul_of_nonneg_left hbl (by positivity : 0 ≤ |(B : ℝ)| * (3 * 4 ^ 9))
    by_contra hge
    replace hge := not_lt.mp hge
    have := mul_le_mul_of_nonneg_right hge (by positivity : (0 : ℝ) ≤ 32 ^ (K + 1))
    nlinarith
  have hdvd := dvd_of_abs_sub_lt hH
  have hBc : (31 : ℤ) ∣ B * c := by
    have : B * c = H + 31 * z := by ring
    rw [this]
    exact dvd_add hdvd (dvd_mul_right _ _)
  have hp31 : Prime (31 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  refine ⟨(hp31.dvd_or_dvd hBc).resolve_right fun hcd ↦ ?_, i, a, hcong, hres⟩
  have := Nat.le_of_dvd hc₀ (Int.natCast_dvd_natCast.mp hcd)
  omega

/-- The base-four relation with sparse coefficient 341 forces 31 to divide the binary
coefficient, given both constant prime-residue runs. -/
theorem coefficient341Obstruction_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : coefficient341Obstruction :=
  fun _ _ _ hB hrel ↦ (core h₀ h₁ hB hrel).1

private theorem threeOnesResidues_mul_sixteen (x : ℤ) (hx : x ∈ threeOnesResidues) :
    x * 16 % 31 ∈ threeOnesResidues := by
  revert x
  decide

/-- Halving modulo 31 rotates five-bit words, preserving three-ones residues. -/
private theorem emod_mul_sixteen_pow_mem {x : ℤ} (hx : x % 31 ∈ threeOnesResidues) (n : ℕ) :
    x * 16 ^ n % 31 ∈ threeOnesResidues := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have e : x * 16 ^ n % 31 * 16 % 31 = x * 16 ^ (n + 1) % 31 := by
      rw [pow_succ, ← mul_assoc]
      exact (Int.mod_modEq _ _).mul_right 16
    rw [← e]
    exact threeOnesResidues_mul_sixteen _ ih

/-- With sparse coefficient 341, three times the integer intercept is a three-ones residue
modulo 31, given both constant prime-residue runs. -/
theorem coefficient341InterceptObstruction_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : coefficient341InterceptObstruction := by
  intro v A B hB hrel
  obtain ⟨⟨B', rfl⟩, i, a, ⟨N, P, ha⟩, hres⟩ := core h₀ h₁ hB hrel
  have hmod : 3 * A ≡ 3 * a * 16 ^ i [ZMOD 31] := by
    have h32 : (32 : ℤ) ^ i ≡ 1 ^ i [ZMOD 31] := Int.ModEq.pow i (by decide)
    rw [one_pow] at h32
    have hs : (3 * a : ℤ) * 16 ^ i ≡ 3 * A * 32 ^ i [ZMOD 31] := by
      rw [ha, Int.modEq_iff_dvd]
      exact ⟨(33 * P - 3 * B' * N) * 16 ^ i, by
        rw [show (32 : ℤ) ^ i = 2 ^ i * 16 ^ i by rw [← mul_pow]; norm_num]; ring⟩
    have h := hs.trans (h32.mul_left (3 * A))
    rw [mul_one] at h
    exact h.symm
  rw [show 3 * A % 31 = _ from hmod]
  exact emod_mul_sixteen_pow_mem hres i

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.coefficient341Obstruction_of_runs

#print axioms RokickiConstant.CrossBase.coefficient341InterceptObstruction_of_runs
