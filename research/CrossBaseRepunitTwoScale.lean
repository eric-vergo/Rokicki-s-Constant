/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.CrossBaseGridCoverageTargets

/-! # Two successive sparse scales for the repunit coefficients

Let `b = 2 ^ k`, let `L > b - 1` be prime, `m = (b ^ L - 1) / (b - 1)` and `D = 2 ^ L - 1`.
Suppose `A + Bρ = m · 2 ^ v · F(1/b)` with `B ≠ 0`. Write `X n` for the binary tail of `ρ` and
`Y n` for the base-`b` tail of the sparse value.

* A constant prime-digit run at a binary index `i` with `k ^ 2 ∣ i + (k + 1) v` puts `m Y l`
  just below a positive integer `a`, where `i + v = k l`.
* Since `b ^ L = 1 + (b - 1) m` and every tail lies in `[0, 1 / (b - 1)]`, the next `L` sparse
  digits read `(b - 1) a` in base `b`, and `a` recurs after them with error multiplied by `b ^ L`.
  The base-`b` numeral determines its digits, so every block repeats one word of zeros and ones.
  Its binary reading `c` satisfies `0 < c < D`, and `|D X l - c| ≤ D · 2 ^ (-L K)` after `K`
  blocks.
* At the second scale `l + v = k h`, `m D Y h` lies near an integer `H ≡ B c` modulo `D`, on
  either side. The first `L D` lifted residues of `H` modulo `m D` are then at most
  `m D / (b - 1)`. Since `D ∣ m`, multiplication by `b ^ L` adds `(b - 1) m H` modulo `m D`, so
  unless `D ∣ H` some residue at a multiple of `L` lands above `m D / (b - 1)`.
* Hence `D ∣ B c`, and as `0 < c < D` the coefficient `B` shares a prime factor with `D`.
-/

open Finset Real

namespace RokickiConstant.CrossBase

/-! ## Digit blocks -/

/-- The base-`b` numeral formed by the first `j` values of `f`, most significant first. -/
private def blockValue (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => b * blockValue b f j + f j

private theorem blockValue_congr {b j : ℕ} {f g : ℕ → ℕ} (h : ∀ t < j, f t = g t) :
    blockValue b f j = blockValue b g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [blockValue]
    rw [ih fun t ht ↦ h t (by omega), h j (by omega)]

/-- A base-`b` numeral of fixed length determines its digits. -/
private theorem eq_of_blockValue_eq {b j : ℕ} {f g : ℕ → ℕ} (hf : ∀ t, f t < b)
    (hg : ∀ t, g t < b) (h : blockValue b f j = blockValue b g j) : ∀ t < j, f t = g t := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    simp only [blockValue] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
    have h₁ : f j = g j := by
      have := congrArg (· % b) h
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hf j), Nat.mod_eq_of_lt (hg j)] using this
    have h₂ : blockValue b f j = blockValue b g j := by
      rw [h₁] at h
      exact Nat.eq_of_mul_eq_mul_left hb (by omega)
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact ih h₂ t ht
    · exact h₁

private theorem blockValue_zero (b j : ℕ) : blockValue b (fun _ ↦ 0) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [blockValue, ih]

/-- The all-ones numeral is the repunit. -/
private theorem blockValue_one_mul (b j : ℕ) :
    (blockValue b (fun _ ↦ 1) j : ℤ) * (b - 1) = (b : ℤ) ^ j - 1 := by
  induction j with
  | zero => simp [blockValue]
  | succ j ih =>
    simp only [blockValue]
    push_cast
    linear_combination (b : ℤ) * ih

/-- The all-ones numeral is congruent to its length modulo `b - 1`. -/
private theorem blockValue_one_modEq {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    blockValue b (fun _ ↦ 1) j ≡ j [MOD b - 1] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [blockValue]
    have hb' : b ≡ 1 [MOD b - 1] := ((Nat.modEq_iff_dvd' hb).mpr dvd_rfl).symm
    simpa using (hb'.mul ih).add_right 1

private theorem pow_mul_expansionTail_eq {b : ℕ} (hb : 2 ≤ b) (l j : ℕ) :
    (b : ℝ) ^ j * expansionTail b rokickiDigit l =
      blockValue b (fun t ↦ rokickiDigit (l + t)) j + expansionTail b rokickiDigit (l + j) := by
  induction j with
  | zero => simp [blockValue]
  | succ j ih =>
    have hs := expansionTail_succ hb (fun n ↦ (rokickiDigit_le_one n).trans_lt (by omega)) (l + j)
    rw [show l + (j + 1) = l + j + 1 by omega, hs, blockValue, pow_succ]
    push_cast
    linear_combination (b : ℝ) * ih

private theorem pow_mul_binaryTail_eq (l j : ℕ) :
    (2 : ℝ) ^ j * binaryTail rokickiDigit l =
      blockValue 2 (fun t ↦ rokickiDigit (l + t)) j + binaryTail rokickiDigit (l + j) := by
  induction j with
  | zero => simp [blockValue]
  | succ j ih =>
    have hs := binaryTail_succ rokickiDigit_le_one (l + j)
    rw [show l + (j + 1) = l + j + 1 by omega, hs, blockValue, pow_succ]
    push_cast
    linear_combination (2 : ℝ) * ih

/-! ## The first scale -/

/-- One block of `L` sparse digits: the numeral is `(b - 1) a` and the integer `a` recurs with the
error multiplied by `b ^ L`. -/
private theorem block {b L m a l : ℕ} {e : ℝ} (hb : 3 ≤ b) (hm₂ : 2 ≤ m)
    (hm : (m : ℝ) * (b - 1) = (b : ℝ) ^ L - 1) (ha : 0 < a)
    (he : (a : ℝ) - m * expansionTail b rokickiDigit l = e) (he₀ : 0 < e)
    (he₁ : (b : ℝ) ^ L * e < 1) :
    (a : ℝ) - m * expansionTail b rokickiDigit (l + L) = (b : ℝ) ^ L * e ∧
      blockValue b (fun t ↦ rokickiDigit (l + t)) L = (b - 1) * a := by
  have hY := pow_mul_expansionTail_eq (by omega : 2 ≤ b) l L
  set P := blockValue b (fun t ↦ rokickiDigit (l + t)) L
  set y := expansionTail b rokickiDigit l
  set y' := expansionTail b rokickiDigit (l + L)
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hy := expansionTail_rokickiDigit_mem_Icc (by omega : 2 ≤ b) l
  have hy' := expansionTail_rokickiDigit_mem_Icc (by omega : 2 ≤ b) (l + L)
  have hb₁ : (0 : ℝ) < b - 1 := by linarith
  have hyb : ((b : ℝ) - 1) * y ≤ 1 := by
    have := hy.2; rw [le_div_iff₀ hb₁] at this; linarith
  have hyb' : ((b : ℝ) - 1) * y' ≤ 1 := by
    have := hy'.2; rw [le_div_iff₀ hb₁] at this; linarith
  have hm₀' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmy₀ : 0 ≤ m * y' := mul_nonneg hm₀' hy'.1
  have hmy : 2 * (m * y) ≤ m := by
    have h₁ := mul_le_mul_of_nonneg_left hyb hm₀'
    have h₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ b - 1 by linarith)
      (mul_nonneg hm₀' hy.1)
    nlinarith
  have hmy' : 2 * (m * y') ≤ m := by
    have h₁ := mul_le_mul_of_nonneg_left hyb' hm₀'
    have h₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ b - 1 by linarith) hmy₀
    nlinarith
  have hbe : 0 < (b : ℝ) ^ L * e := by positivity
  have key : (m : ℝ) * (P - (b - 1) * a) = a - (b : ℝ) ^ L * e - m * y' := by
    linear_combination (-(m : ℝ)) * hY + (-(b : ℝ) ^ L) * he + (-(a : ℝ)) * hm
  have hbL1 : (1 : ℝ) ≤ (b : ℝ) ^ L := one_le_pow₀ (by linarith)
  have hee : e ≤ (b : ℝ) ^ L * e := by nlinarith
  have hlt : (m : ℝ) * (P - (b - 1) * a) < m * 1 := by rw [key]; linarith
  have hgt : (m : ℝ) * (-1) < m * (P - (b - 1) * a) := by rw [key]; linarith
  have hm₀ : (0 : ℝ) < m := by linarith
  have h₁ := lt_of_mul_lt_mul_left hlt hm₀.le
  have h₂ := lt_of_mul_lt_mul_left hgt hm₀.le
  have hcast : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hP : P = (b - 1) * a := by
    have h₁' : (P : ℝ) < ((b - 1) * a + 1 : ℕ) := by push_cast [hcast]; linarith
    have h₂' : (((b - 1) * a : ℕ) : ℝ) < P + 1 := by push_cast [hcast]; linarith
    have := Nat.cast_lt.mp h₁'
    have := Nat.cast_lt.mp (by exact_mod_cast h₂' : ((((b - 1) * a : ℕ)) : ℝ) < ((P + 1 : ℕ) : ℝ))
    omega
  refine ⟨?_, hP⟩
  have hP' : (P : ℝ) = (b - 1) * a := by rw [hP]; push_cast [hcast]; ring
  rw [hP', sub_self, mul_zero] at key
  linarith

/-- After `K + 1` blocks the binary tail is within `D / (2 ^ L) ^ (K + 1)` of the periodic value
`c / D`, where `D = 2 ^ L - 1` and `c` is the binary reading of the block. -/
private theorem blocks {b L m a c : ℕ} (hb : 3 ≤ b) (hm₂ : 2 ≤ m)
    (hm : (m : ℝ) * (b - 1) = (b : ℝ) ^ L - 1) (ha : 0 < a) (hc : (c : ℝ) ≤ 2 ^ L - 1)
    (K : ℕ) : ∀ {l : ℕ} {e : ℝ}, (a : ℝ) - m * expansionTail b rokickiDigit l = e → 0 < e →
      ((b : ℝ) ^ L) ^ (K + 1) * e < 1 → blockValue 2 (fun t ↦ rokickiDigit (l + t)) L = c →
      |(2 ^ L - 1) * binaryTail rokickiDigit l - c| * ((2 : ℝ) ^ L) ^ (K + 1) ≤ 2 ^ L - 1 := by
  have hstep {l : ℕ} (hl : blockValue 2 (fun t ↦ rokickiDigit (l + t)) L = c) :
      ((2 ^ L - 1) * binaryTail rokickiDigit l - c) * 2 ^ L =
        (2 ^ L - 1) * binaryTail rokickiDigit (l + L) - c := by
    have hX := pow_mul_binaryTail_eq l L
    rw [hl] at hX
    linear_combination (2 ^ L - 1 : ℝ) * hX
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  induction K with
  | zero =>
    intro l e _ _ _ hl
    have hx := binaryTail_mem_Icc rokickiDigit_le_one (l + L)
    have hc₀ : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have key := hstep hl
    calc |(2 ^ L - 1) * binaryTail rokickiDigit l - c| * ((2 : ℝ) ^ L) ^ (0 + 1)
        = |((2 ^ L - 1) * binaryTail rokickiDigit l - c) * 2 ^ L| := by
          rw [abs_mul, abs_of_pos h2]; ring
      _ ≤ 2 ^ L - 1 := by
          rw [key, abs_le]
          constructor <;> nlinarith [hx.1, hx.2]
  | succ K ih =>
    intro l e he he₀ he₁ hl
    have hbL : (1 : ℝ) ≤ (b : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have hp : (1 : ℝ) ≤ ((b : ℝ) ^ L) ^ K := one_le_pow₀ hbL
    have hbe : (0 : ℝ) < (b : ℝ) ^ L * e := by positivity
    have hsplit : ((b : ℝ) ^ L) ^ (K + 1 + 1) * e = ((b : ℝ) ^ L) ^ K * ((b : ℝ) ^ L *
        ((b : ℝ) ^ L * e)) := by ring
    have h₂ : (b : ℝ) ^ L * ((b : ℝ) ^ L * e) < 1 := by
      rw [hsplit] at he₁; nlinarith [mul_pos hbe (by linarith : (0 : ℝ) < (b : ℝ) ^ L)]
    have h₁ : (b : ℝ) ^ L * e < 1 := by nlinarith
    obtain ⟨he', hP⟩ := block hb hm₂ hm ha he he₀ h₁
    obtain ⟨-, hP'⟩ := block hb hm₂ hm ha he' hbe h₂
    have hdig := eq_of_blockValue_eq (f := fun t ↦ rokickiDigit (l + L + t))
      (g := fun t ↦ rokickiDigit (l + t))
      (fun t ↦ (rokickiDigit_le_one _).trans_lt (by omega))
      (fun t ↦ (rokickiDigit_le_one _).trans_lt (by omega)) (hP'.trans hP.symm)
    have hl' : blockValue 2 (fun t ↦ rokickiDigit (l + L + t)) L = c :=
      (blockValue_congr hdig).trans hl
    have hih := ih he' hbe (by rw [show ((b : ℝ) ^ L) ^ (K + 1) * ((b : ℝ) ^ L * e) =
      ((b : ℝ) ^ L) ^ (K + 1 + 1) * e by ring]; exact he₁) hl'
    calc |(2 ^ L - 1) * binaryTail rokickiDigit l - c| * ((2 : ℝ) ^ L) ^ (K + 1 + 1)
        = |((2 ^ L - 1) * binaryTail rokickiDigit l - c) * 2 ^ L| *
            ((2 : ℝ) ^ L) ^ (K + 1) := by
          rw [abs_mul, abs_of_pos h2, pow_succ _ (K + 1)]; ring
      _ ≤ 2 ^ L - 1 := by rw [hstep hl]; exact hih

/-! ## The second scale -/

/-- One lifted residue for a sparse tail within `1 / ((b - 1) b ^ J)` of a grid point of
denominator `Q`, on either side. -/
private theorem lifted_residue {b Q h j J : ℕ} {H : ℤ} (hb : 3 ≤ b) (hj : j ≤ J)
    (hH : |(Q : ℝ) * expansionTail b rokickiDigit h - H| * ((b - 1) * (b : ℝ) ^ J) < 1) :
    ∃ R P : ℕ, (b : ℤ) ^ j * H = R + Q * P ∧ R * (b - 1) ≤ Q := by
  obtain ⟨P, hP⟩ := exists_pow_mul_expansionTail_eq_add (by omega : 2 ≤ b) h j
  have hy := expansionTail_rokickiDigit_mem_Icc (by omega : 2 ≤ b) (h + j)
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (0 : ℝ) < b - 1 := by linarith
  have hyb : ((b : ℝ) - 1) * expansionTail b rokickiDigit (h + j) ≤ 1 := by
    have := hy.2; rw [le_div_iff₀ hb₁] at this; linarith
  let R : ℤ := b ^ j * H - Q * P
  set E := (Q : ℝ) * expansionTail b rokickiDigit h - H
  have hR : (R : ℝ) = Q * expansionTail b rokickiDigit (h + j) - (b : ℝ) ^ j * E := by
    push_cast [R, E]
    linear_combination (Q : ℝ) * hP
  have hpow : (b : ℝ) ^ j ≤ (b : ℝ) ^ J := pow_le_pow_right₀ (by linarith) hj
  have hsmall : |(b : ℝ) ^ j * E| * (b - 1) < 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg E) hb₁.le)
    nlinarith
  have hE := abs_lt.mp (show |(b : ℝ) ^ j * E| < 1 by nlinarith [abs_nonneg ((b : ℝ) ^ j * E)])
  have hQy : (0 : ℝ) ≤ Q * expansionTail b rokickiDigit (h + j) :=
    mul_nonneg (Nat.cast_nonneg _) hy.1
  have hR₀ : (-1 : ℝ) < R := by linarith
  have hR₁ : (R : ℝ) * (b - 1) < Q + 1 := by
    have : (b : ℝ) ^ j * E * (b - 1) > -1 := by
      have := neg_abs_le ((b : ℝ) ^ j * E)
      nlinarith
    have hQ' : ((b : ℝ) - 1) * (Q * expansionTail b rokickiDigit (h + j)) ≤ Q := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Q]
    rw [hR]
    nlinarith
  have hR₀' : (-1 : ℤ) < R := by exact_mod_cast hR₀
  have hR₁' : R * ((b - 1 : ℕ) : ℤ) < Q + 1 := by
    have : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub (by omega)]; simp
    exact_mod_cast (show (R : ℝ) * ((b - 1 : ℕ) : ℝ) < Q + 1 by rw [this]; exact hR₁)
  refine ⟨R.toNat, P, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (by omega)]
    ring
  · have h₀ : (0 : ℤ) ≤ R := by omega
    have : ((R.toNat * (b - 1) : ℕ) : ℤ) < Q + 1 := by
      push_cast [Int.toNat_of_nonneg h₀]
      exact hR₁'
    omega

/-- Repeated multiplication by `b ^ L = 1 + (b - 1) m` adds multiples of `(b - 1) m` modulo
`m D` when `D ∣ m`. -/
private theorem pow_modEq {β m D : ℤ} (hD : D ∣ m) (t : ℕ) :
    (1 + β * m) ^ t ≡ 1 + t * β * m [ZMOD m * D] := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨r, rfl⟩ := hD
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(t * β * β * r), by push_cast; ring⟩

/-- If every residue of `b ^ j n` modulo `m D` with `j < L D` lies in the permitted part of the
grid, then `D` divides `n`. -/
private theorem dvd_of_orbit {b L m D n : ℕ} (hb : 3 ≤ b) (hL : 0 < L) (hD : Odd D)
    (hDm : D ∣ m) (hm : 0 < m) (hcop : Nat.Coprime D (b - 1)) (hbL : b ^ L = 1 + (b - 1) * m)
    (hn : n < m * D) (horb : ∀ j < L * D, (b ^ j * n % (m * D)) * (b - 1) ≤ m * D) :
    D ∣ n := by
  by_contra hnd
  have hD₀ : 0 < D := hD.pos
  set T := m * D with hT
  have hT₀ : 0 < T := Nat.mul_pos hm hD₀
  have hn₀ : n * (b - 1) ≤ T := by
    have := horb 0 (Nat.mul_pos hL hD₀)
    rwa [pow_zero, one_mul, Nat.mod_eq_of_lt hn] at this
  set w := (b - 1) * n with hw
  set g := Nat.gcd w D with hg
  have hgD : g ∣ D := Nat.gcd_dvd_right _ _
  have hgw : g ∣ w := Nat.gcd_dvd_left _ _
  have hg₀ : 0 < g := Nat.pos_of_dvd_of_pos hgD hD₀
  have hgne : g ≠ D := by
    intro h
    exact hnd (hcop.dvd_of_dvd_mul_left (h ▸ hgw))
  obtain ⟨q, hq⟩ := hgD
  have hq₃ : 3 ≤ q := by
    have hqodd : Odd q := Nat.Odd.of_mul_right (hq ▸ hD)
    have hq₁ : q ≠ 1 := fun h ↦ hgne (by rw [hq, h, mul_one])
    have hq₀ : q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hq; omega
    obtain ⟨r, hr⟩ := hqodd
    omega
  -- The first multiple `s = g u` of `g` carrying `n + m s` above `T / (b - 1)`.
  set u := (T - n * (b - 1)) / ((b - 1) * m * g) + 1 with hu
  have hbm : 0 < (b - 1) * m * g := Nat.mul_pos (Nat.mul_pos (by omega) hm) hg₀
  have hu₁ := Nat.lt_div_mul_add (a := T - n * (b - 1)) hbm
  have hu₂ := Nat.div_mul_le_self (T - n * (b - 1)) ((b - 1) * m * g)
  set q' := (T - n * (b - 1)) / ((b - 1) * m * g)
  have habove : T < (n + m * (g * u)) * (b - 1) := by
    rw [hu]
    have : (n + m * (g * (q' + 1))) * (b - 1) = n * (b - 1) + q' * ((b - 1) * m * g) +
        (b - 1) * m * g := by ring
    rw [this]
    omega
  have hbelow : n + m * (g * u) < T := by
    have h₁ : (n + m * (g * q')) * (b - 1) ≤ T := by
      have : (n + m * (g * q')) * (b - 1) = n * (b - 1) + q' * ((b - 1) * m * g) := by ring
      rw [this]
      omega
    have h₂ : 3 * (m * g) ≤ T := by
      calc 3 * (m * g) = m * g * 3 := by ring
        _ ≤ m * g * q := Nat.mul_le_mul_left _ hq₃
        _ = T := by rw [hT, hq]; ring
    have h₃ : (n + m * (g * u)) * (b - 1) ≤ T + (b - 1) * (m * g) := by
      rw [hu]
      have : (n + m * (g * (q' + 1))) * (b - 1) = (n + m * (g * q')) * (b - 1) +
          (b - 1) * (m * g) := by ring
      omega
    have hb₂ : 2 ≤ b - 1 := by omega
    by_contra hge
    have := Nat.mul_le_mul_right (b - 1) (not_lt.mp hge)
    nlinarith
  -- Bezout: some multiple of `w` is congruent to `g` modulo `D`.
  have hbez := Nat.gcd_eq_gcd_ab w D
  set x := Nat.gcdA w D
  let t : ℕ := ((x * u) % D).toNat
  have ht : (t : ℤ) = (x * u) % D := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have htD : t < D := by
    have := Int.emod_lt_of_pos (x * u) (show (0 : ℤ) < D by omega)
    omega
  have htw : (t : ℤ) * w ≡ g * u [ZMOD D] := by
    have h₁ : (t : ℤ) ≡ x * u [ZMOD D] := by rw [ht]; exact Int.mod_modEq _ _
    have h₂ : (x : ℤ) * w ≡ g [ZMOD D] := by
      rw [← hg] at hbez
      rw [Int.modEq_iff_dvd]
      exact ⟨Nat.gcdB w D, by rw [hbez]; ring⟩
    calc (t : ℤ) * w ≡ x * u * w [ZMOD D] := h₁.mul_right _
      _ = x * w * u := by ring
      _ ≡ g * u [ZMOD D] := h₂.mul_right _
  have hjL : L * t < L * D := Nat.mul_lt_mul_of_pos_left htD hL
  have hres : b ^ (L * t) * n ≡ n + m * (g * u) [MOD T] := by
    rw [← Int.natCast_modEq_iff]
    have hp := pow_modEq (β := ((b - 1 : ℕ) : ℤ)) (m := m) (D := D) (Int.natCast_dvd_natCast.mpr hDm) t
    have hbL' : ((b ^ (L * t) : ℕ) : ℤ) = (1 + ((b - 1 : ℕ) : ℤ) * m) ^ t := by
      rw [pow_mul, hbL]; push_cast; ring
    push_cast [hT]
    rw [show ((b : ℤ) ^ (L * t)) = ((b ^ (L * t) : ℕ) : ℤ) by push_cast; rfl, hbL']
    calc (1 + ((b - 1 : ℕ) : ℤ) * m) ^ t * n ≡ (1 + t * ((b - 1 : ℕ) : ℤ) * m) * n
          [ZMOD m * D] := hp.mul_right _
      _ = n + m * (t * w) := by rw [hw]; push_cast; ring
      _ ≡ n + m * (g * u) [ZMOD m * D] := (htw.mul_left' (c := (m : ℤ))).add_left _
  have hmod : b ^ (L * t) * n % T = n + m * (g * u) := by
    rw [hres, Nat.mod_eq_of_lt hbelow]
  have := horb (L * t) hjL
  rw [hmod] at this
  omega

/-! ## Arithmetic of the repunit family -/

private theorem repunit_mul (k L : ℕ) :
    repunitCoefficient k L * (2 ^ k - 1) = (2 ^ k) ^ L - 1 := by
  unfold repunitCoefficient
  apply Nat.div_mul_cancel
  rw [← pow_mul]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _)

/-- The binary period denominator divides the repunit coefficient. -/
private theorem dvd_repunit {k L : ℕ} (_hk : 1 ≤ k) (hkL : Nat.Coprime L k) :
    2 ^ L - 1 ∣ repunitCoefficient k L := by
  have hcop : Nat.Coprime (2 ^ L - 1) (2 ^ k - 1) := by
    rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one, hkL.gcd_eq_one, pow_one]
  apply hcop.dvd_of_dvd_mul_right
  rw [repunit_mul, ← pow_mul, mul_comm k L]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _)

/-! ## The obstruction -/

set_option maxHeartbeats 600000 in
/-- For a large prime length, some prime dividing the binary period denominator divides the
binary coefficient, given both constant prime-residue runs. -/
theorem repunitBinaryCoefficientObstruction_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : repunitBinaryCoefficientObstruction := by
  intro k L v hk hL hkL A B hB hrel
  set b := 2 ^ k with hb_def
  set m := repunitCoefficient k L with hm_def
  set D := 2 ^ L - 1 with hD_def
  have hb : 3 ≤ b := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    simp only [hb_def]; omega
  have hkL' : k < L := by
    have := @Nat.lt_two_pow_self k
    omega
  have hLk : Nat.Coprime L k := (hL.coprime_iff_not_dvd).mpr fun h ↦ by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hmul : m * (b - 1) = b ^ L - 1 := repunit_mul k L
  have hbL : b ^ L = 1 + (b - 1) * m := by
    have : 1 ≤ b ^ L := Nat.one_le_pow _ _ (by omega)
    rw [mul_comm]; omega
  have hDm : D ∣ m := dvd_repunit (by omega) hLk
  have hL₂ := hL.two_le
  have hD₃ : 3 ≤ D := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hL₂
    simp only [hD_def]; omega
  have hDodd : Odd D := by
    have : 2 ^ L = D + 1 := by simp only [hD_def]; have := Nat.one_le_two_pow (n := L); omega
    rcases Nat.even_or_odd D with h | h
    · exfalso
      have he : Even (2 ^ L) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      rw [this] at he
      exact (Nat.not_even_iff_odd.mpr (h.add_one)) he
    · exact h
  have hm₀ : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h' | h'
    · rw [h', zero_mul] at hmul
      have : b ≤ b ^ L := Nat.le_self_pow (by omega) _
      omega
    · exact h'
  have hm₂ : 2 ≤ m := (Nat.le_of_dvd hm₀ hDm).trans' (by omega)
  have hcopD : Nat.Coprime D (b - 1) := by
    rw [Nat.Coprime, hD_def, hb_def, Nat.pow_sub_one_gcd_pow_sub_one, hLk.gcd_eq_one, pow_one]
  have hb₃ : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hmR : (m : ℝ) * (b - 1) = (b : ℝ) ^ L - 1 := by
    have : ((m * (b - 1) : ℕ) : ℝ) = ((b ^ L - 1 : ℕ) : ℝ) := by rw [hmul]
    push_cast [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (Nat.one_le_pow L b (by omega))]
      at this
    exact this
  -- Suppose `B` is coprime to `D`.
  by_contra hcop
  have hBD : Nat.Coprime B.natAbs D := by
    have hpos : 0 < Nat.gcd B.natAbs D := Nat.gcd_pos_of_pos_right _ (by omega)
    rw [Nat.Coprime]; omega
  -- Precision for both scales.
  set J := L * D
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
    (((b : ℝ) - 1) * (b : ℝ) ^ J * D * |(B : ℝ)|) (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2)
      (by omega : L ≠ 0))
  have hε : (0 : ℝ) < 1 / ((b : ℝ) ^ L) ^ (K + 1) := by positivity
  obtain ⟨i, l, a, hil, ⟨t, ht⟩, ha, -, he⟩ :=
    exists_nat_sub_mul_expansionTail_mem_Ioo (by omega : 2 ≤ k) hB hrel h₀ h₁ hε
      (M := k ^ 2) (w := (k + 1) * v) (by positivity) fun i hi ↦ by
        have h₁ : k ∣ k * v + (i + v) := by
          rw [show k * v + (i + v) = i + (k + 1) * v by ring]
          exact (dvd_pow_self k two_ne_zero).trans hi
        exact (Nat.dvd_add_right (dvd_mul_right k v)).mp h₁
  have hlh : l + v = k * t := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
    calc k * (l + v) = i + (k + 1) * v := by rw [mul_add, ← hil]; ring
      _ = k * (k * t) := by rw [ht]; ring
  set e := (a : ℝ) - m * expansionTail b rokickiDigit l with he_def
  have hbL1 : (1 : ℝ) ≤ (b : ℝ) ^ L := one_le_pow₀ (by linarith)
  have he₁ : ((b : ℝ) ^ L) ^ (K + 1) * e < 1 := by
    have := he.2
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have h1 : (b : ℝ) ^ L * e < 1 := by
    have hp : (1 : ℝ) ≤ ((b : ℝ) ^ L) ^ K := one_le_pow₀ hbL1
    have : ((b : ℝ) ^ L) ^ (K + 1) * e = ((b : ℝ) ^ L) ^ K * ((b : ℝ) ^ L * e) := by ring
    nlinarith [he.1]
  obtain ⟨-, hP⟩ := block hb hm₂ hmR ha he_def.symm he.1 h1
  -- The binary reading of the block.
  set f : ℕ → ℕ := fun t ↦ rokickiDigit (l + t) with hf
  set c := blockValue 2 f L with hc_def
  have hf₂ : ∀ t, f t < 2 := fun t ↦ (rokickiDigit_le_one _).trans_lt (by norm_num)
  have hfb : ∀ t, f t < b := fun t ↦ (rokickiDigit_le_one _).trans_lt (by omega)
  have hXc := pow_mul_binaryTail_eq l L
  have hX := binaryTail_rokickiDigit_mem_Ioo l
  have hX' := binaryTail_rokickiDigit_mem_Ioo (l + L)
  have hc₂ : (c : ℝ) < 2 ^ L := by
    have : (c : ℝ) = 2 ^ L * binaryTail rokickiDigit l - binaryTail rokickiDigit (l + L) := by
      rw [hXc]; ring
    rw [this]
    exact (sub_lt_self _ hX'.1).trans (mul_lt_of_lt_one_right (by positivity) hX.2)
  have hcD : c ≤ D := by
    have : c < 2 ^ L := by exact_mod_cast hc₂
    omega
  have hc₀ : 0 < c := by
    by_contra hz
    have hz' : blockValue 2 f L = blockValue 2 (fun _ ↦ 0) L := by
      rw [blockValue_zero]; omega
    have hdig := eq_of_blockValue_eq hf₂ (fun _ ↦ by norm_num) hz'
    have h0 : blockValue b f L = 0 := (blockValue_congr hdig).trans (blockValue_zero _ _)
    rw [h0] at hP
    have : 0 < (b - 1) * a := Nat.mul_pos (by omega) ha
    omega
  have hcD' : c < D := by
    refine lt_of_le_of_ne hcD fun hcD ↦ ?_
    have h1s := blockValue_one_mul 2 L
    have h1s' : blockValue 2 (fun _ ↦ 1) L = D := by
      have : (blockValue 2 (fun _ ↦ 1) L : ℤ) = ((2 ^ L - 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (Nat.one_le_two_pow)] at h1s ⊢; linarith
      exact_mod_cast this
    have hdig := eq_of_blockValue_eq hf₂ (fun _ ↦ by norm_num) (hcD.trans h1s'.symm)
    have hm1 : blockValue b f L = m := by
      rw [blockValue_congr hdig]
      have hb1 := blockValue_one_mul b L
      have : ((blockValue b (fun _ ↦ 1) L : ℕ) : ℤ) * ((b - 1 : ℕ) : ℤ) =
          (m : ℤ) * ((b - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]
        push_cast
        rw [hb1]
        have := congrArg (fun x : ℕ ↦ (x : ℤ)) hmul
        push_cast [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (Nat.one_le_pow L b (by omega))]
          at this
        linarith
      exact_mod_cast Int.eq_of_mul_eq_mul_right (by omega) this
    have hdvd : b - 1 ∣ m := ⟨a, by rw [← hm1, hP]⟩
    have hmod := blockValue_one_modEq (by omega : 1 ≤ b) L
    rw [← blockValue_congr hdig, hm1] at hmod
    have hdL : b - 1 ∣ L := (Nat.modEq_zero_iff_dvd.mp
      (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))
    rcases (Nat.dvd_prime hL).mp hdL with h | h <;> omega
  have hDR : ((D : ℕ) : ℝ) = 2 ^ L - 1 := by
    rw [hD_def, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hbl := blocks hb hm₂ hmR ha (c := c) (by rw [← hDR]; exact_mod_cast hcD) K
    he_def.symm he.1 he₁ rfl
  rw [← hDR] at hbl
  -- The second scale.
  obtain ⟨N, P', hNP⟩ := exists_mul_binaryTail_sub_mul_expansionTail_eq (by omega : 2 ≤ k) hlh hrel
  rw [← hb_def] at hNP
  let z : ℤ := m * P' - B * N - A * 2 ^ l
  let H : ℤ := B * c - D * z
  set Q := m * D with hQ
  have hdiff : (Q : ℝ) * expansionTail b rokickiDigit t - H =
      B * (D * binaryTail rokickiDigit l - c) := by
    push_cast [H, z, hQ]
    linear_combination (-(D : ℝ)) * hNP
  have hH : |(Q : ℝ) * expansionTail b rokickiDigit t - H| * ((b - 1) * (b : ℝ) ^ J) < 1 := by
    rw [hdiff, abs_mul]
    set u := |(D : ℝ) * binaryTail rokickiDigit l - c|
    have hu : 0 ≤ u := abs_nonneg _
    have hB' : 0 ≤ |(B : ℝ)| := abs_nonneg _
    have hbJ : (0 : ℝ) ≤ (b - 1) * (b : ℝ) ^ J := mul_nonneg (by linarith only [hb₃]) (by positivity)
    have h2 : (1 : ℝ) < 2 ^ L := one_lt_pow₀ (by norm_num) (by omega)
    have h2K : ((2 : ℝ) ^ L) ^ K ≤ ((2 : ℝ) ^ L) ^ (K + 1) :=
      pow_le_pow_right₀ h2.le (by omega)
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ L) ^ (K + 1) := by positivity
    have hm' := mul_le_mul_of_nonneg_left hbl (mul_nonneg hB' hbJ)
    by_contra hge
    replace hge := not_lt.mp hge
    have := mul_le_mul_of_nonneg_right hge hpos.le
    nlinarith only [hm', this, hK, h2K]
  -- The lifted residues and the orbit argument.
  have hQ₀ : 0 < Q := Nat.mul_pos hm₀ (by omega)
  obtain ⟨R₀, P₀, hR₀, -⟩ := lifted_residue (j := 0) hb (Nat.zero_le J) hH
  rw [pow_zero, one_mul] at hR₀
  have hH₀ : 0 ≤ H := by rw [hR₀]; positivity
  have hHQ : H < Q := by
    have hy := expansionTail_rokickiDigit_mem_Icc (by omega : 2 ≤ b) t
    have hb₁ : (0 : ℝ) < b - 1 := by linarith
    have hyb : ((b : ℝ) - 1) * expansionTail b rokickiDigit t ≤ 1 := by
      have := hy.2; rw [le_div_iff₀ hb₁] at this; linarith
    have hQ' : (6 : ℝ) ≤ Q := by
      have : 6 ≤ Q := Nat.mul_le_mul hm₂ hD₃
      exact_mod_cast this
    have hQy : 2 * ((Q : ℝ) * expansionTail b rokickiDigit t) ≤ Q := by
      have h₁ := mul_le_mul_of_nonneg_left hyb (Nat.cast_nonneg (α := ℝ) Q)
      have h₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ b - 1 by linarith)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) hy.1)
      nlinarith only [h₁, h₂]
    have hJ : (1 : ℝ) ≤ (b - 1) * (b : ℝ) ^ J := by
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hb₃]) (one_le_pow₀ (by linarith only [hb₃]))
    have habs : |(Q : ℝ) * expansionTail b rokickiDigit t - H| < 1 := by
      exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) hJ) hH
    have := (abs_lt.mp habs).1
    have : (H : ℝ) < Q := by linarith
    exact_mod_cast this
  have hn : H.toNat < m * D := by omega
  have horb : ∀ j < L * D, (b ^ j * H.toNat % (m * D)) * (b - 1) ≤ m * D := by
    intro j hj
    obtain ⟨R, P, hRP, hR⟩ := lifted_residue hb hj.le hH
    have hnat : b ^ j * H.toNat = R + Q * P := by
      exact_mod_cast (show ((b ^ j * H.toNat : ℕ) : ℤ) = R + Q * P by
        push_cast; rw [Int.toNat_of_nonneg hH₀, hRP])
    have hRQ : R < Q := by
      have : 2 * R ≤ R * (b - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left R (by omega)
      omega
    rw [← hQ, hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRQ]
    exact hR
  have hDn := dvd_of_orbit hb (by omega) hDodd hDm hm₀ hcopD hbL hn horb
  have hDH : (D : ℤ) ∣ H := by
    rw [← Int.toNat_of_nonneg hH₀]; exact_mod_cast hDn
  have hDBc : (D : ℤ) ∣ B * c := by
    have : B * c = H + D * z := by ring
    rw [this]; exact dvd_add hDH (dvd_mul_right _ _)
  have hDBc' : D ∣ c * B.natAbs := by
    have := Int.natCast_dvd.mp hDBc
    rwa [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
  have := Nat.le_of_dvd hc₀ (hBD.symm.dvd_of_dvd_mul_right hDBc')
  omega

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.repunitBinaryCoefficientObstruction_of_runs
