/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.NumberTheory.SumPrimeReciprocals
import RokickiConstant.General.ErdosPrimeSeries

/-! # Residue-preserving replacements of the primes that fill an interval of values

Write `pₙ` for the zero-based primes. Fix a modulus `M ≥ 1`, a prefix length `N` and an
allowance `h(n)` tending to infinity, however slowly. This file constructs, for every value `v`
of a nondegenerate closed interval, a strictly increasing sequence `x` with `xₙ = pₙ` for
`n < N`, `xₙ ≡ pₙ` modulo `M` for every `n`, `pₙ ≤ xₙ ≤ pₙ + h(n)`, eventual agreement
`xₙ ≡ pₙ` modulo each fixed `m`, and `∑ xₙ / 2ⁿ⁺¹ = v`.

The construction packs primes into consecutive blocks `[c, c + P)` with a modulus `μ`
satisfying `2μ φ(P) ≤ P`. A block beyond `P` contains at most `φ(P)` primes. Its `j`th prime `q`
moves to one of two places `c + P + μ(2j + t) + r` with `t ∈ {0, 1}`, where `r < μ` is the offset
that keeps the residue of `q` modulo `μ`. The two places lie in `[c + P, c + 2P)` and below both
places for the next prime. The optional additions `μ / 2ⁿ⁺¹` never exceed their remaining tail,
so their subsums fill an interval.

## Main results

* `RokickiConstant.ErdosMultiscale.exists_hasSum_indicator`: positive summable terms never
  exceeding their remaining tail have every value in `[0, ∑ u]` as a subsum.
* `RokickiConstant.ErdosMultiscale.exists_dilute`: arbitrarily large periods `P` with
  `2μ φ(P) ≤ P`.
* `RokickiConstant.ErdosMultiscale.slot_add_one_le_totient`: the one-period packing bound.
* `RokickiConstant.ErdosMultiscale.exists_interval`: the interval of attainable values.
-/

open Finset Filter
open scoped Topology Nat

namespace RokickiConstant.ErdosMultiscale

open ErdosPrimeSeries

/-! ### Subsums of a series whose terms never exceed their tails -/

section Subsum

variable (u : ℕ → ℝ) (y : ℝ)

/-- The residual target of the greedy choice: skip `uₙ` when the remaining tail still covers the
residual, and take it otherwise. -/
noncomputable def greedyResidual : ℕ → ℝ
  | 0 => y
  | n + 1 => greedyResidual n - if ∑' k, u (k + (n + 1)) < greedyResidual n then u n else 0

/-- The indices chosen by the greedy rule. -/
def greedySet : Set ℕ := {n | ∑' k, u (k + (n + 1)) < greedyResidual u y n}

variable {u y}

theorem greedyResidual_succ (n : ℕ) :
    greedyResidual u y (n + 1) = greedyResidual u y n - (greedySet u y).indicator u n := by
  classical
  simp only [greedyResidual, Set.indicator_apply, greedySet, Set.mem_ofPred_eq]

theorem sum_indicator_greedySet (n : ℕ) :
    ∑ i ∈ range n, (greedySet u y).indicator u i = y - greedyResidual u y n := by
  induction n with
  | zero => simp [greedyResidual]
  | succ n ih => rw [sum_range_succ, ih, greedyResidual_succ]; ring

theorem tsum_nat_add_eq (hs : Summable u) (n : ℕ) :
    ∑' k, u (k + n) = u n + ∑' k, u (k + (n + 1)) := by
  rw [((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  exact tsum_congr fun k ↦ by rw [add_right_comm, add_assoc]

/-- The greedy residual stays between zero and the remaining tail. -/
theorem greedyResidual_mem_Icc (hs : Summable u) (htail : ∀ n, u n ≤ ∑' k, u (k + (n + 1)))
    (hy : y ∈ Set.Icc 0 (∑' n, u n)) (n : ℕ) :
    greedyResidual u y n ∈ Set.Icc 0 (∑' k, u (k + n)) := by
  induction n with
  | zero => simpa [greedyResidual] using hy
  | succ n ih =>
    have he := tsum_nat_add_eq hs n
    have ht := htail n
    obtain ⟨h₀, h₁⟩ := ih
    simp only [greedyResidual]
    split_ifs with h
    · constructor <;> linarith
    · constructor <;> linarith [not_lt.mp h]

/-- If nonnegative summable terms never exceed their remaining tails, every value between zero
and the full sum is a subsum. -/
theorem exists_hasSum_indicator (hu : ∀ n, 0 ≤ u n) (hs : Summable u)
    (htail : ∀ n, u n ≤ ∑' k, u (k + (n + 1))) (hy : y ∈ Set.Icc 0 (∑' n, u n)) :
    ∃ s : Set ℕ, HasSum (s.indicator u) y := by
  refine ⟨greedySet u y, (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ Set.indicator_nonneg (fun n _ ↦ hu n) n) y).mpr ?_⟩
  simp only [sum_indicator_greedySet]
  have hr : Tendsto (greedyResidual u y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_sum_nat_add u)
      (fun n ↦ (greedyResidual_mem_Icc hs htail hy n).1)
      (fun n ↦ (greedyResidual_mem_Icc hs htail hy n).2)
  simpa using tendsto_const_nhds.sub hr

end Subsum

/-! ### Dilute periods -/

/-- The totient ratio is at most the product of `1 − 1/p` over any set of prime factors. -/
theorem totient_le_mul_prod {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (φ n : ℝ) ≤ n * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  rw [h, ← prod_sdiff hs]
  have hp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    constructor
    · linarith [inv_le_one_of_one_le₀ this]
    · linarith [inv_nonneg.mpr (zero_le_one.trans this)]
  have h₁ : ∏ p ∈ n.primeFactors \ s, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    first | apply prod_le_one₀ | apply prod_le_one
    · exact fun p hm ↦ (hp p (sdiff_subset hm)).1
    · exact fun p hm ↦ (hp p (sdiff_subset hm)).2
  have h₂ : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := prod_nonneg fun p hm ↦ (hp p (hs hm)).1
  have h₃ : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₃ h₂)]

/-- For every modulus and lower bound there is a larger period with at most a `1/(2μ)` fraction
of residues coprime to it. -/
theorem exists_dilute (μ L : ℕ) : ∃ P, L ≤ P ∧ 0 < P ∧ 2 * μ * φ P ≤ P := by
  classical
  let f : ℕ → ℝ := Set.indicator {p | p.Prime} fun n ↦ 1 / n
  have hf : ∀ n, 0 ≤ f n := fun n ↦ Set.indicator_nonneg (fun n _ ↦ by positivity) n
  obtain ⟨t, ht⟩ := ((not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp
    not_summable_one_div_on_primes).eventually_ge_atTop (2 * μ : ℝ) |>.exists
  let s := (range t).filter Nat.Prime
  have hsum : ∑ i ∈ range t, f i = ∑ p ∈ s, (p : ℝ)⁻¹ := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [f, Set.indicator_apply]
  let P := max L 1 * ∏ p ∈ s, p
  have hs0 : ∀ p ∈ s, 0 < p := fun p hp ↦ (mem_filter.mp hp).2.pos
  have hP : 0 < P := Nat.mul_pos (by omega) (prod_pos hs0)
  have hsub : s ⊆ P.primeFactors := fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp hp).2, Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) _, hP.ne'⟩
  refine ⟨P, (le_max_left L 1).trans (Nat.le_mul_of_pos_right _ (prod_pos hs0)), hP, ?_⟩
  have hle := totient_le_mul_prod hsub
  have hexp : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ Real.exp (-∑ p ∈ s, (p : ℝ)⁻¹) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    first | apply Finset.prod_le_prod₀ | apply Finset.prod_le_prod
    · intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hs0 p hp)
      linarith [inv_le_one_of_one_le₀ this]
    · intro p _
      have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
      linarith
  have hbound : 2 * μ * Real.exp (-∑ p ∈ s, (p : ℝ)⁻¹) ≤ 1 := by
    have h₁ := Real.add_one_le_exp (∑ p ∈ s, (p : ℝ)⁻¹)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [ht, hsum ▸ ht]
  have hμ : (0 : ℝ) ≤ 2 * μ := by positivity
  have hPr : (0 : ℝ) ≤ P := P.cast_nonneg
  have key : (2 * μ * φ P : ℝ) ≤ P := by
    calc (2 * μ * φ P : ℝ) ≤ 2 * μ * (P * Real.exp (-∑ p ∈ s, (p : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left hexp hPr)) hμ
      _ = P * (2 * μ * Real.exp (-∑ p ∈ s, (p : ℝ)⁻¹)) := by ring
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hbound hPr
      _ = P := mul_one _
  exact_mod_cast key

/-! ### Packing one period -/

/-- The offset below `μ` that makes `e + offset μ e q` congruent to `q` modulo `μ`. -/
def offset (μ e q : ℕ) : ℕ := (q + (μ - e % μ)) % μ

/-- The place of the `j`th prime `q` of the block `[c, c + P)`, raised by `μ` when `t = 1`. -/
def place (c P μ q j t : ℕ) : ℕ := c + P + μ * (2 * j + t) + offset μ (c + P) q

variable {c P μ q j t : ℕ}

theorem offset_lt (hμ : 0 < μ) (e q : ℕ) : offset μ e q < μ := Nat.mod_lt _ hμ

theorem place_modEq (hμ : 0 < μ) : place c P μ q j t ≡ q [MOD μ] := by
  have h₁ : c + P ≡ (c + P) % μ [MOD μ] := (Nat.mod_modEq _ _).symm
  have h₂ : offset μ (c + P) q ≡ q + (μ - (c + P) % μ) [MOD μ] := Nat.mod_modEq _ _
  have h₃ : (c + P) % μ + (q + (μ - (c + P) % μ)) = q + μ := by
    have := Nat.mod_lt (c + P) hμ
    omega
  have h₄ : c + P + offset μ (c + P) q ≡ q [MOD μ] := by
    have := h₁.add h₂
    rw [h₃] at this
    exact this.trans Nat.add_modEq_right
  unfold place
  rw [add_right_comm]
  exact (Nat.add_mul_mod_self_left _ _ _).trans h₄

theorem le_place : c + P ≤ place c P μ q j t := by
  unfold place
  omega

/-- Both places of the `j`th prime of a block stay below the end of the following window. -/
theorem place_lt (hμ : 0 < μ) (ht : t ≤ 1) (hj : j + 1 ≤ φ P) (hd : 2 * μ * φ P ≤ P) :
    place c P μ q j t < c + 2 * P := by
  have ho := offset_lt hμ (c + P) q
  have : μ * (2 * j + t) + μ ≤ 2 * μ * φ P :=
    calc μ * (2 * j + t) + μ ≤ μ * (2 * j + 1) + μ := by gcongr
      _ = 2 * μ * (j + 1) := by ring
      _ ≤ 2 * μ * φ P := by gcongr
  unfold place
  omega

/-- Both places of a prime lie strictly below both places of the next prime of the block. -/
theorem place_lt_place (hμ : 0 < μ) (ht : t ≤ 1) (q' t' : ℕ) :
    place c P μ q j t < place c P μ q' (j + 1) t' := by
  have ho := offset_lt hμ (c + P) q
  have : μ * (2 * j + t) + μ ≤ μ * (2 * (j + 1) + t') :=
    calc μ * (2 * j + t) + μ ≤ μ * (2 * j + 1) + μ := by gcongr
      _ = μ * (2 * (j + 1)) := by ring
      _ ≤ μ * (2 * (j + 1) + t') := by gcongr; omega
  unfold place
  omega

/-- A window `[c, c + P)` with `P < c` contains at most `φ(P)` primes. -/
theorem count_add_one_le (hcq : c ≤ q) (hqP : q < c + P) (hPc : P < c) :
    Nat.count Nat.Prime (q + 1) ≤ Nat.count Nat.Prime c + φ P := by
  have hP : 0 < P := by omega
  have h₁ : Nat.count Nat.Prime (q + 1) ≤ Nat.count Nat.Prime (c + P) :=
    Nat.count_monotone _ (by omega)
  have h₃ := Nat.count_add (p := Nat.Prime) c P
  have h₂ : Nat.count (fun k ↦ Nat.Prime (c + k)) P ≤ φ P := by
    rw [Nat.count_eq_card_filter_range, ← Nat.filter_coprime_Ico_eq_totient P c]
    refine card_le_card_of_injOn (fun k ↦ c + k) (fun k hk ↦ ?_) fun a _ b _ hab ↦ ?_
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, Nat.Coprime.symm ?_⟩
      refine (Nat.Prime.coprime_iff_not_dvd hk.2).2 fun hd ↦ ?_
      have := Nat.le_of_dvd hP hd
      omega
    · exact Nat.add_left_cancel hab
  omega

/-- The one-period packing bound: the slot index of the `n`th prime within its window, counted
from zero, is below `φ(P)`. -/
theorem slot_add_one_le_totient {n : ℕ} (hc : c ≤ Nat.nth Nat.Prime n)
    (hn : Nat.nth Nat.Prime n < c + P) (hPc : P < c) :
    n - Nat.count Nat.Prime c + 1 ≤ φ P ∧ Nat.count Nat.Prime c ≤ n := by
  have hp := Nat.prime_nth_prime n
  have hcount := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  have h₁ := count_add_one_le hc hn hPc
  have h₂ : Nat.count Nat.Prime c ≤ n := hcount ▸ Nat.count_monotone _ hc
  simp only [Nat.count_succ, hcount, hp, ↓reduceIte] at h₁
  omega

/-! ### Block schedules -/

/-- Consecutive windows `[cᵢ, cᵢ + Pᵢ)` with moduli `μᵢ`, adapted to the modulus `M`, the prefix
length `N` and the allowance `h`. -/
structure Schedule (M N : ℕ) (h : ℕ → ℕ) where
  /-- The start of the `i`th window. -/
  c : ℕ → ℕ
  /-- The length of the `i`th window. -/
  P : ℕ → ℕ
  /-- The modulus preserved in the `i`th window. -/
  μ : ℕ → ℕ
  c_succ (i : ℕ) : c (i + 1) = c i + P i
  P_pos (i : ℕ) : 0 < P i
  P_lt (i : ℕ) : P i < c i
  P_mono : Monotone P
  μ_mono : Monotone μ
  μ_pos (i : ℕ) : 0 < μ i
  dilute (i : ℕ) : 2 * μ i * φ (P i) ≤ P i
  dvd_μ (i : ℕ) : M ∣ μ i
  eventually_dvd (m : ℕ) : 0 < m → ∀ᶠ i in atTop, m ∣ μ i
  nth_le : Nat.nth Nat.Prime N ≤ c 0
  allowance (i n : ℕ) : c i ≤ Nat.nth Nat.Prime n → 2 * P i ≤ h n

theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

namespace Schedule

variable {M N : ℕ} {h : ℕ → ℕ} (S : Schedule M N h)

theorem c_strictMono : StrictMono S.c :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [S.c_succ]; have := S.P_pos i; omega

theorem exists_lt_c (v : ℕ) : ∃ i, v < S.c (i + 1) :=
  ⟨v, Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (S.c_strictMono.id_le (v + 1))⟩

/-- The window containing the value `v`, for `v` beyond the first window start. -/
def blk (v : ℕ) : ℕ := Nat.find (S.exists_lt_c v)

theorem lt_c_blk (v : ℕ) : v < S.c (S.blk v + 1) := Nat.find_spec (S.exists_lt_c v)

theorem c_blk_le {v : ℕ} (hv : S.c 0 ≤ v) : S.c (S.blk v) ≤ v := by
  rcases hb : S.blk v with _ | i
  · exact hv
  · have := Nat.find_min (S.exists_lt_c v) (show i < S.blk v by omega)
    exact not_lt.mp this

theorem blk_mono : Monotone S.blk := fun _ _ hvw ↦
  Nat.find_mono fun _ hi ↦ lt_of_le_of_lt hvw hi

theorem le_blk {v i : ℕ} (hv : S.c i ≤ v) : i ≤ S.blk v := by
  by_contra hlt
  have h₁ := S.lt_c_blk v
  have h₂ : S.c (S.blk v + 1) ≤ S.c i := S.c_strictMono.monotone (by omega)
  omega

/-- The window of the `n`th prime. -/
noncomputable def idx (n : ℕ) : ℕ := S.blk (Nat.nth Nat.Prime n)

theorem idx_mono : Monotone S.idx := S.blk_mono.comp nth_prime_strictMono.monotone

/-- The position of the `n`th prime within its window, counted from zero. -/
noncomputable def slot (n : ℕ) : ℕ := n - Nat.count Nat.Prime (S.c (S.idx n))

open scoped Classical in
/-- The replacement sequence: primes below the first window are kept, and the `n`th prime in a
window moves to its upper place exactly when `n ∈ s`. -/
noncomputable def seq (s : Set ℕ) (n : ℕ) : ℕ :=
  if S.c 0 ≤ Nat.nth Nat.Prime n then
    place (S.c (S.idx n)) (S.P (S.idx n)) (S.μ (S.idx n)) (Nat.nth Nat.Prime n) (S.slot n)
      (if n ∈ s then 1 else 0)
  else Nat.nth Nat.Prime n

open scoped Classical in
theorem seq_of_le {s : Set ℕ} {n : ℕ} (hn : S.c 0 ≤ Nat.nth Nat.Prime n) :
    S.seq s n = place (S.c (S.idx n)) (S.P (S.idx n)) (S.μ (S.idx n)) (Nat.nth Nat.Prime n)
      (S.slot n) (if n ∈ s then 1 else 0) := by
  simp only [seq, hn, ↓reduceIte]

theorem seq_of_lt {s : Set ℕ} {n : ℕ} (hn : Nat.nth Nat.Prime n < S.c 0) :
    S.seq s n = Nat.nth Nat.Prime n := by
  simp only [seq, not_le.mpr hn, ↓reduceIte]

theorem window {n : ℕ} (hn : S.c 0 ≤ Nat.nth Nat.Prime n) :
    S.c (S.idx n) ≤ Nat.nth Nat.Prime n ∧
      Nat.nth Nat.Prime n < S.c (S.idx n) + S.P (S.idx n) :=
  ⟨S.c_blk_le hn, S.c_succ (S.idx n) ▸ S.lt_c_blk _⟩

theorem slot_bound {n : ℕ} (hn : S.c 0 ≤ Nat.nth Nat.Prime n) :
    S.slot n + 1 ≤ φ (S.P (S.idx n)) ∧ Nat.count Nat.Prime (S.c (S.idx n)) ≤ n :=
  slot_add_one_le_totient (S.window hn).1 (S.window hn).2 (S.P_lt _)

open scoped Classical in
theorem bit_le_one (s : Set ℕ) (n : ℕ) : (if n ∈ s then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

/-- A moved prime lands in the window following its own. -/
theorem seq_mem {s : Set ℕ} {n : ℕ} (hn : S.c 0 ≤ Nat.nth Nat.Prime n) :
    S.c (S.idx n + 1) ≤ S.seq s n ∧ S.seq s n < S.c (S.idx n) + 2 * S.P (S.idx n) := by
  rw [S.seq_of_le hn, S.c_succ]
  exact ⟨le_place, place_lt (S.μ_pos _) (bit_le_one s n) (S.slot_bound hn).1 (S.dilute _)⟩

theorem seq_strictMono (s : Set ℕ) : StrictMono (S.seq s) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hp := nth_prime_strictMono (Nat.lt_add_one n)
  by_cases hn : S.c 0 ≤ Nat.nth Nat.Prime n
  · have hn₁ : S.c 0 ≤ Nat.nth Nat.Prime (n + 1) := hn.trans hp.le
    rcases (S.idx_mono (Nat.le_add_right n 1)).eq_or_lt with he | hlt
    · have hs : S.slot (n + 1) = S.slot n + 1 := by
        have := (S.slot_bound hn).2
        simp only [slot, ← he]
        omega
      rw [S.seq_of_le hn, S.seq_of_le hn₁, hs, ← he]
      exact place_lt_place (S.μ_pos _) (bit_le_one s n) _ _
    · have h₁ := (S.seq_mem (s := s) hn).2
      have h₂ := (S.seq_mem (s := s) hn₁).1
      have h₃ : S.c (S.idx n + 2) ≤ S.c (S.idx (n + 1) + 1) :=
        S.c_strictMono.monotone (by omega)
      have h₄ : S.c (S.idx n + 2) = S.c (S.idx n) + S.P (S.idx n) + S.P (S.idx n + 1) := by
        rw [S.c_succ, S.c_succ]
      have h₅ := S.P_mono (Nat.le_add_right (S.idx n) 1)
      omega
  · rw [S.seq_of_lt (not_le.mp hn)]
    by_cases hn₁ : S.c 0 ≤ Nat.nth Nat.Prime (n + 1)
    · have h₂ := (S.seq_mem (s := s) hn₁).1
      have h₃ : S.c 0 ≤ S.c (S.idx (n + 1) + 1) := S.c_strictMono.monotone (by omega)
      omega
    · rw [S.seq_of_lt (not_le.mp hn₁)]
      exact hp

theorem seq_eq_of_lt (s : Set ℕ) {n : ℕ} (hn : n < N) : S.seq s n = Nat.nth Nat.Prime n :=
  S.seq_of_lt ((nth_prime_strictMono hn).trans_le S.nth_le)

theorem seq_bounds (s : Set ℕ) (n : ℕ) :
    Nat.nth Nat.Prime n ≤ S.seq s n ∧ S.seq s n ≤ Nat.nth Nat.Prime n + h n := by
  by_cases hn : S.c 0 ≤ Nat.nth Nat.Prime n
  · have hw := S.window hn
    have hm := S.seq_mem (s := s) hn
    have ha := S.allowance (S.idx n) n hw.1
    rw [S.c_succ] at hm
    omega
  · rw [S.seq_of_lt (not_le.mp hn)]
    omega

theorem seq_modEq_μ (s : Set ℕ) {n : ℕ} (hn : S.c 0 ≤ Nat.nth Nat.Prime n) :
    S.seq s n ≡ Nat.nth Nat.Prime n [MOD S.μ (S.idx n)] := by
  rw [S.seq_of_le hn]
  exact place_modEq (S.μ_pos _)

theorem seq_modEq (s : Set ℕ) (n : ℕ) : S.seq s n ≡ Nat.nth Nat.Prime n [MOD M] := by
  by_cases hn : S.c 0 ≤ Nat.nth Nat.Prime n
  · exact (S.seq_modEq_μ s hn).of_dvd (S.dvd_μ _)
  · rw [S.seq_of_lt (not_le.mp hn)]

theorem eventually_seq_modEq (s : Set ℕ) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop, S.seq s n ≡ Nat.nth Nat.Prime n [MOD m] := by
  obtain ⟨I, hI⟩ := eventually_atTop.mp (S.eventually_dvd m hm)
  filter_upwards [nth_prime_strictMono.tendsto_atTop.eventually_ge_atTop (S.c I)] with n hn
  have h₀ : S.c 0 ≤ Nat.nth Nat.Prime n := (S.c_strictMono.monotone (Nat.zero_le I)).trans hn
  exact (S.seq_modEq_μ s h₀).of_dvd (hI _ (S.le_blk hn))

/-- The optional addition to the series at index `n`. -/
noncomputable def weight (n : ℕ) : ℝ :=
  if S.c 0 ≤ Nat.nth Nat.Prime n then (S.μ (S.idx n) : ℝ) / 2 ^ (n + 1) else 0

theorem weight_nonneg (n : ℕ) : 0 ≤ S.weight n := by
  unfold weight
  split_ifs <;> positivity

theorem seq_div (s : Set ℕ) (n : ℕ) :
    (S.seq s n : ℝ) / 2 ^ (n + 1) = (S.seq ∅ n : ℝ) / 2 ^ (n + 1) + s.indicator S.weight n := by
  classical
  by_cases hn : S.c 0 ≤ Nat.nth Nat.Prime n
  · rw [S.seq_of_le hn, S.seq_of_le hn, Set.indicator_apply]
    simp only [weight, hn, ite_true, Set.mem_empty_iff_false, ite_false, place]
    split_ifs <;> push_cast <;> ring
  · rw [S.seq_of_lt (not_le.mp hn), S.seq_of_lt (not_le.mp hn)]
    simp [Set.indicator_apply, weight, hn]

theorem μ_le_P (i : ℕ) : S.μ i ≤ S.P i := by
  have h₁ := S.dilute i
  have h₂ : 1 ≤ φ (S.P i) := Nat.totient_pos.mpr (S.P_pos i)
  nlinarith

theorem summable_lower : Summable fun n ↦ (S.seq ∅ n : ℝ) / 2 ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_primeSeries.mul_left 3)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : S.seq ∅ n ≤ 3 * Nat.nth Nat.Prime n := by
    by_cases hn : S.c 0 ≤ Nat.nth Nat.Prime n
    · have := (S.seq_mem (s := ∅) hn).2
      have := (S.window hn).1
      have := S.P_lt (S.idx n)
      omega
    · rw [S.seq_of_lt (not_le.mp hn)]
      omega
  exact_mod_cast this

theorem summable_weight : Summable S.weight := by
  refine Summable.of_nonneg_of_le S.weight_nonneg (fun n ↦ ?_) summable_primeSeries
  unfold weight
  split_ifs with hn
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := S.μ_le_P (S.idx n)
    have := S.P_lt (S.idx n)
    have := (S.window hn).1
    exact_mod_cast (by omega : S.μ (S.idx n) ≤ Nat.nth Nat.Prime n)
  · positivity

/-- Each optional addition is at most the sum of all later ones. -/
theorem weight_le_tsum (n : ℕ) : S.weight n ≤ ∑' k, S.weight (k + (n + 1)) := by
  by_cases hn : S.c 0 ≤ Nat.nth Nat.Prime n
  · have hg := hasSum_geometric_two' ((S.μ (S.idx n) : ℝ) / 2 ^ (n + 1))
    have hle (k : ℕ) : (S.μ (S.idx n) : ℝ) / 2 ^ (n + 1) / 2 / 2 ^ k ≤ S.weight (k + (n + 1)) := by
      have hk : S.c 0 ≤ Nat.nth Nat.Prime (k + (n + 1)) :=
        hn.trans (nth_prime_strictMono.monotone (by omega))
      have hμ : (S.μ (S.idx n) : ℝ) ≤ S.μ (S.idx (k + (n + 1))) := by
        exact_mod_cast S.μ_mono (S.idx_mono (by omega))
      simp only [weight, hk, ite_true]
      rw [div_div, div_div, show (2 : ℝ) ^ (n + 1) * (2 * 2 ^ k) =2 ^ (k + (n + 1) + 1) by ring]
      exact div_le_div_of_nonneg_right hμ (by positivity)
    have := hg.summable.tsum_le_tsum hle ((summable_nat_add_iff (n + 1)).mpr S.summable_weight)
    rw [hg.tsum_eq] at this
    simpa [weight, hn] using this
  · simp only [weight, hn, ite_false]
    exact tsum_nonneg fun k ↦ S.weight_nonneg _

theorem tsum_weight_pos : 0 < ∑' n, S.weight n := by
  let n₀ := Nat.count Nat.Prime (S.c 0)
  have hn₀ : S.c 0 ≤ Nat.nth Nat.Prime n₀ := Nat.le_nth_count Nat.infinite_setOfPred_prime _
  refine S.summable_weight.tsum_pos S.weight_nonneg n₀ ?_
  simp only [weight, hn₀, ite_true]
  have := S.μ_pos (S.idx n₀)
  positivity

include S in
/-- Every value of a nondegenerate closed interval is the sum of a replacement sequence. -/
theorem exists_interval : ∃ a b : ℝ, a < b ∧ ∀ v ∈ Set.Icc a b, ∃ x : ℕ → ℕ, StrictMono x ∧
    (∀ n < N, x n = Nat.nth Nat.Prime n) ∧ (∀ n, x n ≡ Nat.nth Nat.Prime n [MOD M]) ∧
    (∀ n, Nat.nth Nat.Prime n ≤ x n ∧ x n ≤ Nat.nth Nat.Prime n + h n) ∧
    (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ Nat.nth Nat.Prime n [MOD m]) ∧
    HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) v := by
  set a := ∑' n, (S.seq ∅ n : ℝ) / 2 ^ (n + 1)
  refine ⟨a, a + ∑' n, S.weight n, lt_add_of_pos_right _ S.tsum_weight_pos, fun v hv ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_hasSum_indicator (y := v - a) S.weight_nonneg S.summable_weight
    S.weight_le_tsum ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨S.seq s, S.seq_strictMono s, fun n hn ↦ S.seq_eq_of_lt s hn, S.seq_modEq s,
    S.seq_bounds s, fun m hm ↦ S.eventually_seq_modEq s hm, ?_⟩
  convert S.summable_lower.hasSum.add hs using 1
  · exact funext (S.seq_div s)
  · ring

end Schedule

/-! ### Existence of a schedule -/

/-- A dilute period above the given lower bound. -/
noncomputable def dilutePeriod (μ L : ℕ) : ℕ := (exists_dilute μ L).choose

theorem dilutePeriod_spec (μ L : ℕ) :
    L ≤ dilutePeriod μ L ∧ 0 < dilutePeriod μ L ∧ 2 * μ * φ (dilutePeriod μ L) ≤ dilutePeriod μ L :=
  (exists_dilute μ L).choose_spec

/-- The modulus `M · k!` preserved at stage `k`. -/
def stageMod (M k : ℕ) : ℕ := M * k !

/-- Nondecreasing dilute periods for the stage moduli. -/
noncomputable def stagePeriod (M : ℕ) : ℕ → ℕ
  | 0 => dilutePeriod (stageMod M 0) 1
  | k + 1 => dilutePeriod (stageMod M (k + 1)) (stagePeriod M k)

theorem stagePeriod_spec (M k : ℕ) :
    0 < stagePeriod M k ∧ 2 * stageMod M k * φ (stagePeriod M k) ≤ stagePeriod M k := by
  cases k <;> exact ⟨(dilutePeriod_spec ..).2.1, (dilutePeriod_spec ..).2.2⟩

theorem stagePeriod_mono (M : ℕ) : Monotone (stagePeriod M) :=
  monotone_nat_of_le_succ fun _ ↦ (dilutePeriod_spec _ _).1

theorem stageMod_mono (M : ℕ) : Monotone (stageMod M) :=
  fun _ _ hab ↦ Nat.mul_le_mul_left _ (Nat.factorial_le hab)

/-- Stage `k` may be used in a window starting at `c`. -/
def Admissible (M : ℕ) (h : ℕ → ℕ) (k c : ℕ) : Prop :=
  (∀ n, c ≤ Nat.nth Nat.Prime n → 2 * stagePeriod M k ≤ h n) ∧ stagePeriod M k < c

variable {M N : ℕ} {h : ℕ → ℕ}

theorem Admissible.mono {k c c' : ℕ} (hk : Admissible M h k c) (hc : c ≤ c') :
    Admissible M h k c' :=
  ⟨fun n hn ↦ hk.1 n (hc.trans hn), hk.2.trans_le hc⟩

theorem exists_admissible (hh : Tendsto h atTop atTop) (k : ℕ) :
    ∃ c₀, ∀ c ≥ c₀, Admissible M h k c := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hh.eventually_ge_atTop (2 * stagePeriod M k))
  refine ⟨max (Nat.nth Nat.Prime n₀) (stagePeriod M k + 1), fun c hc ↦ ⟨fun n hn ↦ hn₀ n ?_, ?_⟩⟩
  · by_contra hlt
    have := nth_prime_strictMono (not_le.mp hlt)
    omega
  · omega

open scoped Classical in
/-- The largest admissible stage at `c`, searched below `c`. -/
noncomputable def stage (M : ℕ) (h : ℕ → ℕ) (c : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ Admissible M h k c) c

theorem stage_mono : Monotone (stage M h) := by
  classical
  exact fun _ _ hc ↦ Nat.findGreatest_mono (fun _ hk ↦ hk.mono hc) hc

theorem admissible_stage {c : ℕ} (h₀ : Admissible M h 0 c) : Admissible M h (stage M h c) c := by
  classical
  exact Nat.findGreatest_spec (P := fun k ↦ Admissible M h k c) (Nat.zero_le c) h₀

theorem le_stage {k c : ℕ} (hk : k ≤ c) (hadm : Admissible M h k c) : k ≤ stage M h c := by
  classical
  exact Nat.le_findGreatest hk hadm

/-- Window starts beginning at `A`, each window using the largest admissible stage. -/
noncomputable def blockStart (M : ℕ) (h : ℕ → ℕ) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | i + 1 => blockStart M h A i + stagePeriod M (stage M h (blockStart M h A i))

theorem blockStart_mono (A : ℕ) : Monotone (blockStart M h A) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

theorem blockStart_strictMono (A : ℕ) : StrictMono (blockStart M h A) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_add_of_pos_right (stagePeriod_spec _ _).1

/-- For a positive modulus and a diverging allowance there is a block schedule. -/
theorem Schedule.nonempty (hM : 0 < M) (hh : Tendsto h atTop atTop) :
    Nonempty (Schedule M N h) := by
  obtain ⟨c₀, hc₀⟩ := exists_admissible (M := M) hh 0
  set A := max c₀ (Nat.nth Nat.Prime N)
  set c := blockStart M h A
  have hA (i : ℕ) : Admissible M h 0 (c i) :=
    hc₀ _ ((le_max_left _ _).trans (blockStart_mono A (Nat.zero_le i)))
  refine ⟨⟨c, fun i ↦ stagePeriod M (stage M h (c i)), fun i ↦ stageMod M (stage M h (c i)),
    fun i ↦ rfl, fun i ↦ (stagePeriod_spec _ _).1, fun i ↦ (admissible_stage (hA i)).2,
    (stagePeriod_mono M).comp (stage_mono.comp (blockStart_mono A)),
    (stageMod_mono M).comp (stage_mono.comp (blockStart_mono A)),
    fun i ↦ Nat.mul_pos hM (Nat.factorial_pos _), fun i ↦ (stagePeriod_spec _ _).2,
    fun i ↦ Dvd.intro _ rfl, fun m hm ↦ ?_, le_max_right _ _,
    fun i n hn ↦ (admissible_stage (hA i)).1 n hn⟩⟩
  obtain ⟨c₁, hc₁⟩ := exists_admissible (M := M) hh m
  filter_upwards [eventually_ge_atTop (max c₁ m)] with i hi
  have hci : i ≤ c i := (blockStart_strictMono A).id_le i
  have hm' : m ≤ stage M h (c i) := le_stage (by omega) (hc₁ _ (by omega))
  exact Dvd.dvd.mul_left (Nat.dvd_factorial hm hm') _

/-- **Eventual agreement modulo every fixed modulus.** For a positive modulus `M`, a prefix
length `N` and an allowance `h` tending to infinity, the values `∑ xₙ / 2ⁿ⁺¹` of strictly
increasing sequences with `xₙ = pₙ` for `n < N`, `xₙ ≡ pₙ` modulo `M`, `pₙ ≤ xₙ ≤ pₙ + h(n)`
and, for each fixed `m`, eventually `xₙ ≡ pₙ` modulo `m`, contain a nondegenerate closed
interval. -/
theorem exists_interval (hM : 0 < M) (hh : Tendsto h atTop atTop) :
    ∃ a b : ℝ, a < b ∧ ∀ v ∈ Set.Icc a b, ∃ x : ℕ → ℕ, StrictMono x ∧
      (∀ n < N, x n = Nat.nth Nat.Prime n) ∧ (∀ n, x n ≡ Nat.nth Nat.Prime n [MOD M]) ∧
      (∀ n, Nat.nth Nat.Prime n ≤ x n ∧ x n ≤ Nat.nth Nat.Prime n + h n) ∧
      (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ Nat.nth Nat.Prime n [MOD m]) ∧
      HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) v :=
  (Schedule.nonempty (N := N) hM hh).some.exists_interval

end RokickiConstant.ErdosMultiscale
