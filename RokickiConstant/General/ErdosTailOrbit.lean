/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries

/-! # Shifted tails of the prime series and the doubling orbit

Write `pₙ` for the zero-based primes, so `p₀ = 2`, and `S = ∑ pₙ / 2ⁿ⁺¹`. The shifted prime tail
`T_N = ∑ⱼ p_{N+j} / 2ʲ⁺¹` and the gap tail `G_N = ∑ⱼ (p_{N+j+1} − p_{N+j}) / 2ʲ⁺¹` satisfy
`2ᴺ S = P_N + T_N` for an integer `P_N` and `G_N = T_N − p_N`. Thus both tails have the same
fractional part as `2ᴺ S`. A real number is irrational exactly when its orbit under doubling
modulo one is infinite, so `S` is irrational exactly when the tails take infinitely many
fractional parts. In particular, if the gap tails approach some integer arbitrarily closely
from one side, then `S` is irrational.

## Main results

* `RokickiConstant.ErdosTailOrbit.two_pow_mul_primeSeries`: `2ᴺ S = P_N + T_N`.
* `RokickiConstant.ErdosTailOrbit.gapTail_eq`: `G_N = T_N − p_N`.
* `RokickiConstant.ErdosTailOrbit.irrational_iff_infinite_range_fract`: rationality of a real
  number and finiteness of its doubling orbit.
* `RokickiConstant.ErdosTailOrbit.irrational_primeSeries_iff_gapTail`: the gap-tail criterion.
* `RokickiConstant.ErdosTailOrbit.irrational_primeSeries_of_gapTail_above`: irrationality from
  gap tails approaching an integer from above.
-/

open Finset

namespace RokickiConstant.ErdosTailOrbit

open ErdosPrimeSeries

/-- The prime series with its first `N` terms removed and the rest renormalized. -/
noncomputable def primeTail (N : ℕ) : ℝ :=
  ∑' j : ℕ, (Nat.nth Nat.Prime (N + j) : ℝ) / 2 ^ (j + 1)

/-- The weighted series of the prime gaps from index `N` onward. -/
noncomputable def gapTail (N : ℕ) : ℝ :=
  ∑' j : ℕ, ((Nat.nth Nat.Prime (N + j + 1) - Nat.nth Nat.Prime (N + j) : ℕ) : ℝ) / 2 ^ (j + 1)

/-- The integer prefix `∑_{n < N} pₙ 2^{N−1−n}` contributed by the first `N` primes. -/
noncomputable def primePrefix : ℕ → ℕ
  | 0 => 0
  | N + 1 => 2 * primePrefix N + Nat.nth Nat.Prime N

theorem hasSum_primeTail (N : ℕ) :
    HasSum (fun j ↦ (Nat.nth Nat.Prime (N + j) : ℝ) / 2 ^ (j + 1)) (primeTail N) := by
  refine Summable.hasSum ?_
  refine (((summable_nat_add_iff N).mpr summable_primeSeries).mul_left (2 ^ N)).congr fun j ↦ ?_
  rw [add_comm N j, show j + N + 1 = (j + 1) + N by omega, pow_add]
  field_simp

theorem primeTail_zero : primeTail 0 = primeSeries := by
  simp [primeTail, primeSeries]

/-- Each prime tail is half the leading prime plus half the next tail. -/
theorem primeTail_succ (N : ℕ) :
    primeTail (N + 1) = 2 * primeTail N - Nat.nth Nat.Prime N := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_primeTail N)
  have h' := (hasSum_primeTail (N + 1)).div_const 2
  have he := h.unique (by
    convert h' using 1
    funext j
    rw [show N + (j + 1) = N + 1 + j by omega, pow_succ]
    ring)
  simp only [range_one, sum_singleton, add_zero, zero_add, pow_one] at he
  linarith

/-- Doubling `N` times splits the prime series into an integer and the `N`th tail. -/
theorem two_pow_mul_primeSeries (N : ℕ) :
    2 ^ N * primeSeries = primePrefix N + primeTail N := by
  induction N with
  | zero => simp [primePrefix, primeTail_zero]
  | succ N ih =>
    rw [primeTail_succ, primePrefix, pow_succ]
    push_cast
    linarith

/-- The gap tail is the prime tail minus its leading prime. -/
theorem gapTail_eq (N : ℕ) : gapTail N = primeTail N - Nat.nth Nat.Prime N := by
  have hs (N : ℕ) := (hasSum_primeTail N)
  have hg : HasSum (fun j ↦ ((Nat.nth Nat.Prime (N + j + 1) - Nat.nth Nat.Prime (N + j) : ℕ) : ℝ) /
      2 ^ (j + 1)) (primeTail (N + 1) - primeTail N) := by
    convert (hs (N + 1)).sub (hs N) using 1
    funext j
    have hm : Nat.nth Nat.Prime (N + j) ≤ Nat.nth Nat.Prime (N + j + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)).le
    rw [Nat.cast_sub hm, sub_div, show N + 1 + j = N + j + 1 by omega]
  rw [gapTail, hg.tsum_eq, primeTail_succ]
  ring

/-- The gap tail is half the leading gap plus half the next gap tail. -/
theorem gapTail_succ (N : ℕ) :
    gapTail N = ((Nat.nth Nat.Prime (N + 1) : ℝ) - Nat.nth Nat.Prime N + gapTail (N + 1)) / 2 := by
  rw [gapTail_eq, gapTail_eq, primeTail_succ]
  ring

theorem fract_primeTail (N : ℕ) : Int.fract (primeTail N) = Int.fract (2 ^ N * primeSeries) := by
  rw [two_pow_mul_primeSeries, add_comm, Int.fract_add_natCast]

theorem fract_gapTail (N : ℕ) : Int.fract (gapTail N) = Int.fract (primeTail N) := by
  rw [gapTail_eq, Int.fract_sub_natCast]

/-- For a deterministic sequence, a collision in a finite prefix propagates to its last entry. -/
theorem terminal_ne_iff_pairwise_ne {α : Type*} (s : ℕ → α) (N : ℕ)
    (hs : ∀ i j, s i = s j → s (i + 1) = s (j + 1)) :
    (∀ i < N, s i ≠ s N) ↔ ∀ i j, i < j → j ≤ N → s i ≠ s j := by
  refine ⟨?_, fun h i hi ↦ h i N hi le_rfl⟩
  intro h i j hij hj he
  have shift (k : ℕ) : s (i + k) = s (j + k) := by
    induction k with
    | zero => simpa using he
    | succ k ih => exact hs _ _ ih
  exact h (i + (N - j)) (by omega) (by simpa [Nat.add_sub_of_le hj] using shift (N - j))

/-- Checking the last gap tail against its predecessors certifies the whole finite sample. -/
theorem fract_gapTail_terminal_iff (N : ℕ) :
    (∀ i < N, Int.fract (gapTail i) ≠ Int.fract (gapTail N)) ↔
      ∀ i j, i < j → j ≤ N → Int.fract (gapTail i) ≠ Int.fract (gapTail j) := by
  apply terminal_ne_iff_pairwise_ne
  intro i j h
  simp only [fract_gapTail, fract_primeTail, Int.fract_eq_fract] at h ⊢
  obtain ⟨z, hz⟩ := h
  refine ⟨2 * z, ?_⟩
  push_cast
  simp only [pow_succ]
  linarith only [hz]

/-- A real number is irrational exactly when its orbit under doubling modulo one is infinite. -/
theorem irrational_iff_infinite_range_fract (x : ℝ) :
    Irrational x ↔ (Set.range fun N : ℕ ↦ Int.fract (2 ^ N * x)).Infinite := by
  constructor
  · intro hx hfin
    obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a ≠ b ∧
        Int.fract (2 ^ a * x) = Int.fract (2 ^ b * x) := by
      by_contra! h
      exact Set.infinite_range_of_injective (fun a b hab ↦ by_contra fun hne ↦ h a b hne hab) hfin
    have h2 : (2 : ℝ) ^ a - 2 ^ b ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast fun h ↦ hab (Nat.pow_right_injective le_rfl h)
    rw [← Int.self_sub_floor, ← Int.self_sub_floor] at he
    have hx' : x = ((⌊2 ^ a * x⌋ : ℝ) - ⌊2 ^ b * x⌋) / (2 ^ a - 2 ^ b) := by
      rw [eq_div_iff h2]
      linear_combination he
    refine hx ⟨((⌊2 ^ a * x⌋ - ⌊2 ^ b * x⌋ : ℤ) : ℚ) / (2 ^ a - 2 ^ b), ?_⟩
    push_cast
    exact hx'.symm
  · rintro hinf ⟨q, rfl⟩
    apply hinf
    refine ((Set.finite_Ico (0 : ℤ) q.den).image fun k : ℤ ↦ (k : ℝ) / q.den).subset ?_
    rintro _ ⟨N, rfl⟩
    have hq : (2 : ℝ) ^ N * q = ((2 ^ N * q.num : ℤ) : ℝ) / (q.den : ℕ) := by
      push_cast
      rw [mul_div_assoc, ← Rat.cast_def]
    have hd : (0 : ℤ) < q.den := by exact_mod_cast q.pos
    simp only [hq, Int.fract_div_intCast_eq_div_intCast_mod]
    exact ⟨_, ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩, rfl⟩

/-- The prime series is irrational exactly when the prime tails take infinitely many fractional
parts. -/
theorem irrational_primeSeries_iff_primeTail :
    Irrational primeSeries ↔ (Set.range fun N ↦ Int.fract (primeTail N)).Infinite := by
  simp only [fract_primeTail]
  exact irrational_iff_infinite_range_fract _

/-- The prime series is irrational exactly when the gap tails take infinitely many fractional
parts. -/
theorem irrational_primeSeries_iff_gapTail :
    Irrational primeSeries ↔ (Set.range fun N ↦ Int.fract (gapTail N)).Infinite := by
  simp only [fract_gapTail]
  exact irrational_primeSeries_iff_primeTail

/-- Values approaching an integer arbitrarily closely from below have infinitely many fractional
parts. -/
theorem infinite_range_fract_of_below {t : ℕ → ℝ} (k : ℤ)
    (h : ∀ ε > 0, ∃ N, (k : ℝ) - ε < t N ∧ t N < k) :
    (Set.range fun N ↦ Int.fract (t N)).Infinite := by
  intro hfin
  obtain ⟨N₀, -⟩ := h 1 one_pos
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := Set.exists_max_image _ id hfin ⟨_, N₀, rfl⟩
  obtain ⟨N, hlo, hhi⟩ := h (1 - Int.fract (t M)) (sub_pos.mpr (Int.fract_lt_one _))
  have hfl : ⌊t N⌋ = k - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [Int.fract_nonneg (t M)]
  have := hM _ ⟨N, rfl⟩
  dsimp only [id] at this
  rw [← Int.self_sub_floor (t N), hfl] at this
  push_cast at this
  linarith

/-- Values approaching an integer arbitrarily closely from above have infinitely many fractional
parts. -/
theorem infinite_range_fract_of_above {t : ℕ → ℝ} (k : ℤ)
    (h : ∀ ε > 0, ∃ N, (k : ℝ) < t N ∧ t N < k + ε) :
    (Set.range fun N ↦ Int.fract (t N)).Infinite := by
  have hfloor {N : ℕ} {ε : ℝ} (hε : ε ≤ 1) (hlo : (k : ℝ) < t N) (hhi : t N < k + ε) :
      Int.fract (t N) = t N - k := by
    rw [← Int.self_sub_floor, show ⌊t N⌋ = k by rw [Int.floor_eq_iff]; constructor <;> linarith]
  intro hfin
  have hfin' := hfin.subset (Set.inter_subset_left (t := Set.Ioi 0))
  obtain ⟨N₀, hlo₀, hhi₀⟩ := h 1 one_pos
  have h₀ : (0 : ℝ) < Int.fract (t N₀) := by rw [hfloor le_rfl hlo₀ hhi₀]; linarith
  obtain ⟨_, ⟨⟨M, rfl⟩, hMpos⟩, hM⟩ := Set.exists_min_image _ id hfin' ⟨_, ⟨N₀, rfl⟩, h₀⟩
  have hMpos' : (0 : ℝ) < Int.fract (t M) := hMpos
  obtain ⟨N, hlo, hhi⟩ := h (min (Int.fract (t M)) 1) (lt_min hMpos' one_pos)
  have hN := hfloor (min_le_right _ _) hlo hhi
  have hN₀ : (0 : ℝ) < Int.fract (t N) := by rw [hN]; linarith
  have := hM _ ⟨⟨N, rfl⟩, hN₀⟩
  dsimp only [id] at this
  rw [hN] at this
  linarith [min_le_left (Int.fract (t M)) 1]

/-- If the gap tails approach some integer arbitrarily closely from below, then the prime series
is irrational. -/
theorem irrational_primeSeries_of_gapTail_below (k : ℤ)
    (h : ∀ ε > 0, ∃ N, (k : ℝ) - ε < gapTail N ∧ gapTail N < k) : Irrational primeSeries :=
  irrational_primeSeries_iff_gapTail.mpr (infinite_range_fract_of_below k h)

/-- If the gap tails approach some integer arbitrarily closely from above, then the prime series
is irrational. -/
theorem irrational_primeSeries_of_gapTail_above (k : ℤ)
    (h : ∀ ε > 0, ∃ N, (k : ℝ) < gapTail N ∧ gapTail N < k + ε) : Irrational primeSeries :=
  irrational_primeSeries_iff_gapTail.mpr (infinite_range_fract_of_above k h)

/-- If the gap tails exceed six by arbitrarily small positive amounts, then the prime series is
irrational. -/
theorem irrational_primeSeries_of_gapTail_six
    (h : ∀ ε > 0, ∃ N, 6 < gapTail N ∧ gapTail N < 6 + ε) : Irrational primeSeries :=
  irrational_primeSeries_of_gapTail_above 6 (by exact_mod_cast h)

end RokickiConstant.ErdosTailOrbit
