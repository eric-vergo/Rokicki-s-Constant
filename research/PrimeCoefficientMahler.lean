/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientSeries
import research.MahlerAllBases
import RokickiConstantPNT.LeastNonresidue

/-! # Arithmetic progressions in the unbounded prime-coefficient stream -/

open Filter Finset PowerSeries
open scoped Topology LaurentSeries RatFunc
namespace RokickiConstant.PrimeCoefficient
open PNT

private noncomputable def indicator (q a n : ℕ) : ℕ :=
  if Nat.nth Nat.Prime n % q = a then 1 else 0

private theorem indicator_mean {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (halt : a < q) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, (indicator q a n : ℝ)) / N)
      atTop (𝓝 (1 / q.totient : ℝ)) := by
  classical
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hall := hasPrimeDensity_mod (q := 1) (a := 0) (by decide) (by decide) (by decide)
  have h := ((hasPrimeDensity_mod hq ha halt).tendsto_div hall (by norm_num)).comp inc.tendsto_atTop
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  refine h.congr fun N ↦ ?_
  have hd : primeCount (fun p ↦ p % 1 = 0) (Nat.nth Nat.Prime N) = N := by
    simp only [primeCount, Nat.mod_one, and_true, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have he : (range (Nat.nth Nat.Prime N)).filter (fun p ↦ p.Prime ∧ p % q = a) =
      ((range N).filter (fun n ↦ Nat.nth Nat.Prime n % q = a)).image (Nat.nth Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hp, hprime, hres⟩
      obtain ⟨n,rfl⟩ := Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime |>.ge hprime
      exact ⟨n,⟨inc.lt_iff_lt.mp hp,hres⟩,rfl⟩
    · rintro ⟨n,⟨hn,hr⟩,rfl⟩
      exact ⟨inc hn,Nat.prime_nth_prime n,hr⟩
  change (_ : ℝ) / (primeCount _ _ : ℕ) = _
  rw [hd]
  simp [primeCount, he, card_image_of_injective _ inc.injective, indicator, sum_boole]

private theorem odd_indicator_mean {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (halt : a < q)
    (hz : indicator q a 0 = 0) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, (indicator q a (n + 1) : ℝ)) / N)
      atTop (𝓝 (1 / q.totient : ℝ)) := by
  have hs := (indicator_mean hq ha halt).comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
  have ht := hs.mul hr
  simp only [add_zero,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (∑ n ∈ range (N + 1), (indicator q a n : ℝ)) / (N + 1 : ℕ) * _ = _
  rw [sum_range_succ', hz]
  push_cast
  field_simp
  simp

/-- For every prime p the normalized odd-prime coefficient stream modulo p has infinite
linear kernel rank in every radix, under Shiu's theorem for modulus 2p. -/
theorem not_fg_normalized {p b : ℕ} [hp : Fact p.Prime] (hb : 2 ≤ b)
    (h : ShiuHypothesis (2 * p)) :
    ¬ (Submodule.span (ZMod p) (radixKernel b fun n ↦ coeff n (normalized (ZMod p)))).FG := by
  let q := 2 * p
  have hprime := hp.out.two_le
  have hq : 4 ≤ q := by dsimp [q]; omega
  have hc : (q - 1).Coprime q := by
    have he : q = q - 1 + 1 := by omega
    exact he ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hz : indicator q (q - 1) 0 = 0 := by
    simp [indicator, Nat.nth_prime_zero_eq_two, Nat.mod_eq_of_lt (show 2 < q by omega),
      show 2 ≠ q - 1 by omega]
  have hv := odd_indicator_mean (by omega : 0 < q) hc (by omega) hz
  intro hfg
  apply not_hasBlockTransport (z := (0 : ZMod p)) (a := fun n ↦ coeff n (normalized (ZMod p)))
    _ _ (hasBlockTransport_of_radixKernel_fg _ (c := id) Function.injective_id hfg)
  · intro L
    obtain ⟨s,hs⟩ := h 1 (by simp) (L + 1)
    refine ⟨s,fun i hi ↦ ?_⟩
    have hm := hs (i + 1) (by omega)
    change Nat.nth Nat.Prime (s + (i + 1)) % q = 1 % q at hm
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hm
    simp only [normalized, coeff_mk, oddPrime, Nat.add_assoc]
    rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff', ← Nat.mod_mul_right_div_self]
    rw [show 2 * p = q from rfl, hm]
    simp
  · intro j hj
    have hpos : 0 < (1 / q.totient : ℝ) := by
      exact one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q))
    filter_upwards [eventually_exists_ne_zero_of_tendsto_mean hpos hv hb hj] with m hm
    obtain ⟨r,hr,hh⟩ := hm
    refine ⟨r,hr,?_⟩
    let x := Nat.nth Nat.Prime (j * b ^ m + r + 1)
    have hx : x % q = q - 1 := by by_contra hn; simp [indicator, x] at hn hh; tauto
    simp only [normalized, coeff_mk, oddPrime]
    change ((x / 2 : ℕ) : ZMod p) ≠ 0
    intro he
    have bad := (ZMod.natCast_eq_natCast_iff' (x / 2) 0 p).mp (by simpa using he)
    rw [← Nat.mod_mul_right_div_self, show 2 * p = q from rfl, hx] at bad
    simp only [Nat.zero_mod] at bad
    omega

end RokickiConstant.PrimeCoefficient
