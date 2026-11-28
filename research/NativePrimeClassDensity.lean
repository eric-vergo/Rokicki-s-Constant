/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.DigitDensity
import RokickiConstant.General.ResidueRuns

/-! # Density of each reduced class along the native coprime-prime enumeration -/

open Filter Finset Topology

namespace RokickiConstant.PNT

variable {q : ℕ} [NeZero q]

private theorem nativeClassCount_eq (u : (ZMod q)ˣ) (n : ℕ) :
    ((range n).filter fun i ↦ coprimePrimeUnit q i = u).card =
      classCount q (u : ZMod q).val (coprimePrime q n) := by
  classical
  unfold classCount
  have eqmod (i : ℕ) : coprimePrimeUnit q i = u ↔ coprimePrime q i % q = (u : ZMod q).val := by
    rw [Units.ext_iff, coe_coprimePrimeUnit, ← (ZMod.val_injective q).eq_iff, ZMod.val_natCast]
  apply card_bij (fun i _ ↦ coprimePrime q i)
  · intro i hi
    have ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((coprimePrime_strictMono (NeZero.ne q)) (mem_range.mp hi)),
      prime_coprimePrime (NeZero.ne q) _, (eqmod i).mp he⟩
  · intro i _ j _ he
    exact (coprimePrime_strictMono (NeZero.ne q)).injective he
  · intro p hp
    obtain ⟨hlt, hp, hmod⟩ := mem_filter.mp hp
    have hcop : p.Coprime q := by
      rw [Nat.Coprime, Nat.gcd_comm p q, Nat.gcd_rec, hmod]
      exact ZMod.val_coe_unit_coprime u
    let i := Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) p
    have he : coprimePrime q i = p := Nat.nth_count ⟨hp, hcop⟩
    refine ⟨i, mem_filter.mpr ⟨mem_range.mpr ?_, (eqmod i).mpr (by rwa [he])⟩, he⟩
    exact (coprimePrime_strictMono (NeZero.ne q)).lt_iff_lt.mp (he ▸ mem_range.mp hlt)

/-- Each reduced class occurs with density 1/φ(q) in the index of the primes coprime to q. -/
theorem tendsto_coprimePrimeUnit_class_mean (u : (ZMod q)ˣ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, (if coprimePrimeUnit q i = u then (1 : ℝ) else 0)) / n)
      atTop (𝓝 (1 / q.totient)) := by
  classical
  let c (x : (ZMod q)ˣ) (n : ℕ) := ((range n).filter fun i ↦ coprimePrimeUnit q i = x).card
  let p := coprimePrime q
  have h (x : (ZMod q)ˣ) : Tendsto (fun n : ℕ ↦ (c x n : ℝ) * Real.log (p n) / p n)
      atTop (𝓝 (1 / q.totient)) := by
    simp only [c, nativeClassCount_eq, p]
    exact
      (tendsto_classCount_mul_log_div (NeZero.pos q) (ZMod.val_coe_unit_coprime x)
        (ZMod.val_lt _)).comp (coprimePrime_strictMono (NeZero.ne q)).tendsto_atTop
  have hsum (n : ℕ) : ∑ x, c x n = n := by
    simp only [c, card_filter]
    rw [sum_comm]
    simp
  have ht := tendsto_finsetSum Finset.univ fun x _ ↦ h x
  have hcard : Fintype.card ((ZMod q)ˣ) = q.totient := ZMod.card_units_eq_totient q
  have htot : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (p n) / p n) atTop (𝓝 1) := by
    convert ht using 1
    · funext n
      rw [← sum_div, ← sum_mul, ← Nat.cast_sum, hsum]
    · simp [hcard, (Nat.totient_pos.mpr (NeZero.pos q)).ne']
  have hr := (h u).div htot one_ne_zero
  simp only [div_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 1 < (p n : ℝ) := by exact_mod_cast (prime_coprimePrime (NeZero.ne q) n).one_lt
  have hl := Real.log_pos hp
  have hsumone : (∑ i ∈ range n, if coprimePrimeUnit q i = u then (1 : ℝ) else 0) = c u n := by
    simp [c]
  rw [hsumone]
  simp only [Pi.div_apply]
  field_simp

end RokickiConstant.PNT
