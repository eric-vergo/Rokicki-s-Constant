/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.FortyTwoLeastTargets
import research.external.LeastOddPrimeRank
import research.FortyTwoSquares

/-! # The first nonsquare rank after a duplicated square test -/

open Filter Finset Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.FortyTwoNonresidue

private theorem transfer {A B : ℕ → Prop} {d : ℝ} (h : HasDensity eligible A d)
    (he : ∀ P, eligible P → (A P ↔ B P)) : HasDensity eligible B d := by
  apply h.congr'
  filter_upwards with X
  have hc : count eligible A X = count eligible B X := by
    unfold count
    congr 1
    ext P
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ and_congr_right (he P)
  rw [hc]

private def survives (n P : ℕ) : Prop := ∀ t < n, IsSquare (oddPrime t : ZMod P)
private def atom (t P : ℕ) : Prop := survives t P ∧ ¬ survives (t + 1) P

private theorem survives_mono {r t P : ℕ} (hrt : r ≤ t) (ht : survives t P) : survives r P :=
  fun i hi ↦ ht i (hi.trans_le hrt)

private theorem atom_iff {t P : ℕ} :
    atom t P ↔ survives t P ∧ ¬ IsSquare (oddPrime t : ZMod P) := by
  unfold atom survives
  rw [Nat.forall_lt_succ_right]
  tauto

private theorem oddPrime_two : oddPrime 2 = 7 := Nat.nth_prime_three_eq_seven

private theorem least_iff {P t : ℕ} (h : eligible P) :
    atom t P ↔ leastKthPowerNonresidue 2 P = oddPrime t := by
  have he : Eligible 2 P := ⟨h.1, by have := h.2.1; exact show P % 2 = 1 by omega⟩
  have htwo : ∃ a : ZMod P, a ^ 2 = 2 := by
    obtain ⟨x, hx⟩ := h.2.2
    exact ⟨x ^ 21, by rw [← pow_mul]; exact hx⟩
  have H := GoodPrimeBridge.kthPowerResiduePattern_iff_leastKthPowerNonresidue
    (j := t + 1) (by decide : 2 ≤ 2) he
  rw [atom_iff]
  refine Iff.trans ?_ H
  have hs (q : ℕ) : IsSquare (q : ZMod P) ↔ ∃ x : ZMod P, x ^ 2 = q :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, (pow_two _).trans hx.symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, hx.symm.trans (pow_two _)⟩⟩
  rw [hs]
  constructor
  · rintro ⟨hpre, hn⟩
    refine ⟨?_, hn⟩
    rintro (_ | i) hi
    · simpa [rationalPrime, Nat.nth_prime_zero_eq_two] using htwo
    · exact (hs _).mp (hpre i (by omega))
  · exact fun ⟨hpre, hn⟩ ↦ ⟨fun i hi ↦ (hs _).mpr (hpre (i + 1) (by omega)), hn⟩

/-- The test at seven cannot give the first failure because the test at three came first. -/
theorem least_ne_seven (P : ℕ) (h : eligible P) : leastKthPowerNonresidue 2 P ≠ 7 := by
  rw [Ne, ← oddPrime_two, ← least_iff h, atom_iff]
  rintro ⟨hpre, hn⟩
  have hs := hpre 0 (by decide)
  rw [oddPrime_zero] at hs
  rw [oddPrime_two] at hn
  exact hn ((three_iff_seven h.1 h.2.1).mp hs)

/-- Survival through n tests has one fewer independent coordinate once seven occurs. -/
noncomputable def tailMass (n : ℕ) : ℝ :=
  if 2 < n then 2 * (1 / 2 : ℝ) ^ n else (1 / 2 : ℝ) ^ n

private theorem tail_density (H : independentSquareLaw) (n : ℕ) :
    HasDensity eligible (survives n) (tailMass n) := by
  let S := (range n).image oddPrime
  have hS : S.card = n := (card_image_of_injective _ oddPrime_strictMono.injective).trans
    (card_range n)
  have he : 7 ∈ S ↔ 2 < n := by
    rw [← oddPrime_two]
    simp [S, oddPrime_strictMono.injective.eq_iff]
  have hT (q : ℕ) (hq : q ∈ S.erase 7) : q.Prime ∧ q ≠ 2 ∧ q ≠ 7 := by
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    have h := oddPrime_strictMono.monotone (Nat.zero_le i)
    rw [oddPrime_zero] at h
    exact ⟨prime_oddPrime i, by omega, hne⟩
  have hd := H _ hT (fun _ ↦ True)
  simp only [iff_true] at hd
  have hm : (1 / 2 : ℝ) ^ (S.erase 7).card = tailMass n := by
    unfold tailMass
    split
    next hn =>
      rw [← hS, ← card_erase_add_one (he.mpr hn), pow_succ]
      ring
    next hn => rw [erase_eq_of_notMem (mt he.mp hn), hS]
  rw [hm] at hd
  apply transfer hd
  intro P hP
  constructor
  · intro h i hi
    have hmem : oddPrime i ∈ S := mem_image_of_mem _ (mem_range.mpr hi)
    by_cases h7 : oddPrime i = 7
    · have hi2 := he.mp (h7 ▸ hmem)
      have h3 : 3 ∈ S := oddPrime_zero ▸ mem_image_of_mem oddPrime (mem_range.mpr
        (by omega : 0 < n))
      rw [h7, Nat.cast_ofNat, ← three_iff_seven hP.1 hP.2.1]
      exact h 3 (mem_erase.mpr ⟨by decide, h3⟩)
    · exact h _ (mem_erase.mpr ⟨h7, hmem⟩)
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_of_mem_erase hq)
    exact h i (mem_range.mp hi)

/-- The first failure loses all mass at seven and gains a factor of two at later primes. -/
noncomputable def rankMass (t : ℕ) : ℝ := tailMass t - tailMass (t + 1)

theorem rankMass_late (t : ℕ) (ht : 2 < t) : rankMass t = (1 / 2 : ℝ) ^ t := by
  simp only [rankMass, tailMass, if_pos ht, if_pos (by omega : 2 < t + 1), pow_succ]
  ring

private theorem mass_summable : Summable rankMass := by
  apply (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 2] with t ht
  exact (rankMass_late t ht).symm

private theorem atom_density (H : independentSquareLaw) (t : ℕ) :
    HasDensity eligible (atom t) (rankMass t) :=
  density_diff eligible (fun _ ↦ survives_mono (Nat.le_succ _))
    (tail_density H t) (tail_density H (t + 1))

theorem least_density (H : independentSquareLaw) (t : ℕ) :
    HasDensity eligible (fun P ↦ leastKthPowerNonresidue 2 P = oddPrime t) (rankMass t) :=
  transfer (atom_density H t) fun _ h ↦ least_iff h

private theorem class_sum :
    (∑' t, if oddPrime t % 4 = 3 then rankMass t else 0) =
      2 * Real.rokickiConstant - 3 / 4 := by
  let f (t : ℕ) := if oddPrime t % 4 = 3 then rankMass t else 0
  let g (t : ℕ) := (Real.rokickiDigit t : ℝ) / 2 ^ (t + 1)
  have hg : Summable g := Real.summable_rokickiDigit_div_two_pow
  have he (t : ℕ) : f (t + 3) = 2 * g (t + 3) := by
    simp only [f, g, rankMass_late _ (by omega : 2 < t + 3), Real.rokickiDigit, oddPrime]
    split <;> simp [pow_succ]
    ring
  have hf : Summable f := (hg.mul_left 2).congr_cofinite (by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 3] with t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa [Nat.add_comm] using (he u).symm)
  change ∑' t, f t = 2 * (∑' t, g t) - 3 / 4
  rw [← hf.sum_add_tsum_nat_add 3, ← hg.sum_add_tsum_nat_add 3, tsum_congr he, tsum_mul_left]
  have h1 : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
  have hfs : ∑ t ∈ range 3, f t = 1 / 2 := by
    norm_num [Finset.sum_range_succ, f, oddPrime_zero, h1, oddPrime_two, rankMass, tailMass]
  have hgs : ∑ t ∈ range 3, g t = 5 / 8 := by
    norm_num [Finset.sum_range_succ, g, Real.rokickiDigit, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  rw [hfs, hgs]
  ring

/-- From equidistribution of all finite assignments to the genuine least-nonsquare law. -/
theorem leastSquareLaw_of_independent (H : independentSquareLaw) : leastSquareLaw := by
  have h1 : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
  refine ⟨?_, ?_, least_ne_seven, ?_⟩
  · convert least_density H 0 using 1
    · rw [oddPrime_zero]
    · norm_num [rankMass, tailMass]
  · convert least_density H 1 using 1
    · rw [h1]
    · norm_num [rankMass, tailMass]
  rw [← class_sum]
  have hlim : Tendsto tailMass atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 2] with t ht
    simp [tailMass, ht]
  have hpos (t : ℕ) : 0 ≤ rankMass t := by
    by_cases ht : 2 < t
    · rw [rankMass_late _ ht]; positivity
    · interval_cases t <;> norm_num [rankMass, tailMass]
  have hd := density_rank_union eligible
    (atom := atom) (survivor := survives)
    (fun hr ht hlt ↦ hr.2 (survives_mono hlt ht.1))
    (fun hle ht ↦ survives_mono hle ht.1) (atom_density H) (tail_density H)
    hlim hpos mass_summable (fun t ↦ oddPrime t % 4 = 3)
  apply transfer hd
  intro P hP
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [DyadicNonresidue.classThree, (least_iff hP).mp h]
  · intro h
    have he : Eligible 2 P := ⟨hP.1, by have := hP.2.1; exact show P % 2 = 1 by omega⟩
    obtain ⟨x, hx⟩ := hP.2.2
    obtain ⟨t, ht⟩ := PrimePowerRanks.exists_odd_rank (by decide : 2 ≤ 2) he
      ⟨x ^ 21, by rw [← pow_mul]; exact hx⟩
    exact ⟨t, by rwa [← ht], (least_iff hP).mpr ht⟩

end RokickiConstant.FortyTwoNonresidue
