/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Codex (OpenAI)
-/
import RokickiConstant.General.ResidueRuns
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.FiniteErrorSample
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-! # The first error mean below one half

The prime table covers the odd primes below 26862. Each block stores its length and its
binary digits as an integer, so leading zeros are retained. Lean checks all blocks with
trial division by the primes through 163. Three digits after each prefix determine the
sign of the centered sum for every sample considered here.
-/

namespace RokickiConstant.FirstMeanCrossing

open Finset

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163]

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p ↦ n == p || n % p != 0)

private def chunk (i : ℕ) : List ℕ :=
  ((List.range' (512 * i) (min 512 (26862 - 512 * i))).filter
    (fun n ↦ decide (2 < n) && primeTest n)).map (fun p ↦ p % 4 / 2)

private def packed : Array (ℕ × ℕ) := #[
  (96, 55491415955767386305099553022), (75, 12592700018144614255458), (70, 787613856111852418767), (67, 91741008503137015413),
  (66, 22358621214892006586), (64, 13940458418460006113), (63, 7263764886663165101), (62, 1401241029527968422),
  (59, 514723901497758621), (62, 962992460234338101), (54, 13001268335926691), (62, 3216184336443716933),
  (56, 58030938078616220), (59, 336140233738697931), (57, 50899220727678424), (55, 17320098671530351),
  (56, 23417560685751489), (58, 200961288770545934), (57, 54858299482807058), (55, 14902495611155907),
  (56, 62005001562717145), (52, 1360861316540956), (47, 66296020172839), (60, 454277844337629096),
  (57, 25193365084877419), (54, 2316906239880476), (53, 3827015925205683), (48, 91696098329931),
  (58, 94476175645710279), (55, 31165801678138069), (54, 1823223710716627), (52, 663356018566308),
  (48, 165108714414014), (54, 6450322938963160), (51, 1043682106093293), (57, 48568775574329457),
  (44, 7737793808857), (51, 1840946382673713), (52, 1492493247468209), (55, 14281101637208309),
  (48, 217416331303741), (53, 2789898386764635), (53, 1348624788419146), (51, 1959762560239685),
  (54, 12146755181890149), (47, 16347027905418), (58, 57866579946932340), (49, 400311826471063),
  (44, 8625979583777), (49, 170231458030982), (52, 1243063748773391), (48, 76221739617314),
  (28, 154479236)]

private def unpack (v : ℕ × ℕ) : List ℕ :=
  (List.range v.1).map (fun j ↦ v.2 / 2 ^ (v.1 - 1 - j) % 2)

private def chunkData (i : ℕ) : List ℕ := unpack (packed[i]?.getD (0, 0))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem chunk_eq (j : Fin 53) : chunk j = chunkData j := by fin_cases j <;> decide +kernel
private theorem smallPrimes_eq : smallPrimes = (List.range 164).filter (fun p ↦ decide p.Prime) := by
  decide +kernel

private theorem primeTest_iff (n : ℕ) (hn : n < 164 ^ 2) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (n := n) (by omega) hnp
    have hlt : n.minFac < 164 := by
      by_contra! h
      exact (not_le_of_gt hn) ((Nat.pow_le_pow_left h 2).trans hsq)
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hmem : n.minFac ∈ smallPrimes := by simp [smallPrimes_eq, hlt, hp]
    rcases hall _ hmem with h | h
    · exact hnp (h.symm ▸ hp)
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun p hmem ↦ ?_⟩
    rw [smallPrimes_eq, List.mem_filter] at hmem
    have hpp : p.Prime := of_decide_eq_true hmem.2
    by_cases hd : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpp hp).1 hd).symm
    · exact Or.inr (fun h0 ↦ hd (Nat.dvd_of_mod_eq_zero h0))

private def margins (lead : ℤ) : List ℕ → List ℤ
  | a :: b :: c :: d :: t =>
    let newLead := lead + 2 * (a : ℤ) - 1
    (8 * newLead + 2 * ((4 * b + 2 * c + d : ℕ) - (5 : ℤ))) ::
      margins newLead (b :: c :: d :: t)
  | _ => []

private def crossing (values : List ℤ) : Bool :=
  values.length == 2942 && (values.take 2941).all (2 ≤ ·) && values.getLast? == some (-2)
set_option maxRecDepth 16000 in
private theorem ledger : crossing (margins 0 ((List.range 53).flatMap chunkData)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem size : ((List.range 53).flatMap chunkData).length = 2945 := by decide +kernel

private theorem range_blocks (n : ℕ) :
    (List.range n).flatMap (fun i ↦ List.range' (512 * i) (min 512 (26862 - 512 * i))) =
      List.range (min (512 * n) 26862) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    by_cases h : 512 * n ≤ 26862
    · rw [min_eq_left h, List.range_eq_range', List.range_eq_range']
      have := List.range'_append_1 (s := 0) (m := 512 * n) (n := min 512 (26862 - 512 * n))
      simp only [Nat.zero_add] at this
      rw [this]
      exact congrArg (List.range' 0 ·) (by omega)
    · simp [Nat.sub_eq_zero_of_le (by omega : 26862 ≤ 512 * n), min_eq_right (by omega : 26862 ≤ 512 * n),
          min_eq_right (by omega : 26862 ≤ 512 * (n + 1))]

private abbrev eligible (p : ℕ) := p.Prime ∧ p.Coprime 4

private theorem filter_nth (M : ℕ) : (List.range M).filter (fun p ↦ decide (eligible p)) =
    (List.range (Nat.count eligible M)).map (Nat.nth eligible) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, ih, Nat.count_succ]
    by_cases hp : eligible M
    · rw [ite_eq_left hp, List.range_succ, List.map_append]
      simp only [List.filter_cons, decide_eq_true hp, List.filter_nil, List.map_cons, List.map_nil,
        Nat.nth_count hp]
      rfl
    · rw [ite_eq_right hp, Nat.add_zero]
      simp only [List.filter_cons, decide_eq_false hp, Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil]

private theorem nth_bit (j : ℕ) :
    Nat.nth eligible j % 4 / 2 = Real.rokickiDigit j := by
  change coprimePrime 4 j % 4 / 2 = _
  rw [coprimePrime_four]
  rcases oddPrime_mod_four j with h | h
  · rw [h, Real.rokickiDigit_eq_zero_iff.mpr h]
  · rw [h, Real.rokickiDigit_eq_one_iff.mpr h]

private theorem eligible_test {p : ℕ} (hp : p < 26862) :
    (decide (2 < p) && primeTest p) = decide (eligible p) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq, primeTest_iff p (by omega), decide_eq_true_eq]
  constructor
  · rintro ⟨hgt, h⟩
    exact ⟨h, ((Nat.coprime_primes h Nat.prime_two).2 (by omega)).pow_right 2⟩
  · rintro ⟨h, hc⟩
    have hne : p ≠ 2 := (Nat.coprime_primes h Nat.prime_two).1
      ((Nat.coprime_pow_right_iff (by decide : 0 < 2) p 2).1 hc)
    exact ⟨by have := h.two_le; omega, h⟩

private theorem table_eq : (List.range 53).flatMap chunkData =
    (List.range (Nat.count eligible 26862)).map Real.rokickiDigit := by
  have hc : (List.range 53).flatMap chunkData = (List.range 53).flatMap chunk :=
    List.flatMap_congr fun i hi ↦ (chunk_eq ⟨i, List.mem_range.mp hi⟩).symm
  rw [hc]
  let f := fun i ↦ List.range' (512 * i) (min 512 (26862 - 512 * i))
  change ((List.range 53).flatMap (fun i ↦ ((f i).filter _).map _)) = _
  rw [← List.map_flatMap, ← List.filter_flatMap, range_blocks]
  change ((List.range 26862).filter _).map _ = _
  have hfilter := List.filter_congr (l := List.range 26862) fun p hp ↦ eligible_test (List.mem_range.mp hp)
  rw [hfilter, filter_nth, List.map_map]
  exact List.map_congr_left fun j _ ↦ nth_bit j

private theorem prime_prefix_eq : (List.range 2945).map Real.rokickiDigit = (List.range 53).flatMap chunkData := by
  have hlen := congrArg List.length table_eq
  rw [size, List.length_map, List.length_range] at hlen
  rw [table_eq, ← hlen]

private theorem eligibility_at_crossing : eligible 26833 := by
  have h : (decide (2 < 26833) && primeTest 26833) = true := by decide +kernel
  exact of_decide_eq_true ((eligible_test (p := 26833) (by decide)).symm.trans h)

private theorem terminal_count : Nat.count (fun j ↦ eligible (26833 + j)) 29 = 4 := by
  have h := List.filter_congr (l := List.range 29) fun j hj ↦
    eligible_test (p := 26833 + j) (by have := List.mem_range.mp hj; omega)
  have hc : ((List.range 29).filter (fun j ↦ decide (2 < 26833 + j) && primeTest (26833 + j))).length = 4 := by decide +kernel
  exact (List.countP_eq_length_filter ..).trans ((congrArg List.length h.symm).trans hc)

attribute [local irreducible] Nat.count

private theorem count_finish {p : ℕ → Prop} [DecidablePred p] (a b c k l : ℕ)
    (hm : a + b = c) (h : k + l = Nat.count p c)
    (hl : Nat.count (fun j ↦ p (a + j)) b = l) : Nat.count p a = k := by
  rw [← hm, Nat.count_add, hl] at h
  omega

private theorem total_count : 2945 = Nat.count eligible 26862 := by
  have hlen := congrArg List.length table_eq
  simpa only [size, List.length_map, List.length_range] using hlen

private theorem count_at_crossing : Nat.count eligible 26833 = 2941 :=
  count_finish 26833 29 26862 2941 4 rfl total_count terminal_count

private theorem oddPrime_at_count (n p : ℕ) (hc : Nat.count eligible p = n)
    (hp : eligible p) : oddPrime n = p := by
  rw [← coprimePrime_four]
  change Nat.nth eligible n = p
  rw [← hc]
  exact Nat.nth_count hp

/-- The last prime included in the sample at the first crossing, indexed from zero. -/
theorem crossing_prime : oddPrime 2941 = 26833 :=
  oddPrime_at_count 2941 26833 count_at_crossing eligibility_at_crossing

private noncomputable def lead (n : ℕ) : ℤ :=
  ∑ j ∈ range n, (2 * (Real.rokickiDigit j : ℤ) - 1)

private noncomputable def window (n : ℕ) : ℕ :=
  4 * Real.rokickiDigit n + 2 * Real.rokickiDigit (n + 1) + Real.rokickiDigit (n + 2)

private noncomputable def margin (n : ℕ) : ℤ := 8 * lead n + 2 * ((window n : ℤ) - 5)

private theorem margins_range (s k : ℕ) :
    margins (lead s) ((List.range' s (k + 3)).map Real.rokickiDigit) =
      (List.range' (s + 1) k).map margin := by
  induction k generalizing s with
  | zero => simp [List.range'_succ, margins]
  | succ k ih =>
    have hs : lead s + 2 * (Real.rokickiDigit s : ℤ) - 1 = lead (s + 1) := by
      rw [lead, lead, sum_range_succ]; ring
    rw [List.range'_succ (s := s + 1) (n := k), List.map_cons, ← ih]
    simp only [List.range'_succ, List.map_cons, margins, ← hs]
    congr 1
    simp [margin, window, ← hs]

private theorem window_bounds (n : ℕ) :
    (window n : ℝ) < 8 * binaryTail Real.rokickiDigit n ∧
      8 * binaryTail Real.rokickiDigit n < window n + 1 := by
  have he := two_pow_mul_binaryTail Real.rokickiDigit_le_one n 3
  simp [Finset.sum_range_succ, window] at he ⊢
  have hlo := Real.binaryTail_rokickiDigit_pos (n + 3)
  have hhi := Real.binaryTail_rokickiDigit_lt_one (n + 3)
  constructor <;> linarith

private theorem window_zero : window 0 = 5 := by
  have h (k : ℕ) : Real.rokickiDigit k = if Nat.nth Nat.Prime (k + 1) % 4 = 3 then 1 else 0 := rfl
  simp [window, h, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

private theorem lead_cast (n : ℕ) :
    (lead n : ℝ) = 2 * (∑ j ∈ range n, (Real.rokickiDigit j : ℝ)) - n := by
  simp [lead, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem signed_bounds (n : ℕ) :
    (margin n : ℝ) - 2 < 16 * ((∑ j ∈ range n, binaryTail Real.rokickiDigit j) - n / 2) ∧
    16 * ((∑ j ∈ range n, binaryTail Real.rokickiDigit j) - n / 2) < (margin n : ℝ) + 2 := by
  obtain ⟨ha, hb⟩ := window_bounds n
  obtain ⟨hc, hd⟩ := window_bounds 0
  rw [window_zero] at hc hd
  norm_num only [Nat.cast_ofNat] at hc hd
  rw [sum_range_binaryTail Real.rokickiDigit_le_one, margin]
  push_cast
  rw [lead_cast]
  constructor <;> linarith

private theorem computed_margins : crossing ((List.range' 1 2942).map margin) = true := by
  rw [← margins_range 0 2942, ← List.range_eq_range']
  change crossing (margins 0 ((List.range 2945).map Real.rokickiDigit)) = true
  rw [prime_prefix_eq]
  exact ledger

private theorem sign_cert (n : ℕ) (hn : n ∈ Set.Ico 1 2942) : 2 ≤ margin n := by
  have h := computed_margins
  simp only [crossing, Bool.and_eq_true] at h
  have hh := h.1.2
  simp only [← List.map_take, List.take_range'_of_length_ge (by decide : 2942 ≥ 2941),
    List.all_eq_true] at hh
  have hm : margin n ∈ (List.range' 1 2941).map margin :=
    List.mem_map_of_mem (by rw [List.mem_range'_1]; exact ⟨hn.1, hn.2⟩)
  exact of_decide_eq_true (hh _ hm)

private theorem last_cert : margin 2942 = -2 := by
  have h := computed_margins
  simp only [crossing, Bool.and_eq_true, beq_iff_eq, List.getLast?_map, List.getLast?_range'] at h
  exact Option.some.inj h.2

/-- Mean of the first `n` normalized errors, starting with the untruncated value. -/
noncomputable def errorMean (n : ℕ) : ℝ :=
  (∑ j ∈ range n, Int.fract (2 ^ j * Real.rokickiConstant)) / n

private theorem mean_eq (n : ℕ) :
    errorMean n = (∑ j ∈ range n, binaryTail Real.rokickiDigit j) / n := by
  simp only [errorMean, Real.fract_two_pow_mul_rokickiConstant]

private theorem mean_lt_half_of_margin (n : ℕ) (hn : 0 < n) (hm : margin n = -2) :
    errorMean n < 1 / 2 := by
  rw [mean_eq]
  have h := (signed_bounds n).2
  rw [hm] at h
  norm_num only [Int.cast_neg, Int.cast_ofNat] at h
  apply (div_lt_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
  linarith

attribute [local irreducible] errorMean margin

set_option maxRecDepth 6000 in
/-- All earlier nonempty samples have mean above one half. The 2942nd has mean below it. -/
theorem first_mean_crossing :
    (∀ n ∈ Set.Ico 1 2942, 1 / 2 < errorMean n) ∧ errorMean 2942 < 1 / 2 := by
  constructor
  · intro n hn
    rw [mean_eq]
    have hp : 0 < (n : ℝ) := by exact_mod_cast (hn.1 : 1 ≤ n)
    apply (lt_div_iff₀ hp).2
    have h : (2 : ℝ) ≤ margin n := by exact_mod_cast sign_cert n hn
    linarith [(signed_bounds n).1]
  · exact mean_lt_half_of_margin 2942 (by decide) last_cert

#print axioms crossing_prime
#print axioms first_mean_crossing

end RokickiConstant.FirstMeanCrossing
