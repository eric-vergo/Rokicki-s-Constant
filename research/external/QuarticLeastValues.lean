/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarticSplittingLaw
import research.external.CrossBaseBias

/-! # Bias reversal for the genuine least nonresidues modulo the same primes -/

open Filter Erdos980
open scoped Topology
namespace RokickiConstant.QuarticNonresidue

private def atom (k t P : ℕ) : Prop :=
  (∀ i : Fin t, (¬ P ∣ oddPrime i) ∧ ∃ a : ZMod P, a^k = oddPrime i) ∧
    (¬ P ∣ oddPrime t) ∧ ¬ ∃ a : ZMod P, a^k = oddPrime t

private theorem atom_iff {k t P : ℕ} (hk : 2 ≤ k) (hP : Erdos980.Eligible k P)
    (htwo : ∃ a : ZMod P, a^k = 2) :
    atom k t P ↔ leastKthPowerNonresidue k P = oddPrime t := by
  have H := GoodPrimeBridge.kthPowerResiduePattern_iff_leastKthPowerNonresidue
    (j := t+1) hk hP
  constructor
  · rintro ⟨hpre,_,hfail⟩
    apply H.mp
    refine ⟨?_,hfail⟩
    rintro (i|i) hi
    · simpa [rationalPrime,Nat.nth_prime_zero_eq_two] using htwo
    · exact (hpre ⟨i,by omega⟩).2
  · intro he
    have hp := leastKthPowerNonresidue_lt hk hP
    rw [he] at hp
    obtain ⟨hs,hn⟩ := H.mpr he
    refine ⟨fun i ↦ ⟨?_,hs (i.val+1) (by have := i.isLt; omega)⟩,?_,hn⟩
    · exact Nat.not_dvd_of_pos_of_lt (oddPrime_pos _) ((oddPrime_strictMono i.isLt).trans hp)
    · exact Nat.not_dvd_of_pos_of_lt (oddPrime_pos _) hp

private theorem two_square {P : ℕ} (h : Eligible P) : ∃ a : ZMod P, a^2=2 := by
  obtain ⟨a,ha⟩ := h.2.2
  exact ⟨a^2,by simpa [← pow_mul] using ha⟩

private theorem eligible_two {P : ℕ} (h : Eligible P) : Erdos980.Eligible 2 P := by
  refine ⟨h.1,?_⟩
  change P%2 = 1
  have := h.2.1
  omega

private theorem quadratic_value {P t : ℕ} (h : Eligible P) :
    quadraticAt t P ↔ leastKthPowerNonresidue 2 P = oddPrime t :=
  (quadraticAt_iff _ _).trans (atom_iff (by decide) (eligible_two h) (two_square h))

private theorem coincidence_value {P t : ℕ} (h : Eligible P) :
    coincidenceAt t P ↔ leastKthPowerNonresidue 4 P = oddPrime t ∧
      leastKthPowerNonresidue 2 P = oddPrime t := by
  have h4 : Erdos980.Eligible 4 P := ⟨h.1,h.2.1⟩
  rw [← atom_iff (by decide) h4 h.2.2, ← quadratic_value h,quadraticAt_iff]
  unfold coincidenceAt
  rw [Fin.forall_fin_succ']
  simp only [Fin.castSucc_ne_last,ite_false,ite_true,Fin.val_castSucc,Fin.val_last]
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨⟨hs,ht.1,?_⟩,⟨?_,ht⟩⟩
    · rintro ⟨a,ha⟩
      exact ht.2 ⟨a^2,by simpa [← pow_mul] using ha⟩
    · intro i
      obtain ⟨hu,a,ha⟩ := hs i
      exact ⟨hu,a^2,by simpa [← pow_mul] using ha⟩
  · rintro ⟨hf,hs⟩
    exact ⟨hf.1,hs.2⟩

private theorem exists_odd_rank {P : ℕ} (h : Eligible P) :
    ∃ t, leastKthPowerNonresidue 2 P = oddPrime t := by
  let m := leastKthPowerNonresidue 2 P
  have hp := leastKthPowerNonresidue_prime (by decide) (eligible_two h)
  have hm : m ≠ 2 := by
    intro he
    have hs := (leastKthPowerNonresidue_spec (by decide) (eligible_two h)).2
    change leastKthPowerNonresidue 2 P = 2 at he
    exact hs (by rw [he]; exact two_square h)
  have H : Nat.nth Nat.Prime (Nat.count Nat.Prime m) = m := Nat.nth_count hp
  cases e : Nat.count Nat.Prime m with
  | zero => rw [e,Nat.nth_prime_zero_eq_two] at H; exact (hm H.symm).elim
  | succ t => exact ⟨t,by rw [e] at H; exact H.symm⟩

private theorem ordered_values {P : ℕ} (h : Eligible P) :
    leastKthPowerNonresidue 4 P ≤ leastKthPowerNonresidue 2 P := by
  have ht := leastKthPowerNonresidue_spec (by decide) (eligible_two h)
  apply leastKthPowerNonresidue_minimal (by decide) (show Erdos980.Eligible 4 P from ⟨h.1,h.2.1⟩)
  refine ⟨ht.1,?_⟩
  rintro ⟨a,ha⟩
  exact ht.2 ⟨a^2,by simpa [← pow_mul] using ha⟩

private theorem distinct_iff {P : ℕ} (h : Eligible P) : distinctFailures P ↔
    leastKthPowerNonresidue 4 P < leastKthPowerNonresidue 2 P := by
  obtain ⟨t,ht⟩ := exists_odd_rank h
  constructor
  · rintro ⟨_,hne⟩
    refine lt_of_le_of_ne (ordered_values h) ?_
    intro e
    exact hne ⟨t,(coincidence_value h).mpr ⟨e.trans ht,ht⟩⟩
  · intro he
    refine ⟨⟨t,(quadratic_value h).mpr ht⟩,?_⟩
    rintro ⟨s,hs⟩
    obtain ⟨hl,hr⟩ := (coincidence_value h).mp hs
    exact he.ne (hl.trans hr.symm)

private theorem class_iff {P : ℕ} (h : Eligible P) :
    (∃ t, oddPrime t % 4 = 3 ∧ quadraticAt t P) ↔ leastKthPowerNonresidue 2 P % 4 = 3 := by
  obtain ⟨t,ht⟩ := exists_odd_rank h
  constructor
  · rintro ⟨s,hs,hq⟩
    rwa [(quadratic_value h).mp hq]
  · intro H
    exact ⟨t,ht ▸ H,(quadratic_value h).mpr ht⟩

private theorem count_congr {A B : ℕ → Prop} (H : ∀ P, Eligible P → (A P ↔ B P)) (X : ℕ) :
    count A X = count B X := by
  classical
  unfold count
  congr 1
  ext P
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx,he,ha⟩
    exact ⟨hx,he,(H P he).mp ha⟩
  · rintro ⟨hx,he,hb⟩
    exact ⟨hx,he,(H P he).mpr hb⟩

/-- Closed relative limit for the genuine least nonsquare among prime moduli for
which the least nonfourth power is strictly smaller. -/
theorem leastValues_strict_class_three :
    Tendsto (fun X ↦ (count (fun P ↦ leastKthPowerNonresidue 2 P % 4 = 3 ∧
          leastKthPowerNonresidue 4 P < leastKthPowerNonresidue 2 P) X : ℝ) /
        count (fun P ↦ leastKthPowerNonresidue 4 P < leastKthPowerNonresidue 2 P) X)
      atTop (𝓝 (3 * (Real.rokickiConstant - 2 * Real.rokickiConstantBase 4))) := by
  apply strictClassThreeLimit.congr'
  filter_upwards with X
  rw [count_congr (A := strictClassThree) (fun P h ↦ (class_iff h).and (distinct_iff h)) X,
    count_congr (fun P h ↦ distinct_iff h) X]

/-- One third of the eligible primes have different least nonresidues. -/
theorem leastValues_distinct : HasDensity (fun P ↦
    leastKthPowerNonresidue 4 P < leastKthPowerNonresidue 2 P) (1 / 3) := by
  apply (distinctFailures_density finiteSplittingLaw).congr'
  filter_upwards with X
  rw [count_congr (fun P h ↦ distinct_iff h) X]

/-- Class three among all quartic-eligible moduli. -/
theorem leastValues_class_three : HasDensity
    (fun P ↦ leastKthPowerNonresidue 2 P % 4 = 3) Real.rokickiConstant := by
  apply (quadratic_class_three_density finiteSplittingLaw).congr'
  filter_upwards with X
  rw [count_congr (fun P h ↦ class_iff h) X]

/-- On the same quartic-eligible population, requiring unequal least nonresidues
reverses the class-three bias of the genuine least quadratic nonresidue. -/
theorem leastValues_bias_reversal :
    ∃ d : ℝ, HasDensity (fun P ↦ leastKthPowerNonresidue 2 P % 4 = 3) Real.rokickiConstant ∧
      Tendsto (fun X ↦ (count (fun P ↦ leastKthPowerNonresidue 2 P % 4 = 3 ∧
          leastKthPowerNonresidue 4 P < leastKthPowerNonresidue 2 P) X : ℝ) /
        count (fun P ↦ leastKthPowerNonresidue 4 P < leastKthPowerNonresidue 2 P) X)
        atTop (𝓝 d) ∧ d = 3 * (Real.rokickiConstant - 2 * Real.rokickiConstantBase 4) ∧
      d ∈ Set.Icc (68053505983247 / 140737488355328 : ℝ) (4253345696817 / 8796093022208) ∧
      Irrational d ∧ d < 1 / 2 ∧ 1 / 2 < Real.rokickiConstant := by
  have h4 : CrossBase.distinctFailureBias 4 =
      3 * (Real.rokickiConstant - 2 * Real.rokickiConstantBase 4) := by
    norm_num [CrossBase.distinctFailureBias]
  have hi := (External.distinctFailureBiasLaw.1 2 (by decide)).1
  change Irrational (CrossBase.distinctFailureBias 4) at hi
  have hb := CrossBase.distinctFailureQuarticInterval_proof
  change CrossBase.distinctFailureBias 4 ∈ _ at hb
  refine ⟨_,leastValues_class_three,?_,h4,hb,hi,hb.2.trans_lt (by norm_num),?_⟩
  · rw [h4]
    exact leastValues_strict_class_three
  · linarith [CrossBase.three_eighths_lt_binary_bias]

end RokickiConstant.QuarticNonresidue
