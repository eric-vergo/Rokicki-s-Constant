/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthLeastEvents
import research.external.TenthMasses
import RokickiConstant.General.Irrational

/-! # Genuine tenth-power least-value law from ramification-corrected splitting -/

open RokickiConstant.EvenPowerRanks
open Filter Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.TenthNonresidue

private theorem density_congr {E A B : ℕ → Prop} {d : ℝ} (h : HasDensity E A d)
    (H : ∀ P, E P → (A P ↔ B P)) : HasDensity E B d := by
  apply h.congr'
  filter_upwards with X
  have he : count E A X = count E B X := by
    unfold count
    congr 1; ext P
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx,hE,ha⟩; exact ⟨hx,hE,(H P hE).mp ha⟩
    · rintro ⟨hx,hE,hb⟩; exact ⟨hx,hE,(H P hE).mpr hb⟩
  rw [he]

/-- The literal strict-event probability on the tenth-power eligible prime population
follows from the finite positive splitting counts. -/
theorem leastValueBiasLaw_of_splitting (H : positiveSplitting) : leastValueBiasLaw := by
  have hquad := TenthNonresidue.rank_failure_union H 2 (by decide) (by decide) (by decide)
    (fun t ↦ oddPrime t % 4 = 3)
  rw [class_mass _ (by decide)] at hquad
  have hclass : HasDensity eligible DyadicNonresidue.classThree
      (2 * Real.rokickiConstant - 1 / 2) := by
    apply density_congr (A := fun P ↦ ∃ t, oddPrime t % 4 = 3 ∧ rankFailure 2 t P)
    · simpa [Real.rokickiConstantBase_two] using hquad
    · intro P hP
      constructor
      · rintro ⟨t,ht,hr⟩
        change leastKthPowerNonresidue 2 P % 4 = 3
        rwa [(quadratic_rank_iff hP).mp hr]
      · intro hc
        obtain ⟨t,ht⟩ := exists_quadratic_rank hP
        exact ⟨t,ht ▸ hc,(quadratic_rank_iff hP).mpr ht⟩
  have wrong (P : ℕ) (hP : eligible P) :
      ¬ (leastKthPowerNonresidue 10 P < leastKthPowerNonresidue 2 P) ↔ leastKthPowerNonresidue 10 P = leastKthPowerNonresidue 2 P := by
    have h := ordered_failures hP
    omega
  have single (P : ℕ) (hP : eligible P) :
      (∃ t, rankFailure 10 t P) ↔ ¬ (leastKthPowerNonresidue 10 P < leastKthPowerNonresidue 2 P) := by
    rw [wrong P hP]
    constructor
    · rintro ⟨t,ht⟩; obtain ⟨hl,hr⟩ := (joint_rank_iff hP).mp ht
      exact hl.trans hr.symm
    · intro he; obtain ⟨t,ht⟩ := exists_quadratic_rank hP
      exact ⟨t,(joint_rank_iff hP).mpr ⟨he.trans ht,ht⟩⟩
  have hj := TenthNonresidue.rank_failure_union H 10 (by decide) (by decide) (by decide) (fun t ↦ oddPrime t % 4 = 3)
  rw [class_mass _ (by decide)] at hj
  have hjc : HasDensity eligible (fun P ↦ DyadicNonresidue.classThree P ∧ ¬ (leastKthPowerNonresidue 10 P < leastKthPowerNonresidue 2 P))
      (10 * Real.rokickiConstantBase 10 - 1 / 2) := by
    apply density_congr hj
    intro P hP
    constructor
    · rintro ⟨t,hc,ht⟩
      have hq := ((joint_rank_iff hP).mp ht).2
      exact ⟨show leastKthPowerNonresidue 2 P % 4 = 3 by rwa [hq], (single P hP).mp ⟨t,ht⟩⟩
    · rintro ⟨hc,he⟩
      obtain ⟨t,ht⟩ := (single P hP).mpr he
      exact ⟨t,((joint_rank_iff hP).mp ht).2 ▸ hc,ht⟩
  have hc := TenthNonresidue.rank_failure_union H 10 (by decide) (by decide) (by decide) (fun _ ↦ True)
  simp only [true_and, ite_true, coincidence_mass] at hc
  have ht := relative_tests H (n := 0) Fin.elim0 (fun i ↦ Fin.elim0 i)
  have hall : HasDensity eligible (fun _ ↦ True) 1 := by
    apply density_congr (A := fun P ↦ ∀ i : Fin 0, unitPower (Fin.elim0 i) i P)
    · simpa [correction] using ht
    · simp
  have hstrict : HasDensity eligible (fun P ↦ leastKthPowerNonresidue 10 P < leastKthPowerNonresidue 2 P) (22/45) := by
    have hd := RelativePrimeDensity.density_diff eligible (A := fun _ ↦ True)
      (fun _ _ ↦ True.intro) hall (density_congr hc single)
    simp only [true_and,not_not] at hd
    convert hd using 1
    norm_num
  have hnum : HasDensity eligible (fun P ↦ DyadicNonresidue.classThree P ∧ (leastKthPowerNonresidue 10 P < leastKthPowerNonresidue 2 P))
      (2 * Real.rokickiConstant - 1/2 - (10 * Real.rokickiConstantBase 10 - 1/2)) := by
    apply density_congr (RelativePrimeDensity.density_diff eligible (fun _ h ↦ h.1) hclass hjc)
    tauto
  have hspos : 0 < (22/45 : ℝ) := by norm_num
  refine ⟨hclass, hstrict, ?_⟩
  have hratio := hnum.div hstrict hspos.ne'
  have he : (2 * Real.rokickiConstant - 1/2 - (10 * Real.rokickiConstantBase 10 - 1/2)) /
      (22/45) = 45/11 * (Real.rokickiConstant - 5 * Real.rokickiConstantBase 10) := by ring
  rw [he] at hratio
  apply hratio.congr'
  filter_upwards [hstrict.eventually_const_lt hspos] with X hX
  have hn : (count eligible (fun _ ↦ True) X : ℝ) ≠ 0 := by
    intro hz
    change 0 < (_ : ℝ) / count eligible (fun _ ↦ True) X at hX
    simp [hz] at hX
  exact div_div_div_cancel_right₀ hn _ _

end RokickiConstant.TenthNonresidue

#print axioms RokickiConstant.TenthNonresidue.leastValueBiasLaw_of_splitting
