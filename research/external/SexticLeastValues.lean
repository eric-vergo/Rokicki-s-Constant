/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.SexticLeastEvents
import research.external.SexticPositiveSplitting
import RokickiConstant.General.Irrational

/-! # Genuine sextic least-value law from the finite positive splitting formula -/

open RokickiConstant.EvenPowerRanks
open Filter Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.SexticNonresidue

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

private theorem class_mass (s : ℕ) (hs : 0 < s) :
    (∑' t, if oddPrime t % 4 = 3 then (s : ℝ)⁻¹^t * (1/2) else 0) =
      ((s : ℝ) / 2) * Real.rokickiConstantBase s := by
  unfold Real.rokickiConstantBase
  rw [← tsum_mul_left]; apply tsum_congr
  intro t
  have hn : (s : ℝ) ≠ 0 := by positivity
  by_cases h : Nat.nth Nat.Prime (t+1) % 4 = 3
  · simp [Real.rokickiDigit,oddPrime,h,pow_succ,div_eq_mul_inv]
    field_simp
  · simp [Real.rokickiDigit,oddPrime,h]

/-- The relative law on the sextic population divides each absolute count by
the absolute eligibility density, which is positive. -/
private theorem relative_tests : PositiveLaw eligible 6 := by
  intro n e he
  have h0 := sexticSplitting 0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at h0
  have h := (sexticSplitting n e he).div h0 (by norm_num)
  rw [show (1 : ℝ) / (12 * ∏ i, (e i : ℝ)) / (1/12) = (∏ i, (e i : ℝ))⁻¹ by
    rw [one_div, mul_inv_rev]; ring] at h
  apply h.congr'
  filter_upwards [h0.eventually_const_lt (by norm_num : (0:ℝ) < 1/12)] with X hX
  have hn : (count Nat.Prime (fun _ ↦ True) X : ℝ) ≠ 0 := by
    intro hz
    change 0 < (_ : ℝ) / _ at hX
    simp [hz] at hX
  change ((_ : ℝ) / _) / ((_ : ℝ) / _) = _
  rw [div_div_div_cancel_right₀ hn]
  have eq (m : ℕ) (f : Fin m → ℕ) :
      count Nat.Prime (fun P ↦ eligible P ∧ ∀ i : Fin m, ¬ P ∣ oddPrime i ∧
        ∃ x : ZMod P, x^(f i) = oddPrime i) X =
        count eligible (fun P ↦ ∀ i, unitPower (f i) i P) X := by
    unfold count; congr 1; ext P
    simp only [Finset.mem_filter]; simp [eligible,unitPower,and_assoc]
  rw [eq,eq]
  simp

/-- Within the genuine eligible population sixth-power failure precedes
quadratic failure with mass two fifths and yields the strict conditional D₆. -/
theorem leastValueBiasLaw_proof : leastValueBiasLaw := by
  let b : ℝ := 6
  have hb : 2 < b := by norm_num [b]
  have hquad := rank_failure_union relative_tests 2 (by decide) (by decide) (by decide) (fun t ↦ oddPrime t % 4 = 3)
  rw [class_mass _ (by decide)] at hquad
  have hclass : HasDensity eligible DyadicNonresidue.classThree Real.rokickiConstant := by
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
      ¬ (leastKthPowerNonresidue 6 P < leastKthPowerNonresidue 2 P) ↔ leastKthPowerNonresidue 6 P = leastKthPowerNonresidue 2 P := by
    have h := ordered_failures hP
    omega
  have single (P : ℕ) (hP : eligible P) :
      (∃ t, rankFailure 6 t P) ↔ ¬ (leastKthPowerNonresidue 6 P < leastKthPowerNonresidue 2 P) := by
    rw [wrong P hP]
    constructor
    · rintro ⟨t,ht⟩; obtain ⟨hl,hr⟩ := (joint_rank_iff hP).mp ht
      exact hl.trans hr.symm
    · intro he; obtain ⟨t,ht⟩ := exists_quadratic_rank hP
      exact ⟨t,(joint_rank_iff hP).mpr ⟨he.trans ht,ht⟩⟩
  have hj := rank_failure_union relative_tests 6 (by decide) (by decide) (by decide) (fun t ↦ oddPrime t % 4 = 3)
  rw [class_mass _ (by decide)] at hj
  have hjc : HasDensity eligible (fun P ↦ DyadicNonresidue.classThree P ∧ ¬ (leastKthPowerNonresidue 6 P < leastKthPowerNonresidue 2 P))
      (b/2 * Real.rokickiConstantBase 6) := by
    apply density_congr hj
    intro P hP
    constructor
    · rintro ⟨t,hc,ht⟩
      have hq := ((joint_rank_iff hP).mp ht).2
      exact ⟨show leastKthPowerNonresidue 2 P % 4 = 3 by rwa [hq], (single P hP).mp ⟨t,ht⟩⟩
    · rintro ⟨hc,he⟩
      obtain ⟨t,ht⟩ := (single P hP).mpr he
      exact ⟨t,((joint_rank_iff hP).mp ht).2 ▸ hc,ht⟩
  have hc := rank_failure_union relative_tests 6 (by decide) (by decide) (by decide) (fun _ ↦ True)
  change HasDensity _ _ (∑' t : ℕ, if True then b⁻¹ ^ t * (1/2) else 0) at hc
  simp only [true_and,ite_true,tsum_mul_right,tsum_geometric_of_lt_one (by positivity : 0 ≤ b⁻¹)
    (inv_lt_one_of_one_lt₀ (by linarith : 1 < b))] at hc
  have ht := relative_tests (n := 0) Fin.elim0 (fun i ↦ Fin.elim0 i)
  have hall : HasDensity eligible (fun _ ↦ True) 1 := by
    apply density_congr (A := fun P ↦ ∀ i : Fin 0, unitPower (Fin.elim0 i) i P)
    · simpa using ht
    · simp
  have hstrict : HasDensity eligible (fun P ↦ leastKthPowerNonresidue 6 P < leastKthPowerNonresidue 2 P) ((b-2)/(2*(b-1))) := by
    have hd := RelativePrimeDensity.density_diff eligible (A := fun _ ↦ True)
      (fun _ _ ↦ True.intro) hall (density_congr hc single)
    simp only [true_and,not_not] at hd
    convert hd using 1
    have hn : b ≠ 0 := by linarith
    have h1 : b - 1 ≠ 0 := by linarith
    rw [show 1 - b⁻¹ = (b-1)/b by field_simp, inv_div]
    field_simp [h1]
    ring
  have hnum : HasDensity eligible (fun P ↦ DyadicNonresidue.classThree P ∧ (leastKthPowerNonresidue 6 P < leastKthPowerNonresidue 2 P))
      (Real.rokickiConstant - b/2*Real.rokickiConstantBase 6) := by
    apply density_congr (RelativePrimeDensity.density_diff eligible (fun _ h ↦ h.1) hclass hjc)
    tauto
  have hspos : 0 < (b-2)/(2*(b-1)) := div_pos (by linarith) (by linarith)
  refine ⟨hclass,by convert hstrict using 1; norm_num [b],?_⟩
  have hratio := hnum.div hstrict hspos.ne'
  have he : (Real.rokickiConstant - b/2*Real.rokickiConstantBase 6) / ((b-2)/(2*(b-1))) =
      CrossBase.distinctFailureBias 6 := by
    unfold CrossBase.distinctFailureBias
    push_cast
    change _ = 2*(b-1)/(b-2)*(Real.rokickiConstant-b/2*Real.rokickiConstantBase 6)
    rw [div_div_eq_mul_div]
    ring
  rw [he] at hratio
  apply hratio.congr'
  filter_upwards [hstrict.eventually_const_lt hspos] with X hX
  have hn : (count eligible (fun _ ↦ True) X : ℝ) ≠ 0 := by
    intro hz
    change 0 < (_ : ℝ) / count eligible (fun _ ↦ True) X at hX
    simp [hz] at hX
  exact div_div_div_cancel_right₀ hn _ _

end RokickiConstant.SexticNonresidue
