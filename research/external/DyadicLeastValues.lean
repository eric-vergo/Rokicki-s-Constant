/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastEvents
import RokickiConstant.General.Irrational

/-! # Genuine dyadic least-value law from the finite positive splitting formula -/

open Filter Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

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

private theorem class_mass (s : ℕ) :
    (∑' t, if oddPrime t % 4 = 3 then ((2 : ℝ)^s)⁻¹^t * (1/2) else 0) =
      ((2 : ℝ)^s / 2) * Real.rokickiConstantBase (2^s) := by
  unfold Real.rokickiConstantBase
  rw [← tsum_mul_left]; apply tsum_congr
  intro t
  have hn : (2 : ℝ)^s ≠ 0 := by positivity
  by_cases h : Nat.nth Nat.Prime (t+1) % 4 = 3
  · simp [Real.rokickiDigit,oddPrime,h,pow_succ,div_eq_mul_inv]
    field_simp
  · simp [Real.rokickiDigit,oddPrime,h]

/-- Once the positive tests have their absolute splitting densities, the genuine
joint least-nonresidue law holds on that radix's eligible population. -/
theorem leastValueBiasLaw_of_positive {k : ℕ} (hk : 2 ≤ k) (H : positiveSplittingTarget k) :
    leastValueBiasLaw k := by
  let b : ℝ := (2 : ℝ)^k
  have hk1 : 1 ≤ k := by omega
  have hb : 2 < b := by
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hk
    dsimp [b]; linarith
  have hquad := rank_failure_union H 1 (by decide) hk1 (fun t ↦ oddPrime t % 4 = 3)
  rw [class_mass] at hquad
  have hclass : HasDensity (eligibleAt k) classThree Real.rokickiConstant := by
    apply density_congr (A := fun P ↦ ∃ t, oddPrime t % 4 = 3 ∧ rankFailure 1 t P)
    · simpa [Real.rokickiConstantBase_two] using hquad
    · intro P hP
      constructor
      · rintro ⟨t,ht,hr⟩
        change leastKthPowerNonresidue 2 P % 4 = 3
        rwa [(quadratic_rank_iff hk1 hP).mp hr]
      · intro hc
        obtain ⟨t,ht⟩ := exists_quadratic_rank hk1 hP
        exact ⟨t,ht ▸ hc,(quadratic_rank_iff hk1 hP).mpr ht⟩
  have wrong (P : ℕ) (hP : eligibleAt k P) :
      ¬ strictAt k P ↔ leastKthPowerNonresidue (2^k) P = leastKthPowerNonresidue 2 P := by
    have h := ordered_failures hk1 hP
    unfold strictAt; omega
  have single (P : ℕ) (hP : eligibleAt k P) :
      (∃ t, rankFailure k t P) ↔ ¬ strictAt k P := by
    rw [wrong P hP]
    constructor
    · rintro ⟨t,ht⟩; obtain ⟨hl,hr⟩ := (joint_rank_iff hk1 hP).mp ht
      exact hl.trans hr.symm
    · intro he; obtain ⟨t,ht⟩ := exists_quadratic_rank hk1 hP
      exact ⟨t,(joint_rank_iff hk1 hP).mpr ⟨he.trans ht,ht⟩⟩
  have hj := rank_failure_union H k hk1 le_rfl (fun t ↦ oddPrime t % 4 = 3)
  rw [class_mass] at hj
  have hjc : HasDensity (eligibleAt k) (fun P ↦ classThree P ∧ ¬ strictAt k P)
      (b/2 * Real.rokickiConstantBase (2^k)) := by
    apply density_congr hj
    intro P hP
    constructor
    · rintro ⟨t,hc,ht⟩
      have hq := ((joint_rank_iff hk1 hP).mp ht).2
      exact ⟨show leastKthPowerNonresidue 2 P % 4 = 3 by rwa [hq], (single P hP).mp ⟨t,ht⟩⟩
    · rintro ⟨hc,he⟩
      obtain ⟨t,ht⟩ := (single P hP).mpr he
      exact ⟨t,((joint_rank_iff hk1 hP).mp ht).2 ▸ hc,ht⟩
  have hc := rank_failure_union H k hk1 le_rfl (fun _ ↦ True)
  change HasDensity _ _ (∑' t : ℕ, if True then b⁻¹ ^ t * (1/2) else 0) at hc
  simp only [true_and,ite_true,tsum_mul_right,tsum_geometric_of_lt_one (by positivity : 0 ≤ b⁻¹)
    (inv_lt_one_of_one_lt₀ (by linarith : 1 < b))] at hc
  have ht := relative_tests H (n := 0) Fin.elim0 (fun i ↦ Fin.elim0 i)
  have hall : HasDensity (eligibleAt k) (fun _ ↦ True) 1 := by
    apply density_congr (A := fun P ↦ ∀ i : Fin 0, unitPower (Fin.elim0 i) i P)
    · simpa using ht
    · simp
  have hstrict : HasDensity (eligibleAt k) (strictAt k) ((b-2)/(2*(b-1))) := by
    have hd := RelativePrimeDensity.density_diff (eligibleAt k) (A := fun _ ↦ True)
      (fun _ _ ↦ True.intro) hall (density_congr hc single)
    simp only [true_and,not_not] at hd
    convert hd using 1
    have hn : b ≠ 0 := by linarith
    have h1 : b - 1 ≠ 0 := by linarith
    rw [show 1 - b⁻¹ = (b-1)/b by field_simp, inv_div]
    field_simp [h1] <;> ring
  have hnum : HasDensity (eligibleAt k) (fun P ↦ classThree P ∧ strictAt k P)
      (Real.rokickiConstant - b/2*Real.rokickiConstantBase (2^k)) := by
    apply density_congr (RelativePrimeDensity.density_diff (eligibleAt k) (fun _ h ↦ h.1) hclass hjc)
    tauto
  have hspos : 0 < (b-2)/(2*(b-1)) := div_pos (by linarith) (by linarith)
  refine ⟨hclass,by simpa [b] using hstrict,?_⟩
  have hratio := hnum.div hstrict hspos.ne'
  have he : (Real.rokickiConstant - b/2*Real.rokickiConstantBase (2^k)) / ((b-2)/(2*(b-1))) =
      CrossBase.distinctFailureBias (2^k) := by
    unfold CrossBase.distinctFailureBias
    push_cast
    change _ = 2*(b-1)/(b-2)*(Real.rokickiConstant-b/2*Real.rokickiConstantBase (2^k))
    rw [div_div_eq_mul_div]
    ring
  rw [he] at hratio
  apply hratio.congr'
  filter_upwards [hstrict.eventually_const_lt hspos] with X hX
  have hn : (count (eligibleAt k) (fun _ ↦ True) X : ℝ) ≠ 0 := by
    intro hz
    change 0 < (_ : ℝ) / count (eligibleAt k) (fun _ ↦ True) X at hX
    simp [hz] at hX
  exact div_div_div_cancel_right₀ hn _ _

end RokickiConstant.DyadicNonresidue
