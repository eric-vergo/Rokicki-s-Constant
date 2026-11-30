/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValuesTargets

/-! # Relative rank laws for joint higher and quadratic first failures -/

open Filter Finset RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

/-- Unit 2ˢ-th powers of the t-th odd prime modulo P. -/
def unitPower (s t P : ℕ) : Prop := ¬ P ∣ oddPrime t ∧ ∃ a : ZMod P, a^(2^s) = oddPrime t

/-- The first t odd primes survive the positive power test. -/
def survives (s t P : ℕ) : Prop := ∀ i : Fin t, unitPower s i P

/-- After t successful higher-power tests, the next odd prime is a nonsquare. -/
def rankFailure (s t P : ℕ) : Prop :=
  survives s t P ∧ (¬ P ∣ oddPrime t) ∧ ¬ ∃ a : ZMod P, a^2 = oddPrime t

/-- The relative positive law divides the absolute test density by the common
eligibility density. Its normalization is independent of the cyclotomic degree. -/
theorem relative_tests {k : ℕ} (H : positiveSplittingTarget k) {n : ℕ}
    (e : Fin n → ℕ) (he : ∀ i, e i ≤ k) :
    RelativePrimeDensity.HasDensity (eligibleAt k) (fun P ↦ ∀ i, unitPower (e i) i P)
      ((∏ i, (2 : ℝ)^e i)⁻¹) := by
  classical
  let c : ℝ := 2^(2*k-2)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have h0 := H 0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  change Tendsto _ _ (𝓝 ((c * _)⁻¹)) at h0
  simp only [Finset.univ_eq_empty,prod_empty,mul_one] at h0
  have h := (H n e he).div h0 (inv_ne_zero hc)
  change Tendsto _ _ (𝓝 ((c * _)⁻¹/c⁻¹)) at h
  rw [mul_inv_rev,mul_div_cancel_right₀ _ (inv_ne_zero hc)] at h
  apply h.congr'
  filter_upwards [h0.eventually_const_lt (inv_pos.mpr (show 0 < c by positivity))] with X hX
  have hden : ((((Finset.range X).filter Nat.Prime).card : ℕ) : ℝ) ≠ 0 := by
    intro hz
    change 0 < (_ : ℝ) / _ at hX
    simp [hz] at hX
  change ((testCount k n e X : ℝ) / _) / ((testCount k 0 Fin.elim0 X : ℝ) / _) = _
  rw [div_div_div_cancel_right₀ hden]
  have hnum : testCount k n e X = count (eligibleAt k) (fun P ↦ ∀ i, unitPower (e i) i P) X := by
    unfold testCount count
    congr 1; ext P
    simp only [Finset.mem_filter]
    simp [eligibleAt,unitPower,and_assoc]
  have hbase : testCount k 0 Fin.elim0 X = count (eligibleAt k) (fun _ ↦ True) X := by
    unfold testCount count
    congr 1; ext P
    simp only [Finset.mem_filter]
    simp [eligibleAt]
  rw [hnum,hbase]

private def appendTest {t : ℕ} (s last : ℕ) (i : Fin (t+1)) := if i = Fin.last t then last else s

private theorem append_limit {k t : ℕ} (H : positiveSplittingTarget k) (s last : ℕ)
    (hs : s ≤ k) (hl : last ≤ k) :
    HasDensity (eligibleAt k) (fun P ↦ survives s t P ∧ unitPower last t P)
      (((2 : ℝ)^s)⁻¹^t * ((2 : ℝ)^last)⁻¹) := by
  have h := relative_tests H (appendTest (t := t) s last) (fun i ↦ by
    unfold appendTest; split <;> assumption)
  have he : (fun P ↦ ∀ i : Fin (t+1), unitPower (appendTest s last i) i P) =
      (fun P ↦ survives s t P ∧ unitPower last t P) := by
    funext P
    simp [Fin.forall_fin_succ',appendTest,survives]
  rw [he,Fin.prod_univ_castSucc] at h
  simpa [appendTest,mul_comm] using h

theorem isSquare_of_unitPower {s t P : ℕ} (hs : 0 < s) (h : unitPower s t P) :
    ∃ a : ZMod P, a^2 = oddPrime t := by
  obtain ⟨_,a,ha⟩ := h
  cases s with
  | zero => omega
  | succ s => exact ⟨a^(2^s),by rw [← pow_mul,← pow_succ]; exact ha⟩

private theorem rank_failure_density {k : ℕ} (H : positiveSplittingTarget k) (s t : ℕ)
    (hs : s ≤ k) (hk : 1 ≤ k) :
    HasDensity (eligibleAt k) (rankFailure s t) (((2 : ℝ)^s)⁻¹^t * (1/2)) := by
  have hd := RelativePrimeDensity.density_diff (eligibleAt k)
    (A := fun P ↦ survives s t P ∧ unitPower 0 t P)
    (B := fun P ↦ survives s t P ∧ unitPower 1 t P)
    (fun P h ↦ ⟨h.1,h.2.1,(oddPrime t : ZMod P),by simp⟩) (append_limit H s 0 hs (Nat.zero_le _))
    (append_limit H s 1 hs hk)
  have eq : (fun P ↦ (survives s t P ∧ unitPower 0 t P) ∧ ¬ (survives s t P ∧ unitPower 1 t P)) =
      rankFailure s t := by
    funext P
    simp [unitPower,rankFailure]; tauto
  rw [eq] at hd
  convert hd using 1
  ring

/-- Exact relative mass of selected ranks, with an exponential bound on the unseen ranks. -/
theorem rank_failure_union {k : ℕ} (H : positiveSplittingTarget k) (s : ℕ)
    (hpos : 0 < s) (hs : s ≤ k) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (eligibleAt k) (fun P ↦ ∃ t, A t ∧ rankFailure s t P)
      (∑' t, if A t then ((2 : ℝ)^s)⁻¹^t * (1/2) else 0) := by
  have hb : 1 < (2 : ℝ)^s := one_lt_pow₀ (by norm_num) hpos.ne'
  have hr : ((2 : ℝ)^s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  apply RelativePrimeDensity.density_rank_union (eligibleAt k)
      (survivor := survives s) (error := fun N ↦ ((2 : ℝ)^s)⁻¹^N)
      (fun hr ht hlt ↦ hr.2.2 (isSquare_of_unitPower hpos (ht.1 ⟨_,hlt⟩)))
      (fun hNt ht i ↦ ht.1 ⟨i,i.isLt.trans_le hNt⟩)
      (fun t ↦ rank_failure_density H s t hs (by omega))
  · intro N
    change HasDensity _ (fun P ↦ ∀ i : Fin N, unitPower s i P) _
    simpa using relative_tests H (fun _ : Fin N ↦ s) (fun _ ↦ hs)
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  · intro t; positivity
  · exact (summable_geometric_of_lt_one (by positivity) hr).mul_right _

end RokickiConstant.DyadicNonresidue
