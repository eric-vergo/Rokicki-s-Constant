/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthLeastEvents
import RokickiConstant.General.Irrational

/-! # Rank masses with the exceptional square coordinate at five -/

open RokickiConstant.EvenPowerRanks
open Filter Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.TenthNonresidue

theorem relative_tests (H : positiveSplitting) {n : ℕ} (e : Fin n → ℕ)
    (he : ∀ i, e i ∣ 10) :
    HasDensity eligible (fun P ↦ ∀ i, unitPower (e i) i P)
      ((correction e : ℝ) * (∏ i, (e i : ℝ))⁻¹) := by
  have h0 := H 0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  simp only [show correction (n := 0) Fin.elim0 = 1 from rfl, Nat.cast_one,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
  have h := (H n e he).div h0 (by norm_num)
  rw [show (correction e : ℝ) / (40 * ∏ i, (e i : ℝ)) / (1/40) =
      (correction e : ℝ) * (∏ i, (e i : ℝ))⁻¹ by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring] at h
  apply h.congr'
  filter_upwards [h0.eventually_const_lt (by norm_num : (0:ℝ) < 1/40)] with X hX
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


private def appendTest {t : ℕ} (s last : ℕ) (i : Fin (t + 1)) :=
  if i = Fin.last t then last else s

private theorem append_limit (H : positiveSplitting) (s last t : ℕ)
    (hs : s ∣ 10) (hl : last ∣ 10) :
    HasDensity eligible (fun P ↦ survives s t P ∧ unitPower last t P)
      ((if t = 0 then 1 else if t = 1 then (Nat.gcd last 2 : ℝ) else (Nat.gcd s 2 : ℝ)) *
        (s : ℝ)⁻¹ ^ t * (last : ℝ)⁻¹) := by
  have h := relative_tests H (appendTest (t := t) s last) (fun i ↦ by
    unfold appendTest; split <;> assumption)
  have he : (fun P ↦ ∀ i : Fin (t + 1), unitPower (appendTest s last i) i P) =
      (fun P ↦ survives s t P ∧ unitPower last t P) := by
    funext P
    simp [Fin.forall_fin_succ', appendTest, survives]
  rw [he, Fin.prod_univ_castSucc] at h
  have hc : (correction (appendTest (t := t) s last) : ℝ) =
      (if t = 0 then 1 else if t = 1 then (Nat.gcd last 2 : ℝ) else (Nat.gcd s 2 : ℝ)) := by
    rcases t with _ | t
    · simp [correction]
    rcases t with _ | t
    · simp [correction, appendTest, Fin.ext_iff]
    · simp [correction, appendTest, Fin.ext_iff]
  rw [hc] at h
  simpa [appendTest, mul_assoc, mul_comm, mul_left_comm] using h

/-- Relative mass of a first nonsquare at rank t after t positive s-power tests. -/
noncomputable def weight (s t : ℕ) : ℝ :=
  if t = 0 then 1 / 2 else if t = 1 then 0 else (s : ℝ)⁻¹ ^ t

private theorem rank_failure_density (H : positiveSplitting) (s t : ℕ)
    (hs : s ∣ 10) (h2 : 2 ∣ s) : HasDensity eligible (rankFailure s t) (weight s t) := by
  have hd := RelativePrimeDensity.density_diff eligible
    (A := fun P ↦ survives s t P ∧ unitPower 1 t P)
    (B := fun P ↦ survives s t P ∧ unitPower 2 t P)
    (fun P h ↦ ⟨h.1, h.2.1, (oddPrime t : ZMod P), by simp⟩)
    (append_limit H s 1 t hs (one_dvd _)) (append_limit H s 2 t hs (by decide))
  have eq : (fun P ↦ (survives s t P ∧ unitPower 1 t P) ∧
      ¬ (survives s t P ∧ unitPower 2 t P)) = rankFailure s t := by
    funext P
    simp [unitPower, rankFailure]; tauto
  rw [eq] at hd
  convert hd using 1
  rcases t with _ | _ | t <;> norm_num [weight, Nat.gcd_eq_right h2] <;> ring

/-- The exceptional coordinate changes the rank law at five and doubles the later terms. -/
theorem rank_failure_union (H : positiveSplitting) (s : ℕ) (hpos : 1 < s)
    (heven : 2 ∣ s) (hs : s ∣ 10) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity eligible (fun P ↦ ∃ t, A t ∧ rankFailure s t P)
      (∑' t, if A t then weight s t else 0) := by
  have hb : 1 < (s : ℝ) := by exact_mod_cast hpos
  have hr : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  let f (N : ℕ) : ℝ := if 1 < N then 2 else 1
  apply RelativePrimeDensity.density_rank_union eligible
      (survivor := survives s) (error := fun N ↦ f N * (s : ℝ)⁻¹ ^ N)
      (fun hr ht hlt ↦ hr.2.2 (isSquare_of_unitPower heven (ht.1 ⟨_, hlt⟩)))
      (fun hNt ht i ↦ ht.1 ⟨i, i.isLt.trans_le hNt⟩)
      (fun t ↦ rank_failure_density H s t hs heven)
  · intro N
    change HasDensity _ (fun P ↦ ∀ i : Fin N, unitPower s i P) _
    have h := relative_tests H (fun _ : Fin N ↦ s) (fun _ ↦ hs)
    by_cases hN : 1 < N <;> simpa [correction, hN, f, Nat.gcd_eq_right heven] using h
  · have hh : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (s : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (s : ℝ)⁻¹) hr)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [f, hn]
  · intro t
    unfold weight
    split_ifs <;> positivity
  · apply (summable_geometric_of_lt_one (by positivity : 0 ≤ (s : ℝ)⁻¹) hr).congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop 1] with t ht
    simp [weight, show t ≠ 0 by omega, show t ≠ 1 by omega]

end RokickiConstant.TenthNonresidue
