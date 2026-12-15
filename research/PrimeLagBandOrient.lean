/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandClassTargets

/-! # Aligning a physical left or right window with a positive residue shift -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {k d m : ℕ}

def orient (m : ℕ) (right : Bool) (u : ℕ) := if right then u else u*(m-1)

theorem orient_sum (hm : 0 < m) (hd : d ∣ m) (u : ℕ) :
    u*(m-1)+u ≡ 0 [MOD d] := by
  rw [Nat.modEq_zero_iff_dvd,← Nat.mul_succ,show (m-1).succ=m by omega]
  exact dvd_mul_of_dvd_right hd _

theorem orient_unit {u : ℕ} (hm : 0 < m) (hu : m.Coprime u) (right : Bool) :
    m.Coprime (orient m right u) := by
  cases right
  · have h : (m-1+1).Coprime (m-1) :=
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    rw [Nat.sub_add_cancel hm] at h
    exact Nat.coprime_mul_iff_right.mpr ⟨hu,h⟩
  exact hu

theorem orient_iff (hm : 0 < m) (right : Bool) (u v : ℕ) :
    orient m right u ≡ v [MOD m] ↔ u ≡ orient m right v [MOD m] := by
  cases right
  · have hu := orient_sum hm (dvd_refl m) u
    have hv := orient_sum hm (dvd_refl m) v
    change u*(m-1) ≡ v [MOD m] ↔ u ≡ v*(m-1) [MOD m]
    constructor
    · intro h
      have hvu := (h.symm.add_right u).trans hu
      rw [Nat.add_comm] at hvu
      exact Nat.ModEq.add_right_cancel' v (hvu.trans hv.symm)
    intro h
    have huv := (h.add_right v).trans hv
    rw [Nat.add_comm] at huv
    exact Nat.ModEq.add_right_cancel' u (hu.trans huv.symm)
  exact Iff.rfl

theorem offset_iff (hm : 0 < m) (hd : d ∣ m) (right : Bool) {p a : ℕ} (ha : a ≤ p) :
    d ∣ offset right p a ↔ d ∣ orient m right p + a := by
  cases right
  · change d ∣ p-a ↔ d ∣ p*(m-1)+a
    have hp := orient_sum hm hd p
    rw [← Nat.modEq_iff_dvd' ha,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ (h.add_left _).trans hp,
      fun h ↦ Nat.ModEq.add_left_cancel' _ (h.trans hp.symm)⟩
  exact Iff.rfl

def solves (a d : Fin k → ℕ) (u : ℕ) := ∀ i, d i ∣ u+a i

theorem dvd_common (d : Fin k → ℕ) (i : Fin k) : d i ∣ commonModulus d :=
  dvd_lcm (mem_univ i)

theorem same_pulse (a d : Fin k → ℕ) {u v : ℕ} (he : u ≡ v [MOD commonModulus d]) :
    solves a d u ↔ solves a d v := by
  unfold solves
  refine forall_congr' fun i ↦ ?_
  have ht := (he.of_dvd (dvd_common d i)).add_right (a i)
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ ht.symm.trans h,fun h ↦ ht.trans h⟩

theorem pulse_class (a d : Fin k → ℕ) {v : ℕ} (hv : solves a d v) (u : ℕ) :
    solves a d u ↔ u ≡ v [MOD commonModulus d] := by
  refine ⟨fun hu ↦ ?_,fun h ↦ (same_pulse a d h).mpr hv⟩
  rw [← dist_dvd,commonModulus,Finset.lcm_dvd_iff]
  intro i _
  rw [dist_dvd]
  exact Nat.ModEq.add_right_cancel' (a i)
    ((Nat.modEq_zero_iff_dvd.mpr (hu i)).trans (Nat.modEq_zero_iff_dvd.mpr (hv i)).symm)

end RokickiConstant.MarkedMoments.Lag.Band
