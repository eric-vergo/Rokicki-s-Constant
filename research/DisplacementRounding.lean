/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib

/-! # Monotone integer rounding with eventual divisibility by every modulus -/

open Filter
namespace RokickiConstant.ErdosResidueTargets

/-- The common multiples required at stage j. -/
private def mesh (M j : ℕ) := M * (j+1).factorial

/-- Integers admitted by the mesh at their own height. -/
private def valid (M v : ℕ) : Prop :=
  M ∣ v ∧ ∀ j, mesh M j ≤ v.sqrt → mesh M j ∣ v

/-- Greatest admissible offset below t; maximizing a fixed predicate preserves monotonicity. -/
noncomputable def roundOffset (M t : ℕ) : ℕ := by
  classical exact Nat.findGreatest (valid M) t

theorem roundOffset_mono (M : ℕ) : Monotone (roundOffset M) := by
  classical exact fun _ _ h ↦ Nat.findGreatest_mono_right _ h

theorem roundOffset_le (M t : ℕ) : roundOffset M t ≤ t := by
  classical exact Nat.findGreatest_le _

private theorem valid_roundOffset (M t : ℕ) : valid M (roundOffset M t) := by
  classical
  exact Nat.findGreatest_spec (P := valid M) (m := 0) (Nat.zero_le t)
    (show valid M 0 from ⟨dvd_zero _,fun _ _ ↦ dvd_zero _⟩)

theorem dvd_roundOffset (M t : ℕ) : M ∣ roundOffset M t := (valid_roundOffset M t).1

/-- Above the first threshold, rounding costs at most the square root of the height. -/
theorem le_roundOffset_add_sqrt {M t : ℕ} (hM : 0<M) (ht : M ≤ t.sqrt) :
    t ≤ roundOffset M t + t.sqrt := by
  classical
  let j := Nat.findGreatest (fun i ↦ mesh M i ≤ t.sqrt) t
  let L := mesh M j
  have hL : L ≤ t.sqrt := Nat.findGreatest_spec (P := fun i ↦ mesh M i ≤ t.sqrt) (m := 0)
    (Nat.zero_le t) (by simpa [mesh] using ht)
  have hpos : 0<L := Nat.mul_pos hM (Nat.factorial_pos _)
  let v := L*(t/L)
  have hvt : v ≤ t := Nat.mul_div_le t L
  have hdiv : L ∣ v := dvd_mul_right _ _
  have hvalid : valid M v := by
    refine ⟨(dvd_mul_right M _).trans hdiv,fun i hi ↦ ?_⟩
    have ht' := hi.trans (Nat.sqrt_le_sqrt hvt)
    have hiL : i ≤ mesh M i := by
      exact (Nat.le_succ i).trans ((Nat.self_le_factorial _).trans
        (Nat.le_mul_of_pos_left _ hM))
    have hij : i ≤ j := Nat.le_findGreatest (hiL.trans (ht'.trans (Nat.sqrt_le_self t))) ht'
    exact (Nat.mul_dvd_mul (dvd_refl M) (Nat.factorial_dvd_factorial (by omega : i+1 ≤ j+1))).trans hdiv
  have hr : v ≤ roundOffset M t := Nat.le_findGreatest hvt hvalid
  have hmod := Nat.mod_lt t hpos
  have he := Nat.mod_add_div t L
  change t%L+v=t at he
  omega

theorem tendsto_roundOffset {M : ℕ} (hM : 0<M) : Tendsto (roundOffset M) atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ n.sqrt) _ (tendsto_atTop.mpr fun b ↦
    (eventually_ge_atTop (b*b)).mono fun n hn ↦ Nat.le_sqrt.mpr hn)
  filter_upwards [eventually_ge_atTop (max M 2 * max M 2)] with n hn
  have h₂ : max M 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hr := le_roundOffset_add_sqrt hM ((le_max_left _ _).trans h₂)
  have hs := Nat.sqrt_le n
  nlinarith [show 2 ≤ n.sqrt from (le_max_right _ _).trans h₂]

theorem eventually_dvd_roundOffset {M : ℕ} (hM : 0<M) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ t : ℕ in atTop, m ∣ roundOffset M t := by
  filter_upwards [(tendsto_roundOffset hM).eventually_ge_atTop (mesh M m * mesh M m)] with t ht
  have hd : m ∣ mesh M m := dvd_mul_of_dvd_right (Nat.dvd_factorial hm (Nat.le_succ _)) M
  exact hd.trans ((valid_roundOffset M t).2 m (Nat.le_sqrt.mpr ht))

end RokickiConstant.ErdosResidueTargets
