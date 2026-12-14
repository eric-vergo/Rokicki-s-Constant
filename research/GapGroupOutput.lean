/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCodeSum

/-! # Local realization of every binary choice on one group -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {a b : ℕ}

theorem Group.amp_eq (G : S.Group a b) {i : ℕ} (hi : i ∈ Ico a b) :
    S.amplitude i = S.amplitude a := by
  rw [amplitude, ite_eq_left (G.late.trans (mem_Ico.mp hi).1), G.stage hi,
    amplitude, ite_eq_left G.late]

theorem Group.weighted (G : S.Group a b) (d t : ℕ → ℕ)
    (ht : code (b-a) (fun i ↦ t (a+i)) =
      S.amplitude a * code (b-a) (fun i ↦ d (a+i))) :
    ∑ n ∈ Ico a b, term (fun i ↦ S.lower a i + t i) n =
      ∑ n ∈ Ico a b, term (fun i ↦ S.lower a i + S.amplitude i * d i) n := by
  rw [term_sum_add, term_sum_add]
  apply congrArg (_ + ·)
  have h₀ := G.pos
  have hs (x : ℕ → ℕ) : ∑ n ∈ Ico a b, term x n =
      (code (b-a) (fun i ↦ x (a+i)) : ℝ) / 2^b := by
    simpa only [Nat.add_sub_of_le h₀.le] using code_sum a (b-a) x
  rw [hs, hs, ht, ← code_mul]
  congr 2
  unfold code
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  dsimp only
  rw [G.amp_eq (show a+i ∈ Ico a b from mem_Ico.mpr (by omega))]

theorem Group.exists_output (G : S.Group a b) (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) :
    ∃ x, S.Output a b d x := by
  classical
  let D := fun i ↦ d (a+i)
  have hD (i : ℕ) : D i ≤ 1 := hd _
  have hab := G.pos
  have hA : S.amplitude a = (S.level (S.idx a)).lift := by
    rw [amplitude, ite_eq_left G.late]
  by_cases hi : S.isolated a
  · let t := S.amplitude a * code (b-a) D
    have hmod : S.modulus a ∣ t := by
      unfold t
      rw [hA]
      exact dvd_mul_of_dvd_left (S.level _).modulus _
    have hcap : t ≤ S.ceiling a := by
      unfold t
      rw [ceiling, ite_eq_left G.late, hA]
      have hlen : b-a = S.J (S.idx a)/2 := by rw [G.full hi, Nat.add_sub_cancel_left]; rfl
      refine (Nat.mul_le_mul (S.lift_le _) ((code_le hD _).trans (Nat.sub_le _ _))).trans ?_
      rw [← pow_add, hlen]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    let f := fun n : ℕ ↦ if n+1=b then t else 0
    refine ⟨fun n ↦ S.lower a n + f n, ⟨fun _ ↦ ⟨t, hmod, hcap, ?_⟩,
      fun hn ↦ (hn hi).elim, G.weighted d f (code_last hab t)⟩⟩
    exact fun n _ ↦ by simp [lower, hi, f]
  · have hp := (G.packed hi).1
    have hdiv : S.modulus a * (2^(b-a)-1) ∣ S.amplitude a := by
      rw [hA]
      exact (S.level _).divisible _ (by omega) (by omega)
    obtain ⟨t, ht, hu, he⟩ := commonLiftLaw_proof _ _ _ D (by omega) hdiv hD
    change code (b-a) (fun _ ↦ t) = code (b-a) (fun i ↦ S.amplitude a * D i) at he
    rw [code_mul] at he
    refine ⟨fun n ↦ S.lower a n + t, ⟨fun hh ↦ (hi hh).elim, fun _ ↦ ⟨t,ht,hu,?_⟩,
      G.weighted d (fun _ ↦ t) he⟩⟩
    exact fun n _ ↦ by simp [lower, hi]

end RokickiConstant.GapModel.Schedule
