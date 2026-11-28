/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PredictionBudgetTargets

/-! # Sharp least-nonresidue prediction with a bounded modulus -/

open Filter Finset Real
open scoped Topology

namespace RokickiConstant.PNT.ModulusTargets

theorem modulusCost_pos (n : ℕ) : 0 < modulusCost n := by
  unfold modulusCost
  split_ifs
  · decide
  · exact Nat.mul_pos (by decide) (prod_pos fun k _ ↦ (prime_oddPrime k).pos)

private theorem cost_dvd_canonical (n : ℕ) : modulusCost n ∣ predictionModulus n := by
  unfold modulusCost predictionModulus
  split_ifs
  · exact one_dvd _
  · exact Nat.mul_dvd_mul (by decide : 4 ∣ 8) (dvd_refl _)

private theorem next_not_dvd (n : ℕ) : ¬oddPrime n ∣ modulusCost n :=
  fun h ↦ (Nat.lt_irrefl n) (oddPrime_dvd_predictionModulus_iff.mp (h.trans (cost_dvd_canonical n)))

theorem firstMissing_cost (n : ℕ) : firstMissing (modulusCost n) n := by
  cases n with
  | zero => exact Or.inl ⟨by decide +revert, rfl⟩
  | succ n =>
    refine Or.inr ⟨dvd_mul_right 4 _, fun k hk ↦ ?_, next_not_dvd _⟩
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem oddPrime (mem_range.mpr hk)) 4

private theorem four_prod_dvd {m : ℕ} (h4 : 4 ∣ m) (n : ℕ)
    (h : ∀ k < n, oddPrime k ∣ m) : 4 * ∏ k ∈ range n, oddPrime k ∣ m := by
  induction n with
  | zero => simpa using h4
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ((prime_oddPrime n).coprime_iff_not_dvd.mpr ?_).symm
      (ih fun k hk ↦ h k (by omega)) (h n (by omega))
    intro hp
    have h₈ : 4 * ∏ k ∈ range n, oddPrime k ∣ predictionModulus n :=
      Nat.mul_dvd_mul (by decide : 4 ∣ 8) (dvd_refl _)
    exact (Nat.lt_irrefl n) (oddPrime_dvd_predictionModulus_iff.mp (hp.trans h₈))

theorem modulusCost_dvd_of_firstMissing {m n : ℕ} (h : firstMissing m n) :
    modulusCost n ∣ m := by
  unfold modulusCost
  split_ifs with hn
  · exact one_dvd _
  · rcases h with ⟨_, rfl⟩ | ⟨h4, hp, _⟩
    · contradiction
    · exact four_prod_dvd h4 n hp

theorem modulusCost_strictMono : StrictMono modulusCost := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => simp [modulusCost,oddPrime_zero]
  | succ n =>
    have hp := (prime_oddPrime (n+1)).one_lt
    have hc := modulusCost_pos (n+1)
    simp only [modulusCost, Nat.succ_ne_zero, ite_false] at hc ⊢
    rw [prod_range_succ (n := n+1), ← mul_assoc]
    nlinarith [Nat.mul_le_mul_left (4 * ∏ k ∈ range (n+1), oddPrime k) (show 2 ≤ oddPrime (n+1) by omega)]

theorem optimalError_antitone : Antitone optimalError := by
  apply antitone_nat_of_succ_le
  intro n
  have hr := binaryTail_succ rokickiDigit_le_one n
  have hd := rokickiDigit_le_one n
  have H := binaryTail_rokickiDigit_mem_Ioo (n+1)
  simp only [optimalError, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases (by omega : rokickiDigit n = 0 ∨ rokickiDigit n = 1) with hd | hd <;>
    rw [hd] at hr <;> norm_num at hr <;> rcases H with ⟨h₀,h₁⟩ <;>
    simp only [min_def] <;> split_ifs <;> linarith

/-- The least affordable sharp-error frontier over all positive moduli. -/
theorem exactBudgetFrontier_proof : exactBudgetFrontier := by
  intro B hB
  let N := Nat.findGreatest (fun n ↦ modulusCost n ≤ B) B
  have hN : modulusCost N ≤ B := Nat.findGreatest_spec (P := fun n ↦ modulusCost n ≤ B) (m := 0) (Nat.zero_le _) (by
    simp [modulusCost]; omega)
  have hmax (n : ℕ) (hn : modulusCost n ≤ B) : n ≤ N :=
    Nat.le_findGreatest (modulusCost_strictMono.id_le n |>.trans hn) hn
  refine ⟨N,hN,lt_of_not_ge (fun h ↦ (Nat.not_succ_le_self N) (hmax _ h)), ?_⟩
  constructor
  · intro m hm hmB G b hb
    obtain ⟨⟨n,hn,_⟩,hs⟩ := classification_proof m hm
    have hc := Nat.le_of_dvd hm (modulusCost_dvd_of_firstMissing hn)
    exact (hs n hn).1 G b (hb.trans_le (optimalError_antitone (hmax n (hc.trans hmB))))
  · exact ⟨_,modulusCost_pos N,hN,
      ((classification_proof _ (modulusCost_pos N)).2 _ (firstMissing_cost N)).2⟩


/-- An additional sign improves prediction exactly at a change of consecutive digits. -/
theorem optimalError_succ_lt_iff (n : ℕ) :
    optimalError (n+1) < optimalError n ↔ rokickiDigit n ≠ rokickiDigit (n+1) := by
  have hr := binaryTail_succ rokickiDigit_le_one n
  have hs := binaryTail_succ rokickiDigit_le_one (n+1)
  have ht := binaryTail_rokickiDigit_mem_Ioo (n+2)
  have hd := rokickiDigit_le_one n
  have he := rokickiDigit_le_one (n+1)
  simp only [optimalError, pow_succ, mul_assoc,
    mul_lt_mul_iff_right₀ (show 0 < (1/2:ℝ)^n by positivity)]
  rcases (by omega : rokickiDigit n = 0 ∨ rokickiDigit n = 1) with h | h <;>
    rcases (by omega : rokickiDigit (n+1) = 0 ∨ rokickiDigit (n+1) = 1) with e | e <;>
    rw [h] at hr <;> rw [e] at hs <;> rw [h,e] <;> norm_num at hr hs <;>
    rcases ht with ⟨ht₀,ht₁⟩ <;> simp only [min_def] <;> split_ifs <;>
    constructor <;> intro H <;> first | omega | linarith

/-- At each strict improvement the prefix cost is the least modulus attaining that rate. -/
theorem isLeast_modulus_of_drop {n : ℕ} (h : rokickiDigit n ≠ rokickiDigit (n+1)) :
    IsLeast {m : ℕ | 0 < m ∧ ∃ G : ℕ → Prop,
      Tendsto (disagreement m G) atTop (𝓝 (optimalError (n+1)))} (modulusCost (n+1)) := by
  refine ⟨⟨modulusCost_pos _, ((classification_proof _ (modulusCost_pos _)).2 _
    (firstMissing_cost _)).2⟩, ?_⟩
  rintro m ⟨hm,G,hG⟩
  obtain ⟨⟨j,hj,_⟩,hs⟩ := classification_proof m hm
  have hc := Nat.le_of_dvd hm (modulusCost_dvd_of_firstMissing hj)
  by_contra! hcheap
  have hjn : j ≤ n := by
    by_contra! hn
    exact (not_lt_of_ge (le_trans (modulusCost_strictMono.monotone hn) hc)) hcheap
  have hlt := ((optimalError_succ_lt_iff n).2 h).trans_le (optimalError_antitone hjn)
  obtain ⟨b,h₁,h₂⟩ := exists_between hlt
  have hf := ((hs j hj).1 G b h₂).and (hG.eventually_lt_const h₁)
  obtain ⟨X,hX,hY⟩ := hf.exists
  exact (not_lt_of_ge hX.le) hY

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.exactBudgetFrontier_proof

#print axioms RokickiConstant.PNT.ModulusTargets.isLeast_modulus_of_drop
