/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapUnfoldedTargets
import research.GapPredictive

/-! # Reading exact two-gap words from consecutive stride-two signatures -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem modulus_large {N : ℕ} (hn : 32 ≤ N) : 8*N^2 < 2^(N/2) := by
  have h (n : ℕ) (hn : 16 ≤ n) : 72*n^2 < 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  have hp : N^2 ≤ (3*(N/2))^2 := Nat.pow_le_pow_left (by omega) _
  exact lt_of_le_of_lt (by nlinarith : 8*N^2 ≤ 72*(N/2)^2) (h _ (by omega))

theorem pair_packet_bound :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ Ico N (2*N), blockNumerator i 2 < 2^(N/2) := by
  have ht := shellTailLaw_proof (fun _ ↦ 0) (by simp)
  filter_upwards [ht.eventually_le_const (by norm_num : (1:ℝ) < 2),
    eventually_ge_atTop 32] with N hu hn i hi
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast (by omega : 1 < N))
  have hg : ∑ i ∈ Ico N (2*N), gapTail i ≤ 2*(N*log N) := by
    simpa using (sum_terminal N 0).trans_le ((div_le_iff₀ (by positivity)).mp hu)
  have h₁ := (single_le_sum (f := gapTail) (fun j _ ↦ (gapTail_positive j).le) hi).trans hg
  have h₂ := mul_le_mul_of_nonneg_left (log_le_self (by positivity : 0 ≤ (N:ℝ)))
    (Nat.cast_nonneg N)
  have h₃ : (blockNumerator i 2:ℝ) ≤ 8*(N:ℝ)^2 := by
    linarith only [blockNumerator_add_gapTail i 2,gapTail_positive (i+2),h₁,h₂]
  exact lt_of_le_of_lt (by exact_mod_cast h₃) (modulus_large hn)

theorem pairWord_cost :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ I ⊆ Ico N (2*N-2*k),
      sampleCost I (pairWord k) ≤ sampleCost I (signatureWord (N/2) 2 k) := by
  filter_upwards [pair_packet_bound] with N hN k I hi
  refine cost_of_decode I _ _ ?_
  intro i h₁ j h₂ he
  funext u
  have hu := mem_Ico.mp (hi h₁)
  have hv := mem_Ico.mp (hi h₂)
  have h₃ := congrFun he u.castSucc
  have h₄ := congrFun he u.succ
  simp only [signatureWord,Fin.val_castSucc,Fin.val_succ,Nat.mul_succ,← add_assoc] at h₃ h₄
  have hc := (label_extension (by omega : N/2 ≤ i+2*u.val)
    (by omega : N/2 ≤ j+2*u.val) h₃).mp h₄
  unfold Nat.ModEq at hc
  rwa [Nat.mod_eq_of_lt (hN _ (mem_Ico.mpr ⟨by omega,by omega⟩) :
      blockNumerator (i+2*u.val) 2 < _),
    Nat.mod_eq_of_lt (hN _ (mem_Ico.mpr ⟨by omega,by omega⟩) :
      blockNumerator (j+2*u.val) 2 < _)] at hc

theorem pairShannonCriterion_proof : pairShannonCriterion := by
  intro h
  apply wordShannonCriterion_proof
  intro ε he K
  refine ((h ε he K).and_eventually pairWord_cost).mono ?_
  rintro N ⟨⟨k,hk,I,hi,hI,ht⟩,hu⟩
  exact ⟨N/2,2,k,by omega,by decide,hk,I,hi,hI,ht.trans (hu k I hi)⟩

end RokickiConstant.GapCarry
