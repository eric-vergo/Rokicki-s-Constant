/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets
import research.GapSignatureRank

/-! # Mean and lower tail of the two-gap observation on the even lattice -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit PrimeTupleSelberg

noncomputable def halfPair (i : ℕ) := blockNumerator i 2 / 2

theorem halfPair_exact {i : ℕ} (hi : 1 ≤ i) : 2*halfPair i = blockNumerator i 2 := by
  have := twice_floor_tail (show 1 ≤ i+1 by omega)
  unfold halfPair
  rw [blockNumerator]
  omega

theorem halfPair_mean :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ Ico N (2*N), (halfPair i:ℝ)) / (N*log N))
      atTop (𝓝 (3/2)) := by
  have ha := shellTailLaw_proof (fun _ ↦ 0) (by simp)
  have hb := shellTailLaw_proof (fun _ ↦ 2) (by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hc := ((ha.const_mul 4).sub hb).div_const 2
  rw [show (4*1-1:ℝ)/2=3/2 by norm_num] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  have he (i) (h : i ∈ Ico N (2*N)) :
      (halfPair i:ℝ) = (4*gapTail (i+0) - gapTail (i+2))/2 := by
    have hu : 2*(halfPair i:ℝ) = blockNumerator i 2 := by
      exact_mod_cast halfPair_exact (hn.trans (mem_Ico.mp h).1)
    rw [Nat.add_zero]
    linarith only [hu,blockNumerator_add_gapTail i 2]
  rw [sum_congr rfl he,← sum_div,sum_sub_distrib,← mul_sum,sum_terminal,sum_terminal]
  ring

private theorem pair_future {i a : ℕ} (ha : halfPair i < a) :
    2 ≤ futureCount i (2*(a:ℝ)) := by
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₁ := hm (show i < i+1 by omega)
  have h₂ := hm (show i+1 < i+2 by omega)
  have h₃ : blockNumerator i 2 =
      2*(allPrime (i+1)-allPrime i)+(allPrime (i+2)-allPrime (i+1)) := by
    simp [blockNumerator,allPrime]
  unfold halfPair at ha
  let d := allPrime (i+1) - allPrime i
  let e := allPrime (i+2) - allPrime i
  have hd : d ≠ e := by unfold d e; omega
  have hu : e ≤ ⌊2*(a:ℝ)⌋₊ := Nat.le_floor
    (by exact_mod_cast (show e ≤ 2*a by unfold e; omega))
  refine (card_pair hd).symm.le.trans (card_le_card ?_)
  rw [insert_subset_iff, singleton_subset_iff]
  constructor
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold d; omega, by unfold d e at *; omega⟩, ?_⟩
    change (allPrime i + (allPrime (i+1) - allPrime i)).Prime
    rw [Nat.add_sub_of_le h₁.le]
    exact Nat.prime_nth_prime _
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold e; omega, hu⟩, ?_⟩
    change (allPrime i + (allPrime (i+2) - allPrime i)).Prime
    rw [Nat.add_sub_of_le (h₁.trans h₂).le]
    exact Nat.prime_nth_prime _

theorem halfPair_rare :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ,
      (((Ico N (2*N)).filter fun i ↦ halfPair i < a).card:ℝ) ≤ C*N*(a/log N)^2 := by
  obtain ⟨C,hC,hm⟩ := factorialMomentLaw_proof
  refine ⟨2*C,by positivity,hm.mono ?_⟩
  intro N hN a
  have hf := hN 0 (by omega) (2*(a:ℝ)) (by positivity)
  have hs : 2 * (((Ico N (2*N)).filter fun i ↦ halfPair i < a).card : ℝ) ≤
      ∑ i ∈ Ico N (2*N), (futureCount i (2*(a:ℝ)):ℝ) * (futureCount i (2*(a:ℝ)) - 1 : ℝ) := by
    rw [← sum_boole, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    split
    · rename_i hi
      have ht : (2:ℝ) ≤ futureCount i (2*(a:ℝ)) := by exact_mod_cast pair_future hi
      nlinarith
    · rcases Nat.eq_zero_or_pos (futureCount i (2*(a:ℝ))) with he|he
      · simp [he]
      have ht : (1:ℝ) ≤ futureCount i (2*(a:ℝ)) := by exact_mod_cast he
      nlinarith
  rw [mul_div_assoc,mul_pow] at hf
  linarith only [hs.trans hf]

end RokickiConstant.GapCarry
