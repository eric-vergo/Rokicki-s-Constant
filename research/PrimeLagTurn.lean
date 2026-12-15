/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMainTargets

/-! # Cancellation on every simultaneous progression with squarefree moduli -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

theorem squarefree_lcm {j k : ℕ} (hj : Squarefree j) (hk : Squarefree k) :
    Squarefree (j.lcm k) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hj.ne_zero hk.ne_zero)
  intro p
  rw [Nat.factorization_lcm hj.ne_zero hk.ne_zero,Finsupp.sup_apply]
  exact sup_le (hj.natFactorization_le_one p) (hk.natFactorization_le_one p)

theorem dist_dvd (a b k : ℕ) : k ∣ Nat.dist a b ↔ a ≡ b [MOD k] := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h,← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem compatible_dist (a b : ℕ) : compatible a b (Nat.dist a b) := by
  intro p _
  rw [dist_dvd,← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ ⟨fun ha ↦ h.symm.trans ha,fun hb ↦ h.trans hb⟩,
    fun ha hb ↦ ha.trans hb.symm⟩

theorem turn_abs_le (i : ℕ) : |turnRe i| ≤ 1 := by
  unfold turnRe
  split_ifs <;> norm_num

private theorem period_bound (f : ℕ → ℝ) {L : ℕ} (hl : 0 < L)
    (he : ∀ i, f (i+L) = -f i) (N : ℕ) :
    ∃ n < 2*L, ∑ i ∈ Ioc 0 N, f i = ∑ i ∈ Ioc 0 n, f i := by
  have hsplit (k : ℕ) :
      ∑ i ∈ Ioc 0 (k+L), f i = (∑ i ∈ Ioc 0 L, f i) - ∑ i ∈ Ioc 0 k, f i := by
    have he' (m : ℕ) : Ioc 0 m = Ico 1 (m+1) := by ext; simp; omega
    rw [he',he',he',show k+L+1=k+1+L by omega,← sum_Ico_consecutive f
      (by omega : 1 ≤ 1+L) (by omega : 1+L ≤ k+1+L),← sum_Ico_add' f 1 (k+1) L]
    simp only [he,sum_neg_distrib,sub_eq_add_neg,add_comm 1 L]
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < 2*L
    · exact ⟨N,h,rfl⟩
    obtain ⟨n,hn,ht⟩ := ih (N-2*L) (by omega)
    refine ⟨n,hn,?_⟩
    conv_lhs => rw [show N = N-2*L+L+L by omega,hsplit,hsplit]
    linarith only [ht]

private theorem turn_period {j k : ℕ} (hj : Squarefree j) (hk : Squarefree k) :
    ∃ L, j ∣ L ∧ k ∣ L ∧ L % 4 = 2 ∧ L ≤ 2 * (j.lcm k) := by
  let m := j.lcm k
  have he : ¬ 2*2 ∣ m := Nat.squarefree_iff_prime_squarefree.mp (squarefree_lcm hj hk)
    2 Nat.prime_two
  have h₁ : j ∣ m := Nat.dvd_lcm_left ..
  have h₂ : k ∣ m := Nat.dvd_lcm_right ..
  by_cases h : m % 4 = 2
  · exact ⟨m,h₁,h₂,h,by unfold m; omega⟩
  exact ⟨2*m,dvd_mul_of_dvd_right h₁ _,dvd_mul_of_dvd_right h₂ _,by omega,le_rfl⟩

theorem progressionTurnLaw_proof : progressionTurnLaw := by
  intro a H j k hj hk
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := turn_period hj hk
  let f := fun b ↦ if j ∣ b ∧ k ∣ Nat.dist a b then turnRe b else 0
  have hf (b) : |f b| ≤ 1 := by unfold f; split; exact turn_abs_le b; norm_num
  have he (i : ℕ) : f (i+L) = -f i := by
    have hk' : k ∣ Nat.dist a (i+L) ↔ k ∣ Nat.dist a i := by
      rw [dist_dvd,dist_dvd]
      have hu : i+L ≡ i [MOD k] := by simpa using h₂.modEq_zero_nat.add_left i
      exact ⟨fun h ↦ h.trans hu,fun h ↦ h.trans hu.symm⟩
    have ht : turnRe (i+L) = -turnRe i := by
      have hu : i % 4 < 4 := Nat.mod_lt _ (by decide)
      unfold turnRe
      rw [Nat.add_mod,h₃]
      interval_cases i % 4 <;> norm_num
    simp only [f,Nat.dvd_add_left h₁,hk',ht]
    split <;> simp
  obtain ⟨n,hn,hs⟩ := period_bound f (by omega : 0 < L) he H
  have hu : |∑ b ∈ Ioc 0 H, f b| ≤ 4 := by
    rw [hs]
    unfold f
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ ↦ turn_abs_le i).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    let m := j.lcm k
    have hm : 0 < m := (squarefree_lcm hj hk).ne_zero.bot_lt
    have hc : #{b ∈ Ioc 0 n | j ∣ b ∧ k ∣ Nat.dist a b} ≤ (range 4).card := by
      refine card_le_card_of_injOn (fun b ↦ b/m) ?_ ?_
      · intro b hb
        have := (mem_Ioc.mp (mem_filter.mp hb).1).2
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by unfold m; omega))
      intro b hb c hc he
      obtain ⟨hb₁,hb₂⟩ := (mem_filter.mp hb).2
      obtain ⟨hc₁,hc₂⟩ := (mem_filter.mp hc).2
      have hu : b % m = c % m := Nat.mod_lcm (hb₁.modEq_zero_nat.trans hc₁.modEq_zero_nat.symm)
        (((dist_dvd ..).mp hb₂).symm.trans ((dist_dvd ..).mp hc₂))
      change b/m = c/m at he
      exact (Nat.mod_add_div b m).symm.trans (by rw [hu,he,Nat.mod_add_div])
    rw [card_range] at hc
    exact_mod_cast hc
  change |∑ b ∈ (Ioc 0 H).erase a, f b| ≤ 5
  by_cases ha : a ∈ Ioc 0 H
  · rw [sum_erase_eq_sub ha]
    exact (abs_sub ..).trans (by linarith only [hu,hf a])
  rw [erase_eq_of_notMem ha]
  linarith only [hu]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.progressionTurnLaw_proof
