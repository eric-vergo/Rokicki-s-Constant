/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModSchedule

/-! # Greedy binary filling without a divisibility chain -/

open Filter Real Topology
namespace RokickiConstant.GapModel
namespace MovingMod.Plan

variable {Q : ℕ → ℕ} {N : ℕ} {θ : ℝ} (P : Plan Q θ N)

noncomputable def weight (j : ℕ) : ℝ := Q (P.last j) / (2:ℝ)^P.edge (j+1)

lemma weight_pos (j : ℕ) : 0 < P.weight j := by
  have := P.hp (P.last j)
  unfold weight
  positivity

lemma weight_zero : Tendsto P.weight atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ErdosPrimeSeries.summable_primeSeries.tendsto_atTop_zero.comp P.last_mono.tendsto_atTop)
    (fun j ↦ (P.weight_pos j).le) ?_
  intro j
  have h := P.reserve _ (P.late j)
  have := P.cap _ (P.late j)
  have := (baseline Q P.A (P.last j)).1
  have := Nat.le_mul_of_pos_right (Q (P.last j))
    (by positivity : 0 < 2^width θ (P.last j))
  have hh : Q (P.last j) ≤ primes (P.last j) := by omega
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)

lemma ratio (j : ℕ) : P.weight j ≤ (2^P.len (j+1):ℕ)*P.weight (j+1) := by
  have hb : P.edge (j+1) + P.len (j+1) = P.edge (j+1+1) :=
    Nat.add_sub_of_le (P.rising (Nat.lt_succ_self _)).le
  have ht : (2:ℝ)^P.edge (j+1+1) = 2^P.edge (j+1)*2^P.len (j+1) := by
    rw [← pow_add,hb]
  unfold weight
  rw [ht,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (Q (P.last j):ℝ) ≤ Q (P.last (j+1)) :=
    Nat.cast_le.mpr (P.hm (P.last_mono (Nat.lt_succ_self _)).le)
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

lemma base_sum : Summable (term (base Q P.A)) := by
  apply summable_term
  intro i
  rcases le_or_gt i P.A with h|h
  · rw [fixed Q h]; omega
  have := P.reserve i h.le
  have := P.cap i h.le
  omega

lemma fill {y : ℝ} (hy : y ∈ Set.Icc 0 (P.weight 0)) :
    ∃ d, P.valid d ∧ HasSum (term (P.seq d)) ((∑' i, term (base Q P.A) i) + y) := by
  obtain ⟨d,hd,_,ht⟩ := Channel.fill (D := fun j ↦ 2^P.len j) 0 P.weight_pos P.weight_zero
    (by positivity) (fun j _ ↦ P.ratio j) y hy
  refine ⟨d,hd,?_⟩
  have he : HasSum (term (P.extra d)) y := by
    apply (P.last_mono.injective.hasSum_iff (fun i hi ↦ by simp [term,P.extra_zero d hi])).mp
    have hh : term (P.extra d) ∘ P.last = fun j ↦ P.weight j * d j := by
      funext j
      rw [Function.comp_apply,term,P.extra_at,weight,P.ends,Nat.cast_mul,div_mul_eq_mul_div]
    rw [hh]
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ mul_nonneg (P.weight_pos j).le
      (Nat.cast_nonneg _)) y).mpr ht
  convert P.base_sum.hasSum.add he using 1
  funext i
  simp [term,seq,add_div]

end MovingMod.Plan

end RokickiConstant.GapModel
