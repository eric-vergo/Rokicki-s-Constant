/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLifts
import research.GapPairScales
import research.GapPairSieveRange

/-! # Quantitative spread of the actual pair words at the critical power -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem count_simplify {k d : ℕ} {i s x u n C A H : ℝ}
    (hs : 0 ≤ s) (hx : 1 ≤ x) (hu : 1 ≤ u) (hn : 0 ≤ n)
    (hc : 0 < C) (ha : 1 ≤ A) (hh : 0 ≤ H) (hh' : H ≤ A*u*x)
    (h : i*x^(2*k) ≤ s*(H+1)^k*(C*n*(A*u)^d)) :
    i ≤ s*((C*(2*A)^(k+d))*u^(k+d)*n)/x^k := by
  have hx' := zero_lt_one.trans_le hx
  have hu' := zero_lt_one.trans_le hu
  have ha' := zero_lt_one.trans_le ha
  have ht : 1 ≤ A*u*x := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ha hu) hx
  have hv : A*u ≤ 2*A*u := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < x^k by positivity)
  rw [mul_assoc,← pow_add,← two_mul]
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show H+1 ≤ 2*A*u*x by linarith) k) hs)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv d) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_)
  simp only [mul_pow,pow_add]
  ring

def pairDegree (k : ℕ) := k+2*k*(2*k+1)

noncomputable def pairConstant (B : ℝ) (k : ℕ) :=
  6*exp (128*(((2*k:ℕ):ℝ)+1)^6)*(2*(B*(((2*k:ℕ):ℝ)+1)))^pairDegree k

theorem uniform_pair_sets :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2*k ≤ N →
      ((2*k:ℕ):ℝ)+1 ≤ 3*log (log N) → ∀ u : ℝ, 1 ≤ u →
      ∀ S : Finset (Fin k → ℕ), ∀ I ⊆ Ico N (2*N), (∀ i ∈ I, pairWord k i ∈ S) →
      (I.card:ℝ) ≤ N/u + S.card * (pairConstant B k*u^pairDegree k*N)/(log N)^k := by
  obtain ⟨B,hB,hb⟩ := packet_scales
  refine ⟨B,hB,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb,ordered_packet_count,hl.eventually_ge_atTop 1]
    with N hN hs hx k hn hk u hu S I hi ht
  let A := B*(((2*k:ℕ):ℝ)+1)
  let C := 6*exp (128*(((2*k:ℕ):ℝ)+1)^6)
  have hC : 0 < C := by unfold C; positivity
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hB (by simp)
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  have hu' := zero_lt_one.trans_le hu
  let H := ⌊A*u*log N⌋₊
  have hr : 1 ≤ A*u := one_le_mul_of_one_le_of_one_le ha hu
  obtain ⟨J,_,hp,hq,he⟩ := hN (2*k) hn u hu
  have hj : I ∩ J ⊆ I := inter_subset_left
  have hh (i) (h : i ∈ I ∩ J) : primeOffset i (2*k) ≤ H := hp i (mem_inter.mp h).2
  have hw := hs (2*k) hk H (A*u) hr (I ∩ J) (hj.trans hi)
    hh (fun i h ↦ hq _ (mem_inter.mp h).2)
  have hv := pair_lifts S hh (fun i h ↦ ht _ (hj h))
  have hlift := hw.trans (mul_le_mul_of_nonneg_right hv
    (show 0 ≤ C*N*(A*u)^((2*k)*(2*k+1)) by positivity))
  have hb' := count_simplify (Nat.cast_nonneg _) hx hu
    (Nat.cast_nonneg _) hC ha (Nat.cast_nonneg H)
    (Nat.floor_le (mul_nonneg (zero_le_one.trans hr) hx'.le)) hlift
  have hd : I \ (I ∩ J) ⊆ Ico N (2*N) \ J := by
    intro i h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hi h₁,fun hj' ↦ h₂ (mem_inter.mpr ⟨h₁,hj'⟩)⟩
  rw [← card_sdiff_add_card_eq_card hj,Nat.cast_add]
  exact add_le_add ((Nat.cast_le.mpr (card_le_card hd)).trans he) hb'

theorem pairSmallSetLaw_proof : pairSmallSetLaw := by
  intro k
  obtain ⟨B,hB,hb⟩ := uniform_pair_sets
  refine ⟨max 1 (pairConstant B k),le_max_left ..,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hb,hl.eventually_ge_atTop (((2*k:ℕ):ℝ)+1),eventually_ge_atTop (2*k),
      eventually_gt_atTop 1] with N hN hx hn hp u hu S I hi ht
  change ((2*k:ℕ):ℝ)+1 ≤ log (log N) at hx
  have hs : ((2*k:ℕ):ℝ)+1 ≤ 3*log (log N) := by linarith [Nat.cast_nonneg (α := ℝ) (2*k)]
  refine (hN k hn hs u hu S I hi ht).trans ?_
  have he : pairDegree k ≤ k+2*(2*k+1)^2 := by unfold pairDegree; nlinarith
  have hx' := log_pos (by exact_mod_cast hp : 1 < (N:ℝ))
  have hc : 0 < pairConstant B k := by unfold pairConstant; positivity
  have hu' := zero_lt_one.trans_le hu
  gcongr
  exact le_max_right ..

end RokickiConstant.GapCarry
