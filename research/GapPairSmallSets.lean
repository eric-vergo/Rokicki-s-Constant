/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLifts
import research.GapPairScales

/-! # Quantitative spread of the actual pair words at the critical power -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem count_simplify {k : ℕ} {i s x u n C A H : ℝ}
    (hs : 0 ≤ s) (hx : 1 ≤ x) (hu : 1 ≤ u) (hn : 0 ≤ n)
    (hc : 0 < C) (ha : 1 ≤ A) (hh : 0 ≤ H) (hh' : H ≤ A*u*x)
    (h : i*x^(2*k) ≤ s*(H+1)^k*(C*n*((A*u)^2)^((2*k+1)^2))) :
    i ≤ s*((C*(2*A)^(k+2*(2*k+1)^2))*u^(k+2*(2*k+1)^2)*n)/x^k := by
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
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) hv 2) ((2*k+1)^2)) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_)
  simp only [mul_pow,pow_add,pow_mul]
  ring

theorem pairSmallSetLaw_proof : pairSmallSetLaw := by
  intro k
  obtain ⟨B,hB,hb⟩ := packet_scales
  obtain ⟨C,hC,hc⟩ := controlled_tuple_count (2*k)
  let A := B*(((2*k:ℕ):ℝ)+1)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hB (by simp)
  let D := k+2*(2*k+1)^2
  refine ⟨max 1 (C*(2*A)^D),le_max_left ..,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb,hc,hl.eventually_ge_atTop 1,eventually_ge_atTop (2*k)]
    with N hN hs hx hn u hu S I hi ht
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  have hu' := zero_lt_one.trans_le hu
  let H := ⌊A*u*log N⌋₊
  have hr : 1 ≤ A*u := one_le_mul_of_one_le_of_one_le ha hu
  obtain ⟨J,_,hp,hq,he⟩ := hN (2*k) hn u hu
  have hj : I ∩ J ⊆ I := inter_subset_left
  have hh (i) (h : i ∈ I ∩ J) : primeOffset i (2*k) ≤ H := hp i (mem_inter.mp h).2
  have hw := hs H ((A*u)^2) (one_le_pow₀ hr) (I ∩ J) (hj.trans hi)
    hh (fun i h ↦ hq _ (mem_inter.mp h).2)
  have hv := pair_lifts S hh (fun i h ↦ ht _ (hj h))
  have hlift := hw.trans (mul_le_mul_of_nonneg_right hv
    (show 0 ≤ C*N*((A*u)^2)^((2*k+1)^2) by positivity))
  have hb' := count_simplify (Nat.cast_nonneg _) hx hu
    (Nat.cast_nonneg _) hC ha (Nat.cast_nonneg H)
    (Nat.floor_le (mul_nonneg (zero_le_one.trans hr) hx'.le)) hlift
  have hd : I \ (I ∩ J) ⊆ Ico N (2*N) \ J := by
    intro i h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hi h₁,fun hj' ↦ h₂ (mem_inter.mpr ⟨h₁,hj'⟩)⟩
  rw [← card_sdiff_add_card_eq_card hj,Nat.cast_add]
  refine add_le_add ((Nat.cast_le.mpr (card_le_card hd)).trans he) (hb'.trans ?_)
  gcongr
  exact le_max_right ..

end RokickiConstant.GapCarry
