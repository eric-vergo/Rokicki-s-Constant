/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPhaseCode
import research.GapRawCost

/-! # A Shannon information ceiling under rationality -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem rationalWordCeiling_proof : rationalWordCeiling := by
  intro hq
  obtain ⟨t,ht,η,hη,hp⟩ := fixed_phase_rank hq
  refine ⟨log t,η,hη,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp hq,hl.eventually_ge_atTop (2/η),eventually_gt_atTop 1]
    with N hr hx hn L d h hL I hi hI
  obtain ⟨f,hf,hcost⟩ := hr L hL
  let M := (N:ℝ)*log N/(2*I.card)
  have hx' := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hn' : 0 < (N:ℝ) := by positivity
  have hu : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hm : 0 < M := by unfold M; positivity
  let r (i : ℕ) (u : Fin (h+1)) := f (i+d*u.val)
  have hs (u : Fin (h+1)) : I.image (fun i ↦ i+d*u.val) ⊆ Ico N (2*N) := by
    intro a ha
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
    have := mem_Ico.mp (hi hi')
    have := Nat.mul_le_mul_left d (Nat.le_of_lt_succ u.isLt)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hd (i) (h₁ : i ∈ I) (j) (h₂ : j ∈ I) (he : i%t=j%t) (hv : r i=r j) :
      signatureWord L d h i = signatureWord L d h j := by
    funext u
    exact hf _ (hs u (mem_image_of_mem _ h₁)) _ (hs u (mem_image_of_mem _ h₂))
      ((show i ≡ j [MOD t] from he).add_right _) (congrFun hv u)
  have hsize : (I.card:ℝ) ≤ N := Nat.cast_le.mpr
    ((card_le_card hi).trans (by rw [Nat.card_Ico]; omega))
  have h₀ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp
    (show 2/η ≤ log N from hx)) hn'.le
  have hv (u : Fin (h+1)) (_ : u ∈ univ) :
      ∑ i ∈ I, (log M + ((r i u:ℝ)+1)/M) ≤ I.card * (log M + 1 - η) := by
    have hc : ∑ i ∈ I, (r i u:ℝ) ≤ (1/2-η)*(N*log N) := by
      have hh := sum_le_sum_of_subset_of_nonneg (hs u)
        (f := fun i ↦ (f i:ℝ)) (fun _ _ _ ↦ Nat.cast_nonneg _)
      rw [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)] at hh
      exact hh.trans hcost
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_one,add_comm,← le_sub_iff_add_le,div_le_iff₀ hm]
    unfold M
    field_simp
    linarith only [hc,hsize,h₀]
  refine (phase_code_bound _ ht r hm hd).trans ((add_le_add le_rfl
    (sum_le_sum hv)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold M
  ring

theorem wordShannonCriterion_proof : wordShannonCriterion := by
  intro hs
  by_contra hq
  obtain ⟨B,η,he,hb⟩ := rationalWordCeiling_proof hq
  obtain ⟨H,hH⟩ := exists_nat_gt (B/(η/2))
  obtain ⟨N,⟨L,d,h,hL,_,hh,I,hi,hI,hu⟩,hn⟩ :=
    ((hs (η/2) (by positivity) H).and_eventually hb).exists
  have ht := hu.trans (hn L d h hL I hi hI)
  have hp : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  rw [mul_comm _ (I.card:ℝ),mul_assoc] at ht
  have ha := le_of_mul_le_mul_left ht hp
  have hm := (div_lt_iff₀ (by positivity : 0 < η/2)).mp
    (hH.trans_le (Nat.cast_le.mpr hh))
  linarith only [ha,hm,he]

theorem marginalShannonCriterion_proof : marginalShannonCriterion := by
  intro hs
  by_contra hq
  obtain ⟨B,η,he,hb⟩ := rationalWordCeiling_proof hq
  obtain ⟨N,⟨L,hL,I,hi,hI,hu⟩,hn,hN⟩ :=
    ((hs (B+2)).and_eventually (hb.and (eventually_gt_atTop 1))).exists
  have h := hn L 1 0 hL I (by simpa using hi) hI
  have hw (i j : ℕ) : signatureWord L 1 0 i = signatureWord L 1 0 j ↔
      pastLabel L i = pastLabel L j := by
    simp [funext_iff,signatureWord]
  simp only [sampleCost,hw,Nat.cast_zero,zero_add,one_mul] at h
  have hp : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have hl := log_le_log (show 0 < N*log N/(2*I.card) by positivity)
    (div_le_div_of_nonneg_left (by positivity) hp (by linarith))
  have := le_of_mul_le_mul_left (hu.trans h) hp
  linarith only [hl,this,he]

end RokickiConstant.GapCarry
