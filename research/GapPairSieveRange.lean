/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairOrdered
import research.PrimeTupleVariable

/-! # A single sieve bound for all logarithmically growing packet lengths -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open PNT PrimeTupleSelberg PrimeGapDensity

private theorem shell_range :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, (h:ℝ)+1 ≤ 3*log (log N) →
    ∀ T : Finset ℕ, T.card = h+1 →
    (primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) (allPrime (3*N)):ℝ)*log N^h ≤
      6*exp (128*((h:ℝ)+1)^6)*N*∏ d ∈ differences T, tripleLoss d := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht : Tendsto (fun N : ℕ ↦ allPrime (3*N)) atTop atTop :=
    hm.tendsto_atTop.comp (tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega)
      tendsto_id)
  have hd : Tendsto (fun X : ℕ ↦ log (log X)^2/log X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [prime_at_triple,eventually_gt_atTop 1,
    ht.eventually (hd.eventually_le_const (by norm_num : (0:ℝ) < 1/6))] with N hp hn hd' h hh T hc
  let X := allPrime (3*N)
  have he : N ≤ X := (show N ≤ 3*N by omega).trans (hm.id_le _)
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have hl := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr he)
  have hx' := hx.trans_le hl
  have hs : ((h+1:ℕ):ℝ) ≤ 3*log (log X) := by
    push_cast
    linarith only [hh,log_le_log hx hl]
  have hv : ((h+1:ℕ):ℝ)*log (log X) ≤ log X/2 := by
    have hu : 0 ≤ log (log X) := by linarith [Nat.cast_nonneg (α := ℝ) (h+1)]
    linarith only [mul_le_mul_of_nonneg_right hs hu,(div_le_iff₀ hx').mp hd']
  have hw := variableDimensionLaw_proof X _ (hn.trans_le he) (Nat.succ_pos h) hv T hc
  have hw' : 0 ≤ ∏ d ∈ differences T, tripleLoss d :=
    prod_nonneg fun _ hd ↦ zero_le_one.trans (one_le_tripleLoss (difference_pos hd))
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc,← pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hl _) (Nat.cast_nonneg _)).trans
    (hw.trans ?_)
  rw [Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity :
    0 ≤ exp (128*((h:ℝ)+1)^6))) hw').trans_eq ?_
  ring

theorem ordered_packet_count :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, (h:ℝ)+1 ≤ 3*log (log N) →
      ∀ H : ℕ, ∀ v : ℝ, 1 ≤ v → ∀ I ⊆ Ico N (2*N),
      (∀ i ∈ I, primeOffset i h ≤ H) → (∀ i ∈ I, controlled h H (v^2) i) →
      (I.card:ℝ)*log N^h ≤ ((I.image (packetTuple h)).card:ℝ) *
        (6*exp (128*((h:ℝ)+1)^6)*N*v^(h*(h+1))) := by
  filter_upwards [shell_range,eventually_gt_atTop 1] with N hN hn h hh H v hv I hi hb he
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let F (T : Finset ℕ) := I.filter fun i ↦ packetTuple h i = T
  have hg (T : Finset ℕ) : (F T).card ≤
      primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) (allPrime (3*N)) := by
    unfold primeCount
    refine card_le_card_of_injOn allPrime ?_ hm.injective.injOn
    intro i hu
    obtain ⟨hui,rfl⟩ := mem_filter.mp hu
    have := mem_Ico.mp (hi hui)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨hm (by omega), Nat.prime_nth_prime _,packetTuple_prime i h⟩
  have ht (T) (ht : T ∈ I.image (packetTuple h)) :
      ((F T).card:ℝ)*log N^h ≤ 6*exp (128*((h:ℝ)+1)^6)*N*v^(h*(h+1)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hg _)) (by positivity)).trans
      ((hN h hh _ (packetTuple_card h i)).trans
        (mul_le_mul_of_nonneg_left (ordered_loss hv (hb i hi) (he i hi)) (by positivity)))
  have hu := sum_le_sum ht
  unfold F at hu
  rwa [← sum_mul,← Nat.cast_sum,← card_eq_sum_card_fiberwise
    (fun i hi ↦ mem_image_of_mem (packetTuple h) hi),sum_const,nsmul_eq_mul] at hu

end RokickiConstant.GapCarry
