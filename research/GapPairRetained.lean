/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRetainedTargets
import research.GapPairRanks
import research.GapPhaseCode

/-! # Uniform pair information bounds on a retained sample -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

theorem pairCode {N k : ℕ} {I : Finset ℕ} (hi : I ⊆ Ico N (2*N-2*k))
    (hn : 1 < N) {f : ℕ → ℕ} (hf : Function.Injective f) {δ : ℝ}
    (hc : ∑ i ∈ Ico N (2*N), ((f (halfPair i):ℝ)+1) ≤ (3/2-δ)*(N*log N))
    {m : ℝ} (hm : 0 < m) (ha : (I.card:ℝ) ≤ m) (hbm : m ≤ N)
    (hx : 1 ≤ log N) :
    sampleCost I (pairWord k) ≤ k*m*(log (N*log N/(2*m)) + 1 + log 3 - δ/(3/2)) := by
  have hx' := zero_lt_one.trans_le hx
  let r (i : ℕ) (u : Fin k) := f (halfPair (i+2*u.val))
  let M := 3*(N*log N/(2*m))
  have hM : 0 < M := by unfold M; positivity
  have hd (i) (hi' : i ∈ I) (j) (hj : j ∈ I) (_ : i%1=j%1) (he : r i = r j) :
      pairWord k i = pairWord k j := by
    have := (mem_Ico.mp (hi hi')).1
    have := (mem_Ico.mp (hi hj)).1
    funext u
    unfold pairWord
    rw [← halfPair_exact (by omega), ← halfPair_exact (by omega)]
    exact congrArg (2 * ·) (hf (congrFun he u))
  refine (phase_code_bound _ (by decide : 0 < 1) r hM hd).trans ?_
  rw [Nat.cast_one,log_one,mul_zero,zero_add]
  have ha (u : Fin k) :
      ∑ i ∈ I, (log M + ((r i u:ℝ)+1)/M) ≤
        m*(log (N*log N/(2*m))+1+log 3-δ/(3/2)) := by
    have hs : I.image (fun i ↦ i+2*u.val) ⊆ Ico N (2*N) := by
      intro j hj
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
      have := mem_Ico.mp (hi hi')
      exact mem_Ico.mpr (by omega)
    have hb := (sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ (f (halfPair i):ℝ)+1) hs (by intros; positivity)).trans hc
    rw [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)] at hb
    have hg : 1 ≤ M := by
      unfold M
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [hbm,hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
    refine (add_le_add (mul_le_mul_of_nonneg_right ha
      (log_nonneg hg)) (div_le_div_of_nonneg_right hb hM.le)).trans ?_
    unfold M
    rw [log_mul (by norm_num) (by positivity)]
    apply le_of_eq
    field_simp
    ring
  refine (sum_le_sum (fun u _ ↦ ha u)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]


theorem pairRetainedLaw_proof : pairRetainedLaw := by
  obtain ⟨δ,hδ,h⟩ := pair_rank_gain
  refine ⟨δ/(3/2),by positivity,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,eventually_gt_atTop 1,hl.eventually_ge_atTop 1] with N hN hn hx k I hi he
  obtain ⟨f,hf,hc⟩ := hN
  exact pairCode hi hn hf hc (Nat.cast_pos.mpr (card_pos.mpr he)) le_rfl
    (Nat.cast_le.mpr ((card_le_card hi).trans (by rw [Nat.card_Ico]; omega))) hx

theorem sampleCost_card {α : Type} [DecidableEq α] (I : Finset ℕ) (Y : ℕ → α) :
    sampleCost I Y ≤ I.card*log I.card := by
  unfold sampleCost
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  have he : 0 < (I.filter fun j ↦ Y j = Y i).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hp := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
  exact log_le_log (by positivity) (div_le_self (by positivity) (by exact_mod_cast he))

theorem pairOrderLaw_proof : pairOrderLaw := by
  obtain ⟨η,hη,h⟩ := pairRetainedLaw_proof
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with N hN hn k I hi he ε _ hp
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr he)
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have hl : log (N*log N/(2*I.card)) =
      log (log N) - log 2 + log ((N:ℝ)/I.card) := by
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) hx.ne',
      log_mul (by positivity) hm.ne',log_div (by positivity) hm.ne']
    ring
  have hu := hp.trans (hN k I hi he)
  have hv := hp.trans (sampleCost_card I _)
  rw [hl] at hu hv
  dsimp
  constructor
  · apply le_of_mul_le_mul_right _ hm
    linarith only [hu]
  · apply le_of_mul_le_mul_right _ hm
    linarith only [hv]

end RokickiConstant.GapCarry
