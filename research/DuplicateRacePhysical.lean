/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DuplicateRaceTransfer
import research.PrimePairUniform
import research.PrimePairLoss
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Bounding the unmarked contribution by the uniform prime-pair sieve -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open MarkedMoments PrimeTupleSelberg PNT

private theorem count_pairs (H N : ℕ) :
    (∑ k ∈ range N, ((range (N-(k+1))).filter fun m ↦
      oddPrime (m+(k+1)) - oddPrime m ≤ H).card) ≤
      ∑ h ∈ Ioc 0 H, primeCount (fun p ↦ (p+h).Prime) (oddPrime N) := by
  classical
  unfold primeCount
  rw [← card_sigma (σ := fun _ ↦ ℕ), ← card_sigma (σ := fun _ ↦ ℕ)]
  refine card_le_card_of_injOn
    (fun x ↦ ⟨oddPrime (x.2+(x.1+1)) - oddPrime x.2, oddPrime x.2⟩) ?_ ?_
  · rintro ⟨k,m⟩ h
    simp only [mem_coe, mem_sigma, mem_range, mem_filter, mem_Ioc] at h ⊢
    have hp := oddPrime_strictMono (show m < m+(k+1) by omega)
    refine ⟨⟨by omega,h.2.2⟩,oddPrime_strictMono (by omega),prime_oddPrime _,?_⟩
    rw [Nat.add_sub_of_le hp.le]
    exact prime_oddPrime _
  · rintro ⟨k,m⟩ _ ⟨l,n⟩ _ he
    have hmn : oddPrime m = oddPrime n := congrArg (fun x ↦ x.2) he
    obtain rfl := oddPrime_strictMono.injective hmn
    have hk := oddPrime_strictMono (show m < m+(k+1) by omega)
    have hl := oddPrime_strictMono (show m < m+(l+1) by omega)
    have ha : oddPrime (m+(k+1)) - oddPrime m =
        oddPrime (m+(l+1)) - oddPrime m := congrArg Sigma.fst he
    have := oddPrime_strictMono.injective (show oddPrime (m+(k+1)) = oddPrime (m+(l+1)) by omega)
    rw [show k = l by omega]

private theorem physical_count (H N : ℕ) (hh : 0 < H) (hn : 0 < N) :
    offDiag (fun _ ↦ 1) H N 1 ≤
      (∑ h ∈ Ioc 0 H, (primeCount (fun p ↦ (p+h).Prime) (oddPrime N) : ℝ)) / N := by
  let A (k : ℕ) := (range (N-(k+1))).filter fun m ↦ oddPrime (m+(k+1)) - oddPrime m ≤ H
  have he (k : ℕ) : ∑ m ∈ range (N-(k+1)), (overlap H m (m+(k+1)) : ℝ) ≤ H * (A k).card := by
    have h (m : ℕ) : (overlap H m (m+(k+1)) : ℝ) ≤
        if oddPrime (m+(k+1)) - oddPrime m ≤ H then (H:ℝ) else 0 := by
      unfold overlap
      split
      · exact Nat.cast_le.mpr (Nat.sub_le _ _)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact (sum_le_sum fun m _ ↦ h m).trans_eq (by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm])
  simp only [offDiag, one_pow, one_mul, mul_one, ← sum_div]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum fun k _ ↦ he k) (by positivity))
  rw [← mul_sum, mul_div_mul_left _ _ (by positivity : (H:ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count_pairs H N

/-- At any fixed logarithmic multiple the unmarked normalized sum stays bounded. -/
theorem physical_bounded (B : ℕ) (hb : 0 < B) :
    ∃ C : ℝ, ∀ᶠ N in atTop, offDiag (fun _ ↦ 1) (width B N) N 1 ≤ C := by
  obtain ⟨C,hc,hu⟩ := uniformPairLaw_proof
  obtain ⟨A,ha,hl⟩ := pairLossLaw_proof
  let L := 2/log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C * 32 * L * (A * (2 * B * L)),?_⟩
  filter_upwards [guard_le, oddPrime_strictMono.tendsto_atTop.eventually hu,
    eventually_ge_atTop 2] with N hg hp hn
  let H := width B N
  have hh : 0 < H := by unfold H width; positivity
  have hn' : 0 < N := by omega
  have hlN : log 2 ≤ log N := log_le_log (by positivity) (by exact_mod_cast hn)
  have hlog := h2.trans_le hlN
  have hs : (Nat.log 2 N : ℝ) + 1 ≤ L * log N := by
    have h := natLog_le_logb N 2
    rw [logb, Nat.cast_ofNat] at h
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith [(le_div_iff₀ h2).mp h]
  have hx : (oddPrime N : ℝ) ≤ 32 * N * (L * log N) := by
    refine (Nat.cast_le.mpr hg).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hH : (H : ℝ) ≤ B * (L * log N) := by
    unfold H width
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hroot : √(H:ℝ) ≤ H := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by exact_mod_cast hh) (by decide)⟩
  have hb' : ∑ h ∈ Ioc 0 H, pairLoss h ≤ A * (2 * B * L * log N) := by
    refine (hl 0 H (by omega)).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
    rw [Nat.sub_zero]
    linarith
  have he : log N ≤ log (oddPrime N) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (oddPrime_strictMono.id_le _))
  refine (physical_count H N hh hn').trans ?_
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ 2 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le he 2) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun h hH ↦ hp h (mem_Ioc.mp hH).1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le)
    (by positivity)).trans_eq ?_
  ring

theorem normal_of_physical (h : physicalUpper) : rokickiConstant.IsNormal 2 := by
  apply normal_of_tests
  intro J hj K
  obtain ⟨B,hb,D,_,hu⟩ := h J hj (K+1)
  obtain ⟨C,hc⟩ := physical_bounded B (by omega)
  exact ⟨fun _ ↦ B,D,1,C,by norm_num,hc.mono fun _ hn ↦ ⟨(Nat.le_succ _).trans hb,hn⟩,hu⟩

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.physical_bounded
#print axioms RokickiConstant.DampedRace.normal_of_physical
