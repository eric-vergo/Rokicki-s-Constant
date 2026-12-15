/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.AveragedRaceTargets
import research.PrimeTripleUniform
import research.PrimeTripleLoss
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # A uniform tail estimate in prime-index lag for the ordinary physical window -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open MarkedMoments PrimeTupleSelberg PNT

private noncomputable def starts (H N k : ℕ) : Finset ℕ :=
  (range (N-(k+1))).filter fun m ↦ oddPrime (m+(k+1)) - oddPrime m ≤ H

private theorem triples (H N T : ℕ) :
    (∑ k ∈ range N with T ≤ k, ∑ _m ∈ starts H N k, (range k).card) ≤
      ∑ h ∈ Ioc 0 H, ∑ d ∈ Ioc h H,
        primeCount (fun p ↦ (p+h).Prime ∧ (p+d).Prime) (oddPrime N) := by
  classical
  unfold primeCount
  simp only [← card_sigma (σ := fun _ ↦ ℕ)]
  rw [← card_sigma (σ := fun _ ↦ Σ _ : ℕ, ℕ), ← card_sigma (σ := fun _ ↦ Σ _ : ℕ, ℕ)]
  refine card_le_card_of_injOn (fun x ↦
    ⟨oddPrime (x.2.1+(x.2.2+1)) - oddPrime x.2.1,
     oddPrime (x.2.1+(x.1+1)) - oddPrime x.2.1, oddPrime x.2.1⟩) ?_ ?_
  · rintro ⟨k,m,l⟩ h
    simp only [mem_coe,mem_sigma,starts,mem_filter,mem_range,mem_Ioc] at h ⊢
    have ha := oddPrime_strictMono (show m < m+(l+1) by omega)
    have hb := oddPrime_strictMono (show m+(l+1) < m+(k+1) by omega)
    refine ⟨⟨by omega, by omega⟩,⟨by omega,by omega⟩,oddPrime_strictMono (by omega),
      prime_oddPrime _,?_⟩
    rw [Nat.add_sub_of_le ha.le, Nat.add_sub_of_le (ha.trans hb).le]
    exact ⟨prime_oddPrime _,prime_oddPrime _⟩
  · rintro ⟨k,m,l⟩ _ ⟨r,n,s⟩ _ he
    have hmn : oddPrime m = oddPrime n := congrArg (fun x ↦ x.2.2) he
    obtain rfl := oddPrime_strictMono.injective hmn
    have key (a b : ℕ) (hab : oddPrime (m+(a+1)) - oddPrime m =
        oddPrime (m+(b+1)) - oddPrime m) : a = b := by
      have ha := oddPrime_strictMono (show m < m+(a+1) by omega)
      have hb := oddPrime_strictMono (show m < m+(b+1) by omega)
      have := oddPrime_strictMono.injective (show oddPrime (m+(a+1)) = oddPrime (m+(b+1)) by omega)
      omega
    rw [key k r (congrArg (fun x ↦ x.2.1) he), key l s (congrArg Sigma.fst he)]

private theorem tail_count (H N T : ℕ) (hh : 0 < H) (hn : 0 < N) (ht : 0 < T) :
    (∑ k ∈ range N with T ≤ k,
      (∑ m ∈ range (N-(k+1)), (overlap H m (m+(k+1)) : ℝ)) / (H * (N:ℝ))) ≤
      (∑ h ∈ Ioc 0 H, ∑ d ∈ Ioc h H,
        (primeCount (fun p ↦ (p+h).Prime ∧ (p+d).Prime) (oddPrime N) : ℝ)) / N / T := by
  have he (k : ℕ) (hk : k ∈ (range N).filter (T ≤ ·)) :
      (∑ m ∈ range (N-(k+1)), (overlap H m (m+(k+1)) : ℝ)) / (H * (N:ℝ)) ≤
      (∑ _m ∈ starts H N k, ((range k).card:ℝ)) / N / T := by
    have h (m : ℕ) : (overlap H m (m+(k+1)) : ℝ) ≤
        if oddPrime (m+(k+1)) - oddPrime m ≤ H then (H:ℝ) else 0 := by
      unfold overlap
      split
      · exact Nat.cast_le.mpr (Nat.sub_le _ _)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    refine (div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ h m) (by positivity)).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (H:ℝ),
      mul_div_mul_left _ _ (by positivity : (H:ℝ) ≠ 0), le_div_iff₀ (by positivity),
      div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_filter.mp hk).2) (by positivity)
  refine (sum_le_sum he).trans ?_
  simp only [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast triples H N T

theorem rankTailLaw_proof : rankTailLaw := by
  intro B hb
  obtain ⟨C,hc,hu⟩ := uniformTripleLaw_proof
  obtain ⟨A,ha,hl⟩ := tripleLossLaw_proof
  let L := 2/log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C * 32 * L * (A * (B * L)^2),by positivity,?_⟩
  filter_upwards [guard_le, oddPrime_strictMono.tendsto_atTop.eventually hu,
    eventually_ge_atTop 2] with N hg hp hn T ht
  let H := width B N
  have hh : 0 < H := by unfold H width; positivity
  have hn' : 0 < N := by omega
  have hlN : log 2 ≤ log N := log_le_log (by positivity) (by exact_mod_cast hn)
  have hlog := h2.trans_le hlN
  have hs : (Nat.log 2 N : ℝ) + 1 ≤ L * log N := by
    have h := natLog_le_logb N 2
    rw [logb,Nat.cast_ofNat] at h
    unfold L
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    linarith [(le_div_iff₀ h2).mp h]
  have hx : (oddPrime N : ℝ) ≤ 32 * N * (L * log N) := by
    refine (Nat.cast_le.mpr hg).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hH : (H : ℝ) ≤ B * (L * log N) := by
    unfold H width
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have he : log N ≤ log (oddPrime N) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (oddPrime_strictMono.id_le _))
  refine (tail_count H N T hh hn' ht).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ 3 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le he 3) (by positivity)).trans ?_
  simp only [sum_mul]
  refine (sum_le_sum fun h hh ↦ sum_le_sum fun d hd ↦
    hp h d (mem_Ioc.mp hh).1 (mem_Ioc.mp hd).1).trans ?_
  simp only [← mul_sum]
  have hb' := (hl H).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg _) hH 2) ha.le)
  refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le)
    (by positivity)).trans_eq ?_
  ring

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.rankTailLaw_proof
