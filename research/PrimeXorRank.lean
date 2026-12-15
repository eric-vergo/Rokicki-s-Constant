/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorBridgeTargets
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # A first moment of the index lag with exponentially decreasing physical weights -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open MarkedMoments PrimeTupleSelberg PNT

theorem band_le {L m n B : ℕ} (hl : 0 < L) :
    band L m n ≤ B ↔ oddPrime n - oddPrime m ≤ B * L := by
  rw [band, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hl, Nat.succ_mul]
  omega

theorem band_small {L m n : ℕ} (hl : 0 < L) :
    band L m n ≤ oddPrime n :=
  (band_le hl).mpr ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hl))

private noncomputable def region (N k B : ℕ) :=
  (range (N-(k+1))).filter (fun m ↦ band (depth N) m (m+(k+1)) = B)

/-- Count each middle index separately and keep the exact physical band. -/
private theorem band_triples (N B : ℕ) :
    (∑ k ∈ range N, (region N k B).card * k) ≤
      ∑ h ∈ Ioc 0 (B * depth N), ∑ d ∈ Ioc h (B * depth N),
        primeCount (fun p ↦ (p+h).Prime ∧ (p+d).Prime) (oddPrime N) := by
  classical
  have e (k : ℕ) : (region N k B).card * k =
      ∑ _m ∈ region N k B, (range k).card := by simp
  simp only [e,primeCount,← card_sigma (σ := fun _ ↦ ℕ)]
  rw [← card_sigma (σ := fun _ ↦ Σ _ : ℕ, ℕ),← card_sigma (σ := fun _ ↦ Σ _ : ℕ, ℕ)]
  refine card_le_card_of_injOn (fun x ↦
    ⟨oddPrime (x.2.1+(x.2.2+1)) - oddPrime x.2.1,
     oddPrime (x.2.1+(x.1+1)) - oddPrime x.2.1, oddPrime x.2.1⟩) ?_ ?_
  · rintro ⟨k,m,l⟩ h
    simp only [mem_coe,mem_sigma,region,mem_filter,mem_range,mem_Ioc] at h ⊢
    have ha := oddPrime_strictMono (show m < m+(l+1) by omega)
    have hb := oddPrime_strictMono (show m+(l+1) < m+(k+1) by omega)
    have hc := (band_le (show 0 < depth N from Nat.succ_pos _)).mp h.2.1.2.le
    refine ⟨⟨by omega,by omega⟩,⟨by omega,hc⟩,oddPrime_strictMono (by omega),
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

private theorem band_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ B : ℕ,
      (∑ k ∈ range N, ((region N k B).card:ℝ) * k) ≤ C * N * (B:ℝ)^2 := by
  obtain ⟨C,hc,hu⟩ := uniformTripleLaw_proof
  obtain ⟨A,ha,hl⟩ := tripleLossLaw_proof
  let L := 2/log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C*32*A*L^3,by positivity,?_⟩
  filter_upwards [guard_le, oddPrime_strictMono.tendsto_atTop.eventually hu,
    eventually_ge_atTop 2] with N hg hp hn B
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
  have hH : ((B * depth N : ℕ) : ℝ) ≤ B * (L * log N) := by
    unfold depth
    push_cast
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have he : log N ≤ log (oddPrime N) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (oddPrime_strictMono.id_le _))
  have htr := Nat.cast_le (α:=ℝ) |>.mpr (band_triples N B)
  push_cast at htr
  refine htr.trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ 3 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le he 3) (by positivity)).trans ?_
  simp only [sum_mul]
  refine (sum_le_sum fun h hh ↦ sum_le_sum fun d hd ↦
    hp h d (mem_Ioc.mp hh).1 (mem_Ioc.mp hd).1).trans ?_
  simp only [← mul_sum]
  have hb' := (hl (B*depth N)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg _) hH 2) ha.le)
  refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le)
    (by positivity)).trans_eq ?_
  ring

theorem weightedRankBound_proof : weightedRankBound := by
  let g (B : ℕ) : ℝ := (B:ℝ)^2 * (1/2:ℝ)^B
  have hg : Summable g := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have hp : 0 ≤ ∑' B, g B := tsum_nonneg fun _ ↦ by unfold g; positivity
  obtain ⟨C,hc,hu⟩ := band_mass
  refine ⟨C*((∑' B, g B)+1), by positivity, ?_⟩
  filter_upwards [hu] with N hn
  let P := range (oddPrime N+1)
  have he (k m : ℕ) (hm : m ∈ range (N-(k+1))) :
      weight N m (m+(k+1)) * k = ∑ B ∈ P,
        if band (depth N) m (m+(k+1)) = B then (1/2:ℝ)^B * k else 0 := by
    have ht : band (depth N) m (m+(k+1)) ∈ P := mem_range.mpr
      (Nat.lt_succ_of_le ((band_small (Nat.succ_pos _)).trans
        (oddPrime_strictMono.monotone (by have := mem_range.mp hm; omega))))
    rw [sum_ite_eq, ite_eq_left ht]
    rfl
  have hband (k : ℕ) : (∑ m ∈ range (N-(k+1)), weight N m (m+(k+1)) * k) =
      ∑ B ∈ P, ((region N k B).card:ℝ) * k * (1/2:ℝ)^B := by
    rw [sum_congr rfl (he k), sum_comm]
    apply sum_congr rfl
    intro B _
    rw [← sum_filter,sum_const,nsmul_eq_mul,region]
    ring
  rw [sum_congr rfl (fun k _ ↦ hband k),sum_comm]
  simp only [← sum_mul]
  refine (sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_right (hn B)
    (show 0 ≤ (1/2:ℝ)^B by positivity)).trans ?_
  simp only [mul_assoc,← mul_sum]
  have hh := hg.sum_le_tsum P (fun _ _ ↦ by unfold g; positivity)
  have h := mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right zero_le_one))
    (show 0 ≤ C*N by positivity)
  unfold g at *
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.weightedRankBound_proof
