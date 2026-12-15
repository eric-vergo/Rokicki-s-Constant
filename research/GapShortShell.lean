/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapShortBudget
import research.PrimeTripleMoment

/-! # Uniform short tuples anchored on an actual prime shell -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg PNT

private theorem tuple_constant {k B : ℕ} {l : ℝ} (hl : 200 ≤ l)
    (hk : 0 < k) (hr : ((2*k+1:ℕ):ℝ) ≤ 3*l^2) (hb : (B:ℝ) ≤ l^6) :
    6*(320*((2*k+1:ℕ):ℝ)*B)^(2*k+1) ≤ l^(31*k) := by
  have ha : 1 ≤ l := by linarith
  have hp := zero_lt_one.trans_le ha
  have hw : 320*((2*k+1:ℕ):ℝ)*B ≤ l^10 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤320))
      hb (Nat.cast_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (show 960 ≤ l^2 by nlinarith)
      (pow_nonneg hp.le 8)]
  have he : (320*((2*k+1:ℕ):ℝ)*B)^(2*k+1) ≤ (l^10)^(3*k) :=
    (pow_le_pow_left₀ (by positivity) hw _).trans
      (pow_le_pow_right₀ (one_le_pow₀ ha) (by omega))
  have hu : 6 ≤ l^k := (show 6 ≤ l by linarith).trans (le_self_pow₀ ha hk.ne')
  refine (mul_le_mul hu he (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_mul,← pow_add,show k+10*(3*k)=31*k by omega]

theorem short_shell {N : ℕ} (hn : 1 < N) (hp : (allPrime (3*N):ℝ) ≤ 6*N*log N)
    {l : ℝ} (hl' : 200 ≤ l) (he' : log (log N) ≤ l) (hrange : l^4 ≤ log N)
    {k : ℕ} (hk : 0 < k) (he : (k:ℝ) ≤ l^2) (T : Finset ℕ) (hc : T.card = 2*k+1)
    (hw : ∀ t ∈ T, (t:ℝ) ≤ l^4*log N) :
    (primeCount (fun p ↦ ∀ t ∈ T, (p+t).Prime) (allPrime (3*N)):ℝ) * log N^(2*k)
      ≤ N * l^(31*k) := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let X := allPrime (3*N)
  have ha : 1 ≤ l := by linarith
  have hx := (one_le_pow₀ ha (n := 4)).trans hrange
  have hX : N ≤ X := (show N ≤ 3*N by omega).trans (hm.id_le _)
  have h₁ := zero_lt_one.trans_le hx
  have h₂ := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hX)
  have h₃ := h₁.trans_le h₂
  have h₅ : 0 ≤ l := by linarith
  have h₄ : log (log X) ≤ 2*l := by
    have hu : log X ≤ 3*log N := by
      refine (log_le_log (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (hn.trans_le hX)) : 0 < (X:ℝ)) hp).trans ?_
      rw [log_mul (by positivity) h₁.ne',log_mul (by norm_num) (by positivity)]
      linarith only [log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num),
        he',hrange,pow_le_pow_right₀ ha (show 1 ≤ (4:ℕ) by decide),hl']
    refine (log_le_log h₃ hu).trans ?_
    rw [log_mul (by norm_num) h₁.ne']
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),he',hl']
  have hr : ((2*k+1:ℕ):ℝ) ≤ 3*l^2 := by
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    change (k:ℝ) ≤ l^2 at he
    push_cast
    linarith
  have hv : ((2*k+1:ℕ):ℝ)*log (log X) ≤ log X/2 := by
    refine (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ 2*l by positivity),
      mul_le_mul_of_nonneg_right hl' (pow_nonneg h₅ 3),h₂,hrange,pow_nonneg h₅ 3]
  obtain ⟨hB,hD⟩ := short_budget hx hl' he' (hc ▸ hr : (T.card:ℝ) ≤ 3*l^2) hw
  rw [hc] at hB
  have hh := shortTupleLaw_proof X _ _ (hn.trans_le hX) (by omega : 0 < 2*k+1)
    hv hB T hc hD
  apply le_of_mul_le_mul_right _ h₁
  rw [mul_assoc,← pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le h₂ _) (Nat.cast_nonneg _)).trans
    (hh.trans ?_)
  have ha := tuple_constant hl' hk hr (Nat.floor_le (pow_nonneg h₅ 6))
  refine (mul_le_mul_of_nonneg_left hp (by positivity :
    0 ≤ (320*((2*k+1:ℕ):ℝ)*⌊l^6⌋₊)^(2*k+1))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ N*log N by positivity)]

end RokickiConstant.GapCarry
