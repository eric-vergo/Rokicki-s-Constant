/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTargets
import RokickiConstantPNT.CharacterSums

/-! # Separating the two types of equal pairs using modulus four -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

theorem index_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), f p =
      ∑ i ∈ Ico n (2*n), f (oddPrime i) := by
  rw [intervalPrimes, sum_filter, sum_Ico_eq_sub _ (oddPrime_strictMono.monotone
    (by omega : n ≤ 2*n)), ← sum_filter, ← sum_filter, PNT.sum_range_oddPrime,
    PNT.sum_range_oddPrime, sum_Ico_eq_sub _ (by omega : n ≤ 2*n)]
  ring

theorem interval_count (n : ℕ) :
    (intervalPrimes (oddPrime n) (oddPrime (2*n))).card = n := by
  simpa [show 2*n-n=n by omega] using index_sum n (fun _ ↦ 1)

private noncomputable def digit (a i : ℕ) : ℝ := if rokickiDigit i = a then 1 else 0

private theorem count_lower {n R a : ℕ} {V : ℝ} (hr : 4 ≤ R) (ha : a ≤ 1)
    (hv : primeMeanError R 1 (oddPrime n) (oddPrime (2*n)) V) :
    (n : ℝ) / 2 - V ≤ ∑ i ∈ Ico n (2*n), digit a i := by
  obtain ⟨E,he,hq,hs⟩ := hv
  have h4 : 4 ∈ testModuli R 1 := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hr⟩,by decide⟩
  have he4 := (single_le_sum (f := E) (fun i _ ↦ he i) h4).trans hs
  let r := 1+2*a
  have hr' : Nat.Coprime 4 r := by unfold r; interval_cases a <;> decide
  have h := (abs_le.mp (hq _ h4 r hr')).1
  rw [interval_count, show Nat.totient 4 = 2 by decide, Nat.cast_ofNat, ← sum_boole, index_sum] at h
  have hf (i : ℕ) : (if oddPrime i ≡ r [MOD 4] then (1:ℝ) else 0) = digit a i := by
    unfold digit rokickiDigit
    change (if oddPrime i % 4 = r % 4 then (1:ℝ) else 0) =
      if (if oddPrime i % 4 = 3 then 1 else 0 : ℕ) = a then 1 else 0
    unfold r
    rcases oddPrime_mod_four i with hi | hi <;> interval_cases a <;> norm_num [hi]
  simp_rw [hf] at h
  linarith

private theorem edge {a u v d : ℕ} (h : v-u ≤ d) :
    ∑ i ∈ Ico u v, digit a i ≤ d := by
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun i _ ↦ ?_)).trans ?_
  · unfold digit
    split <;> norm_num
  · simpa using (show ((v-u : ℕ) : ℝ) ≤ d by exact_mod_cast h)

private theorem pair_indicator {a : ℕ} (ha : a ≤ 1) (i j : ℕ) :
    (if rokickiDigit i = rokickiDigit j then (1:ℝ) else 0) + digit a i + digit a j =
      1 + 2 * (if rokickiDigit i = a ∧ rokickiDigit j = a then (1:ℝ) else 0) := by
  unfold digit
  have hi := rokickiDigit_le_one i
  have hj := rokickiDigit_le_one j
  generalize rokickiDigit i = x at *
  generalize rokickiDigit j = y at *
  interval_cases x <;> interval_cases y <;> interval_cases a <;> norm_num

theorem balance {n d R a : ℕ} {V : ℝ} (hr : 4 ≤ R) (hd : d ≤ n) (ha : a ≤ 1)
    (hv : primeMeanError R 1 (oddPrime n) (oddPrime (2*n)) V) :
    (lagMatches n d : ℝ) ≤ 2 * lagCount n d a + 2 * V + d := by
  have he := sum_congr (s₁ := Ico n (2*n-d)) rfl (fun i _ ↦ pair_indicator ha i (i+d))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_boole, sum_const,
    nsmul_eq_mul, mul_one, ← mul_sum, sum_boole, sum_Ico_add' (digit a),
    Nat.sub_add_cancel (by omega), Nat.card_Ico, show 2*n-d-n = n-d by omega, Nat.cast_sub hd] at he
  have hu := sum_Ico_consecutive (digit a) (by omega : n ≤ 2*n-d) (Nat.sub_le (2*n) d)
  have hv' := sum_Ico_consecutive (digit a) (by omega : n ≤ n+d) (by omega : n+d ≤ 2*n)
  unfold lagMatches lagCount
  linarith only [he,hu,hv',count_lower hr ha hv,
    edge (a := a) (by omega : 2*n - (2*n-d) ≤ d), edge (a := a) (by omega : n+d-n ≤ d)]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.balance
