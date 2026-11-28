/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasExcessTargets
import research.CrossBaseBiasOptimal

/-! # Long zero runs force unbounded additive decoding cost -/

open Filter Real

namespace RokickiConstant.CrossBase

private theorem exists_anchored_zero_run (hzero : ∀ L, ∃ n, ∀ i < L, rokickiDigit (n+i) = 0)
    (L K : ℕ) : ∃ m ≥ K, rokickiDigit m = 1 ∧ ∀ i < L, rokickiDigit (m+1+i) = 0 := by
  obtain ⟨j,hKj,hj⟩ := rokickiDigit_frequently_ne_zero K
  have hex : ∃ t, ∀ i < L, rokickiDigit (j+t+1+i) = 0 := by
    obtain ⟨a,ha⟩ := hzero (j+1+L)
    refine ⟨a, fun i hi ↦ ?_⟩
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (ha (j+1+i) (by omega))
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  change ∀ i < L, rokickiDigit (j+t+1+i) = 0 at ht
  refine ⟨j+t, by omega, ?_, ht⟩
  by_contra! hne
  have hz : rokickiDigit (j+t) = 0 := by have := rokickiDigit_le_one (j+t); omega
  obtain h | h := Nat.eq_zero_or_pos t
  · exact hj (by simpa [h] using hz)
  · apply Nat.find_min hex (show t-1 < t by omega)
    intro i hi
    cases i with
    | zero => simpa [show j+(t-1)+1 = j+t by omega] using hz
    | succ i => simpa [show j+(t-1)+1+(i+1)=j+t+1+i by omega] using ht i (by omega)

private theorem boundary_candidate {b m L : ℕ} (hb : 3 ≤ b) (hm : rokickiDigit m = 1)
    (hz : ∀ i < L, rokickiDigit (m+1+i) = 0) :
    ∃ f : ℕ → ℕ, (∀ j, f j ≤ 1) ∧ (∀ j < m, f j = rokickiDigit j) ∧ f m ≠ rokickiDigit m ∧
      |streamBias b f - distinctFailureBias b| ≤
        4*((1/2:ℝ)^(m+1+L) + (b:ℝ)/2*(1/(b:ℝ))^m) := by
  let f j := if j < m then rokickiDigit j else if j = m then 0 else 1
  have hf (j) : f j ≤ 1 := by simp only [f]; split <;> first | exact rokickiDigit_le_one j | split <;> decide
  have hp (j) (hj : j < m) : f j = rokickiDigit j := by simp [f,hj]
  refine ⟨f,hf,hp,by simp [f,hm], ?_⟩
  have hf₁ : binaryTail f (m+1) = 1 := (binaryTail_eq_one_iff hf).mpr fun j ↦ by
    simp [f, show ¬m+1+j < m by omega, show m+1+j ≠ m by omega]
  have hh : (2:ℝ)^m * (binaryTail f 0 - rokickiConstant) =
      binaryTail f m - binaryTail rokickiDigit m := by
    simpa [expansionTail, binaryTail, rokickiConstant] using
      (common_prefix_scale (by decide : 2 ≤ 2) hf rokickiDigit_le_one hp)
  have H₁ := binaryTail_succ hf m
  rw [hf₁, show f m = 0 by simp [f],Nat.cast_zero] at H₁
  have H₂ := binaryTail_succ rokickiDigit_le_one m
  rw [hm,Nat.cast_one] at H₂
  have h₂ : (2:ℝ)^(m+1)*(binaryTail f 0-rokickiConstant) = -binaryTail rokickiDigit (m+1) := by
    rw [pow_succ]; linear_combination 2*hh - H₁ + H₂
  have hneg := (binaryTail_mem_Icc rokickiDigit_le_one (m+1)).1
  have hab := congrArg abs h₂
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^(m+1)), abs_neg, abs_of_nonneg hneg] at hab
  have hX : |binaryTail f 0 - rokickiConstant| ≤ (1/2:ℝ)^(m+1+L) := by
    rw [pow_add,one_div_pow,mul_comm, ← div_eq_mul_one_div, le_div_iff₀ (by positivity),mul_comm,hab]
    simpa only [one_div_pow] using binaryTail_le_one_div_two_pow rokickiDigit_le_one hz
  have hY := sparse_prefix_error (by omega : 2 ≤ b) hf rokickiDigit_le_one hp
  rw [show expansionTail b rokickiDigit 0 = rokickiConstantBase b from expansionTail_zero] at hY
  let c := 2*((b:ℝ)-1)/(b-2:ℝ)
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hc' : c ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : streamBias b f - distinctFailureBias b = c*((binaryTail f 0-rokickiConstant) -
      (b:ℝ)/2*(expansionTail b f 0-rokickiConstantBase b)) := by
    unfold streamBias distinctFailureBias; dsimp only [c]; ring
  rw [he,abs_mul,abs_of_nonneg hc]
  apply mul_le_mul hc' _ (abs_nonneg _) (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)/2)]
  exact add_le_add hX (mul_le_mul_of_nonneg_left hY (by positivity))

private def quarticExamplePrimes : List ℕ := [383, 389, 397, 401, 409]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quarticExampleDigits (i : Fin 5) :
    rokickiDigit (74+i.val) = if i.val = 0 then 1 else 0 := by
  have hc : ∀ j : Fin 5, (quarticExamplePrimes[j.val]!).Prime ∧
      Nat.count Nat.Prime (quarticExamplePrimes[j.val]!) = 74+j.val+1 ∧
      (quarticExamplePrimes[j.val]! % 4 = 3 ↔ j.val = 0) := by decide +kernel
  obtain ⟨hp,hp',hr⟩ := hc i
  have he := Nat.nth_count hp
  rw [hp'] at he
  simp only [rokickiDigit,he,hr]

/-- The four zeros after prime 383 already defeat 76-bit absolute precision for
75 bits, for every seed of length at most 74. -/
theorem not_biasIsolates_quartic_seventyFive {S : ℕ} (hS : S ≤ 74) :
    ¬ biasIsolates 4 S 75 ((1/2:ℝ)^76) := by
  have h₁ : rokickiDigit 74 = 1 := by simpa using (quarticExampleDigits 0)
  have h₀ (i : ℕ) (hi : i < 4) : rokickiDigit (74+1+i) = 0 := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (quarticExampleDigits ⟨i+1,by omega⟩)
  obtain ⟨f,hf,hp,hn,hb⟩ := boundary_candidate (by decide : 3 ≤ 4) h₁ h₀
  norm_num at hb
  intro h
  exact hn (h f hf (fun j hj ↦ hp j (by omega)) (hb.trans (by norm_num)) 74 (by decide))

/-- Arbitrarily long original zero runs rule out every constant additive overhead. -/
theorem biasAdditivePrecisionFails_of_zero_runs
    (hzero : ∀ L, ∃ n, ∀ i < L, rokickiDigit (n+i) = 0) : biasAdditivePrecisionFails := by
  intro b hb S C
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hrate := isLittleO_pow_pow_of_lt_left (by positivity : 0 ≤ 1/(b:ℝ))
    (show 1/(b:ℝ) < 1/2 by apply one_div_lt_one_div_of_lt (by norm_num); linarith)
  let c := (1/2:ℝ)^(C+1)/(8*b)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hrate.bound hc)
  apply frequently_atTop.mpr
  intro T
  obtain ⟨m,hm,hbit,hz⟩ := exists_anchored_zero_run hzero (C+3) (max (max T S) K)
  have hmS : S ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmT : T ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmK : K ≤ m := (le_max_right _ _).trans hm
  obtain ⟨f,hf,hp,hn,hD⟩ := boundary_candidate hb hbit hz
  have hs := hK m hmK
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 1/(b:ℝ)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hs
  have hbound : 4*((1/2:ℝ)^(m+1+(C+3)) + (b:ℝ)/2*(1/(b:ℝ))^m) ≤ (1/2:ℝ)^(m+1+C) := by
    calc
      _ ≤ 4*((1/2:ℝ)^(m+1+(C+3)) + (b:ℝ)/2*(c*(1/2:ℝ)^m)) := by gcongr
      _ ≤ _ := by
        dsimp [c]
        simp only [pow_add]
        field_simp
        nlinarith [pow_pos (by norm_num : (0:ℝ)<1/2) C, pow_pos (by norm_num : (0:ℝ)<1/2) m]
  refine ⟨m+1,by omega, fun h ↦ hn (h f hf (fun j hj ↦ hp j (by omega)) (hD.trans hbound) m (by omega))⟩

/-- The first-order limit coexists with unbounded excess over one precision bit per digit. -/
theorem biasUnboundedExcessLaw_of_failure (hfail : biasAdditivePrecisionFails) :
    biasUnboundedExcessLaw := by
  intro b hb
  obtain ⟨S,hs,hl⟩ := biasBitCostLimit_proof b hb
  refine ⟨S,hl,fun C ↦ ?_⟩
  apply ((hfail b hb S C).and_eventually hs).mono
  rintro N ⟨hn,hS⟩
  by_contra! hle
  apply hn
  intro d hd hp hD
  exact hS d hd hp (hD.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle))

end RokickiConstant.CrossBase
