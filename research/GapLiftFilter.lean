/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftIndex

/-! # Affine correction for the two lengths of retained prefix -/

open Finset
namespace RokickiConstant.GapModel

variable {m b : ℕ} [NeZero m]

lemma filtered_primes (m : ℕ) [NeZero m] (b : ℕ) (w : (ZMod m)ˣ → ℚ) :
    filteredReading primes m b w = Real.weightedResidueConstant m b w := by
  simp only [filteredReading, Real.weightedResidueConstant, prime_letter]

private lemma filtered_cut (x : ℕ → ℕ) (k : ℕ) (hb : 2 ≤ b) (w : (ZMod m)ˣ → ℚ) :
    filteredReading x m b w - filteredPrefix x m k b w =
      (∑' i : ℕ, (w (letter x m (i+kept x m k)) : ℝ) / b^(i+1)) / b^kept x m k := by
  have hs := summable_comp_div_pow hb (letter x m) (fun u ↦ (w u : ℝ))
  unfold filteredReading filteredPrefix
  push_cast
  rw [← hs.sum_add_tsum_nat_add (kept x m k),add_sub_cancel_left,← tsum_div_const]
  refine tsum_congr fun i ↦ ?_
  rw [div_div,← pow_add,Nat.add_right_comm i (kept x m k) 1]

private lemma affine_membership {X Y : ℝ} {a r c : ℚ}
    (hr : r ≠ 0) (h : X = a + (r:ℝ) * (Y-c)) (K : IntermediateField ℚ ℝ) :
    X ∈ K ↔ Y ∈ K := by
  have rat (q : ℚ) : (q:ℝ) ∈ K := by simp
  constructor
  · intro hx
    have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
    have hi : Y = (X-a)/r+c := by rw [h,add_sub_cancel_left,mul_div_cancel_left₀ _ hr',sub_add_cancel]
    rw [hi]
    exact K.add_mem (K.div_mem (K.sub_mem hx (rat a)) (rat r)) (rat c)
  · intro hy
    rw [h]
    exact K.add_mem (rat a) (K.mul_mem (rat r) (K.sub_mem hy (rat c)))

theorem filteredLaw_proof : filteredLaw := by
  intro M N x y hx m hm
  refine ⟨exists_alignment hx,?_⟩
  intro k hk b hb w X Y
  have hr : shiftFactor x m k b ≠ 0 := by unfold shiftFactor; positivity
  have ht (n : ℕ) : letter x m (n+kept x m k) = letter primes m (n+kept primes m k) := by
    apply Units.ext
    rw [letter_tail (unit_of_aligned hk),letter_tail (k := k) (fun i hi ↦ (hk i hi).2)]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (hk _ (by omega)).1
  have hf : X = (filteredPrefix x m k b w : ℝ) + shiftFactor x m k b *
      (Y - filteredPrefix primes m k b w) := by
    dsimp only [X,Y]
    rw [← filtered_primes,← sub_eq_iff_eq_add',filtered_cut x k hb,filtered_cut primes k hb]
    simp_rw [ht]
    unfold shiftFactor
    push_cast
    field_simp
  have ha := affine_membership hr hf
  refine ⟨hf,ha,?_,?_⟩
  · have hc : ⇑(algebraMap ℚ ℝ) = (Rat.cast : ℚ → ℝ) := by ext; simp
    simpa only [IntermediateField.mem_bot, hc, Irrational] using
      not_congr (ha ⊥)
  · simpa only [mem_algebraicClosure_iff, Transcendental] using
      not_congr (ha (algebraicClosure ℚ ℝ))

theorem keptLaw_proof : keptLaw := by
  intro M N x y hx m hm
  constructor
  · intro h k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hi : (x k).Coprime m → (primes k).Coprime m := by
        intro hu
        by_cases hd : primes k ∣ m
        · rwa [← hx.2.1 k (h k hd)]
        · exact (Nat.prime_nth_prime k).coprime_iff_not_dvd.mpr hd
      rw [kept_succ,kept_succ]
      split_ifs <;> omega
  · intro hd
    have he (i : ℕ) : x i ≡ primes i [MOD m] := (hx.2.2.1 i).2.of_dvd hd
    have hu : (fun i ↦ (x i).Coprime m) = fun i ↦ (primes i).Coprime m :=
      funext fun i ↦ congrArg (· = 1) (he i).gcd_eq
    constructor
    · intro k
      unfold kept
      simp only [hu]
    · intro b w
      have hl (i : ℕ) : letter x m i = letter primes m i := by
        obtain ⟨k,hk⟩ := exists_alignment (m := m) hx
        apply Units.ext
        rw [letter_cast (unit_of_aligned hk),letter_cast (k := k) (fun j hj ↦ (hk j hj).2),hu]
        exact (ZMod.natCast_eq_natCast_iff ..).mpr (he _)
      rw [← filtered_primes]
      simp only [filteredReading,hl]

end RokickiConstant.GapModel
