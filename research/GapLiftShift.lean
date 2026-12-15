/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftFilter
import research.GapLiftWheel

/-! # Opposite shifts for one post-edited wheel witness -/

open Filter Finset
namespace RokickiConstant.GapModel

private lemma prime_eight : primes 8 = 23 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 23 by decide)
  rwa [show Nat.count Nat.Prime 23 = 8 by decide] at h

private lemma prime_nine : primes 9 = 29 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 29 by decide)
  rwa [show Nat.count Nat.Prime 29 = 9 by decide] at h

private lemma kept_eight {x : ℕ → ℕ} (h : ∀ i < 8, x i = primes i) (m : ℕ) :
    kept x m 8 = kept primes m 8 := by
  suffices ∀ k ≤ 8, kept x m k = kept primes m k from this 8 le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [kept_succ,kept_succ,ih (by omega),h k (by omega)]

/-- Start with a common prefix through 29. After the edit the guaranteed
common prefix ends at 19, and congruence at index eight is only needed mod 4. -/
theorem shiftExampleLaw_proof : shiftExampleLaw := by
  obtain ⟨q,z,hz,_⟩ := wheelRationalLaw_proof (4*3*23) 0 9 (by decide)
  let x := fun i ↦ if i = 8 then 27 else z i
  have he (i : ℕ) (hi : i ≠ 8) : x i = z i := by simp [x,hi]
  have h8 : z 8 = 23 := (hz.2.1 8 (by decide)).trans prime_eight
  have h9 : z 9 = 29 := (hz.2.1 9 (by decide)).trans prime_nine
  have h8' : x 8 = 27 := by simp [x]
  have h9' : x 9 = 29 := (he 9 (by decide)).trans h9
  have hp (i : ℕ) (hi : i < 8) : x i = primes i :=
    (he i (by omega)).trans (hz.2.1 i (by omega))
  have hf (i : ℕ) : primes i ≤ x i ∧ x i ≡ primes i [MOD 4] := by
    by_cases hi : i = 8
    · rw [hi,h8',prime_eight]
      decide
    rw [he i hi]
    exact ⟨(hz.2.2.1 i).1,(hz.2.2.1 i).2.of_dvd (by decide)⟩
  have ha (m : ℕ) (hm : m ∣ 4*3*23) (hm' : 0 < m) (hm'' : m < 29) : aligned x m 9 := by
    intro i hi
    rw [he i (by omega)]
    refine ⟨(hz.2.2.1 i).2.of_dvd hm,(Nat.prime_nth_prime i).coprime_iff_not_dvd.mpr ?_⟩
    have hle : 29 ≤ primes i := prime_nine.symm.trans_le (primes_mono.monotone hi)
    exact fun hd ↦ (not_lt_of_ge (Nat.le_of_dvd hm' hd)) (hm''.trans_le hle)
  refine ⟨q+1/128,x,?_,h8',h9',reading_eq fun i ↦ (hf i).2,
    ha 3 (by decide) (by decide) (by decide),ha 23 (by decide) (by decide) (by decide),?_⟩
  · obtain ⟨hs,_,_,hc,hd,ht,hu,hr⟩ := hz
    refine ⟨?_,hp,hf,?_,?_,?_,?_,?_⟩
    · apply strictMono_nat_of_lt_succ
      intro i
      by_cases hi : i = 8
      · subst i
        exact h8'.trans_lt (by rw [show 8+1 = 9 by decide,h9']; decide)
      rw [he i hi]
      by_cases hj : i+1 = 8
      · rw [hj,h8']
        exact (hs (show i < 8 by omega)).trans (h8.trans_lt (by decide))
      rw [he _ hj]
      exact hs i.lt_succ_self
    · intro m hm
      filter_upwards [hc m hm,eventually_ge_atTop 9] with i hi hi'
      rwa [he i (by omega)]
    · intro ε hε
      filter_upwards [hd ε hε,eventually_ge_atTop 9] with i hi hi'
      rwa [he i (by omega)]
    · have hs' := ht.add (hasSum_ite_eq (8:ℕ) (1/128:ℝ))
      have heq : term x = fun i ↦ term z i + if i = 8 then (1/128:ℝ) else 0 := by
        funext i
        by_cases hi : i = 8
        · norm_num [term,hi,h8',h8]
        simp [term,he i hi,hi]
      rw [heq]
      push_cast
      exact hs'
    · intro ε hε
      filter_upwards [hu ε hε,eventually_ge_atTop 9] with n hn hn'
      have heq : primeEdits x n = primeEdits z n := by
        unfold primeEdits
        congr 1
        apply filter_congr
        intro i hi
        rw [he i (by have := (mem_Ico.mp hi).1; omega)]
      rwa [heq]
    · intro c hc'
      filter_upwards [hr c hc',eventually_ge_atTop 9] with n hn hn'
      have heq : edits x primes n = edits z primes n := by
        unfold edits
        congr 1
        apply filter_congr
        intro i hi
        rw [he i (by have := (mem_Ico.mp hi).1; omega)]
      rwa [heq]
  · intro b hb
    have hc : kept primes 3 9 = kept x 3 9 + 1 := by
      rw [kept_succ primes _ 8,kept_succ x _ 8,kept_eight hp,prime_eight,h8']
      simp [show Nat.Coprime 23 3 by decide,show ¬ Nat.Coprime 27 3 by decide]
    have hd : kept x 23 9 = kept primes 23 9 + 1 := by
      rw [kept_succ primes _ 8,kept_succ x _ 8,kept_eight hp,prime_eight,h8']
      simp [show Nat.Coprime 27 23 by decide,show ¬ Nat.Coprime 23 23 by decide]
    unfold shiftFactor
    rw [hc,hd,pow_succ,pow_succ]
    constructor <;> field_simp

end RokickiConstant.GapModel
