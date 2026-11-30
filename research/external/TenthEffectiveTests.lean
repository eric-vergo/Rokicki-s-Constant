/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthLeastValuesTargets
import research.TenthPowerSquares

/-! # Removing the automatic square test at the second odd prime -/

namespace RokickiConstant.TenthNonresidue

/-- Effective test exponent once the congruence supplies a square root of five. -/
def effective (q e : ℕ) : ℕ := if q = 5 then e / Nat.gcd e 2 else e

theorem effective_dvd {e : ℕ} (h : e ∣ 10) (q : ℕ) : effective q e ∣ 10 := by
  by_cases hq : q = 5
  · subst q
    have he := Nat.le_of_dvd (by decide : 0 < 10) h
    interval_cases e <;> norm_num [effective] at *
  · simpa [effective, hq] using h

theorem effective_five_dvd {e : ℕ} (h : e ∣ 10) : effective 5 e ∣ 5 := by
  have he := Nat.le_of_dvd (by decide : 0 < 10) h
  interval_cases e <;> norm_num [effective] at *

theorem effective_iff {P q e : ℕ} (hP : eligible P) (he : e ∣ 10) :
    (∃ x : ZMod P, x ^ effective q e = q) ↔ ∃ x : ZMod P, x ^ e = q := by
  by_cases hq : q = 5
  · subst q
    have : Fact P.Prime := ⟨hP.1⟩
    obtain ⟨y, hy⟩ := isSquare_five hP.1 hP.2.1
    have hy2 : y ^ 2 = 5 := by simpa [pow_two] using hy.symm
    have hei := Nat.le_of_dvd (by decide : 0 < 10) he
    interval_cases e <;> norm_num [effective] at *
    · exact ⟨y, hy2⟩
    · constructor
      · rintro ⟨x, hx⟩
        by_cases hx0 : x = 0
        · exact ⟨0, by simpa [hx0] using hx⟩
        refine ⟨y / x ^ 2, ?_⟩
        rw [div_pow, div_eq_iff (by positivity),
          show y ^ 10 = (y ^ 2) ^ 5 by ring,
          show (x ^ 2) ^ 10 = (x ^ 5) ^ 4 by ring, hy2, hx]
        ring
      · rintro ⟨x, hx⟩
        exact ⟨x ^ 2, by rwa [← pow_mul]⟩
  · simp [effective, hq]

/-- Product of effective orders recovers the single correction to the absolute density. -/
theorem effective_prod {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, e i ∣ 10) :
    (∏ i, e i) = correction e * ∏ i : Fin n, effective (oddPrime i) (e i) := by
  classical
  have h5 : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
  have hh (i : Fin n) : oddPrime i = 5 ↔ i.val = 1 := by
    rw [← h5]
    exact oddPrime_strictMono.injective.eq_iff
  by_cases hn : 1 < n
  · let j : Fin n := ⟨1, hn⟩
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (i := j) (Finset.mem_univ _),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (f := fun i : Fin n ↦
        effective (oddPrime i) (e i)) (i := j) (Finset.mem_univ _)]
    have hrest : ∀ i ∈ Finset.univ \ {j}, effective (oddPrime i) (e i) = e i := by
      intro i hi
      have hne : i ≠ j := by simpa using hi
      have hq : oddPrime i ≠ 5 := fun h ↦ hne (Fin.ext ((hh i).mp h))
      simp [effective, hq]
    rw [Finset.prod_congr rfl hrest]
    simp only [correction, dif_pos hn, effective, show oddPrime j = 5 from h5, if_true, ← mul_assoc]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (e j) 2)]
  · simp only [correction, dif_neg hn, one_mul]
    apply Finset.prod_congr rfl
    intro i _
    have hq : oddPrime i ≠ 5 := fun h ↦ hn (((hh i).mp h) ▸ i.isLt)
    simp [effective, hq]

end RokickiConstant.TenthNonresidue
