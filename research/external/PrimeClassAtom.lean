/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassMixedTargets
import research.external.PrimeClassRate

/-! # One auxiliary prime, one residue and an off-diagonal shift -/

open Finset Real
namespace RokickiConstant.PrimeClass

variable {q n ℓ i j a : ℕ} [NeZero q]

noncomputable def pop (q n a : ℕ) :=
  ∑ k ∈ Ico n (2*n), if coprimePrime q k % q = a then (1 : ℝ) else 0

private theorem error {A B L E t : ℝ} (h : 2 ≤ t) (ha : 0 ≤ A)
    (h₁ : |A-L| ≤ E) (h₂ : |B-L/(t-1)| ≤ E) :
    |A/t-B| ≤ 2*A/t^2 + 2*E := by
  have ht : 0 < t := by linarith
  have hv : 0 < t-1 := by linarith
  have h₃ : |(L-A)/(t-1)| ≤ E := by
    rw [abs_div,abs_of_pos hv,abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ t-1)).trans h₁
  have h₄ : |A/t-A/(t-1)| ≤ 2*A/t^2 := by
    rw [show A/t-A/(t-1) = -(A/(t*(t-1))) by field_simp; ring,abs_neg,abs_of_nonneg (by positivity)]
    field_simp
    nlinarith
  have he : A/t-B = (A/t-A/(t-1)) - ((L-A)/(t-1) + (B-L/(t-1))) := by ring
  rw [he]
  exact (abs_sub _ _).trans <| add_le_add h₄ ((abs_add_le _ _).trans <|
    (add_le_add h₃ h₂).trans_eq (two_mul E).symm)

private theorem crt (hp : ℓ.Prime) (hq : q < ℓ) (hi : i < ℓ) (hj : j < ℓ) (hij : i ≠ j)
    (ha : a.Coprime q) :
    ∃ b, b.Coprime (q*ℓ) ∧ ∀ p : ℕ, i ≤ p →
      (p ≡ b [MOD q*ℓ] ↔ p ≡ a [MOD q] ∧ ℓ ∣ p-i+j) := by
  have hc := (hp.coprime_iff_not_dvd.mpr (fun h ↦ hq.not_ge (Nat.le_of_dvd (NeZero.pos q) h))).symm
  obtain ⟨b,h₁,h₂⟩ := Nat.chineseRemainder hc a (ℓ+i-j)
  have h₃ : b+j ≡ i [MOD ℓ] := by
    have h := h₂.add_right j
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h.trans (by simp [Nat.ModEq])
  have hb : b.Coprime ℓ := by
    refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ hij ?_).symm
    have hh := (h₃.symm.trans ((Nat.modEq_zero_iff_dvd.mpr hd).add_right j))
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hh
  refine ⟨b,Nat.coprime_mul_iff_right.mpr ⟨?_,hb⟩,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,h₁.gcd_eq]; exact ha.gcd_eq_one
  intro p hpi
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,← Nat.modEq_zero_iff_dvd]
  have he : p-i+j ≡ 0 [MOD ℓ] ↔ p ≡ b [MOD ℓ] := by
    have hh : p-i+j ≡ 0 [MOD ℓ] ↔ p+j ≡ i [MOD ℓ] := by
      simpa only [show p-i+j+i = p+j by omega,zero_add] using
        (Nat.ModEq.rfl.add_iff_right (a := p-i+j) (b := 0) (c := i) (n := ℓ)).symm
    exact hh.trans ⟨fun h ↦ Nat.ModEq.add_right_cancel' j (h.trans h₃.symm),
      fun h ↦ (h.add_right j).trans h₃⟩
  exact and_congr ⟨fun h ↦ h.trans h₁, fun h ↦ h.trans h₁.symm⟩ he.symm

theorem atom_sum (hp : ℓ.Prime) (hq : q < ℓ) (hi : i < ℓ) (hj : j < ℓ)
    (hij : i ≠ j) (hin : i ≤ n) {L E : ℝ} (he : accurate q n ℓ L E) (hE : 0 ≤ E)
    (a : ℕ) (ha : a < q) :
    |∑ k ∈ Ico n (2*n), if coprimePrime q k % q = a then
        atom ℓ (coprimePrime q k - i + j) else 0| ≤ 2*pop q n a/(ℓ:ℝ)^2 + 2*E := by
  have hpop : 0 ≤ pop q n a := by unfold pop; positivity
  by_cases hac : a.Coprime q
  · obtain ⟨b,hb,h⟩ := crt hp hq hi hj hij hac
    let B := count q (2*n) (q*ℓ) b - count q n (q*ℓ) b
    have h₁ := he q (Or.inl rfl) a hac
    have h₂ : |B - L/q.totient / ((ℓ:ℝ)-1)| ≤ E := by
      have hh := he (q*ℓ) (Or.inr rfl) b hb
      have hc := (hp.coprime_iff_not_dvd.mpr (fun h ↦ hq.not_ge (Nat.le_of_dvd (NeZero.pos q) h))).symm
      rwa [Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,
        Nat.cast_one,← div_div] at hh
    unfold count at h₁
    rw [← sum_Ico_eq_sub _ (by omega : n ≤ 2*n)] at h₁
    simp only [Nat.ModEq,Nat.mod_eq_of_lt ha] at h₁
    refine le_trans (b := |pop q n a / ℓ - B|) ?_
      (error (by exact_mod_cast hp.two_le) hpop h₁ h₂)
    refine le_of_eq (congrArg abs ?_)
    unfold B count pop
    rw [← sum_Ico_eq_sub _ (by omega : n ≤ 2*n),sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : i ≤ coprimePrime q k :=
      hin.trans ((mem_Ico.mp hk).1.trans ((height_lower q k).trans (Nat.sub_le _ _)))
    have hiff := h _ hk'
    simp only [Nat.ModEq,Nat.mod_eq_of_lt ha] at hiff
    simp only [Nat.ModEq,hiff]
    by_cases hx : coprimePrime q k % q = a <;> simp [atom,hx]
  · have hh (k : ℕ) : coprimePrime q k % q ≠ a := by
      rintro rfl
      apply hac
      rw [Nat.coprime_iff_gcd_eq_one,← (show coprimePrime q k ≡ coprimePrime q k % q [MOD q]
        by simp [Nat.ModEq]).gcd_eq]
      exact (coprime_coprimePrime (NeZero.ne q) k).gcd_eq_one
    simp only [if_neg (hh _),sum_const_zero,abs_zero]
    positivity

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.atom_sum
