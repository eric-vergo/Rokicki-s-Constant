/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassMixed
import research.external.PrimeClassShell
import research.PrimeLagScale

/-! # A positive prime projection with no restriction on the partition mean -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass

variable {q n H : ℕ} [NeZero q]

private theorem retain {ℓ i : ℕ} (hi : i < H) (hl : 8*H < ℓ) (hn : ℓ ≤ n)
    (hp : ℓ.Prime) (hq : q < ℓ) {L E : ℝ} (he : accurate q n ℓ L E)
    (hE : 0 ≤ E) (hsmall : q*E ≤ n/(ℓ:ℝ)^2)
    {w : ℕ → ℝ} (hw : Function.Periodic w q) (hu : ∀ t, |w t| ≤ 1)
    (hs : ∀ k, |w (coprimePrime q k)| = 1) :
    (n:ℝ) * (1/ℓ) / 2 ≤ ∑ j ∈ range H, ∑ k ∈ Ico n (2*n),
      w (coprimePrime q k) * w (coprimePrime q k - i + j) *
        atom ℓ (coprimePrime q k - i + j) := by
  have hℓ : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr hp.pos
  refine le_trans (b := ∑ j ∈ range H,
    ((if i = j then (n:ℝ)/ℓ else 0) - 4*n/(ℓ:ℝ)^2)) ?_ ?_
  · rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_range.mpr hi),sum_const,card_range,
      nsmul_eq_mul]
    have hl' : 8*(H:ℝ) ≤ ℓ := by exact_mod_cast hl.le
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) n)]
  refine sum_le_sum fun j hj ↦ ?_
  by_cases hij : i = j
  · subst j
    have hd (k : ℕ) (hk : k ∈ Ico n (2*n)) :
        w (coprimePrime q k) * w (coprimePrime q k - i + i) *
          atom ℓ (coprimePrime q k - i + i) = 1/(ℓ:ℝ) := by
      have hk' := mem_Ico.mp hk
      have hr := height_lower q k
      have hd : ¬ ℓ ∣ coprimePrime q k := by
        intro h
        have heq := (Nat.prime_dvd_prime_iff_eq hp (prime_coprimePrime (NeZero.ne q) k)).mp h
        omega
      rw [Nat.sub_add_cancel (by omega),atom,if_neg hd,sub_zero,← sq,← sq_abs,hs,
        one_pow,one_mul]
    rw [sum_congr rfl hd,sum_const,Nat.card_Ico,show 2*n-n=n by omega,nsmul_eq_mul,
      if_pos rfl,mul_one_div]
    exact sub_le_self _ (by positivity)
  · rw [if_neg hij,zero_sub]
    have hm := mixedLaw_proof q ℓ n i j hp hq (by omega) (by have := mem_range.mp hj; omega)
      hij (by omega) L E he hE w hw hu
    rw [mul_div_assoc] at hm ⊢
    linarith only [(abs_le.mp hm).1,hsmall]

theorem projectionLaw_proof (q : ℕ) [NeZero q] : projectionLaw q := by
  intro A
  filter_upwards [shell_accurate q A,MarkedMoments.Lag.log_power_le A]
    with n he hn H S hS w hw hu hs
  have hd : H*n*mass S / 2 = ∑ _i ∈ range H, ∑ ℓ ∈ S, (n:ℝ) * (1/ℓ) / 2 := by
    rw [sum_const,card_range,nsmul_eq_mul,← sum_div,← mul_sum,mass]
    ring
  rw [hd]
  refine sum_le_sum fun i hi ↦ ?_
  simp only [test,mul_sum,← mul_assoc]
  rw [sum_comm]
  -- The prime k is held fixed within the expansion of its shifted test.
  have swap {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
      (f : α → β → γ → ℝ) :
      ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c =
        ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
    simp_rw [sum_comm (s := t) (t := u)]
    rw [sum_comm]
  rw [swap (range H) (Ico n (2*n)) S]
  refine sum_le_sum fun ℓ hℓ ↦ ?_
  obtain ⟨hp,hq,hl,hlog⟩ := hS ℓ hℓ
  obtain ⟨L,E,h₀,h₁,h₂⟩ := he ℓ hp.pos hlog
  exact retain (mem_range.mp hi) hl (Nat.cast_le.mp (hlog.trans hn)) hp hq h₀ h₁ h₂ hw hu hs

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.projectionLaw_proof
