/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassWeightEnergyTargets
import research.external.PrimeClassMixed
import research.external.PrimeClassShell

/-! # Projecting a weight with signed or zero values on individual classes -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass

variable {q n H : ℕ} [NeZero q]

private theorem retain_weight {D ℓ i : ℕ} (hD : 0 < D) (hi : i < H) (hl : 8*D*H < ℓ) (hn : ℓ ≤ n)
    (hp : ℓ.Prime) (hq : q < ℓ) {L E : ℝ} (he : accurate q n ℓ L E)
    (hE : 0 ≤ E) (hsmall : q*E ≤ n/(ℓ:ℝ)^2)
    {w : ℕ → ℝ} (hw : Function.Periodic w q) (hu : ∀ t, |w t| ≤ 1)
    (hs : (n:ℝ) ≤ D * ∑ k ∈ Ico n (2*n), w (coprimePrime q k)^2) :
    (n:ℝ) * (1/ℓ) / 2 ≤ D * ∑ j ∈ range H, ∑ k ∈ Ico n (2*n),
      w (coprimePrime q k) * w (coprimePrime q k - i + j) *
        atom ℓ (coprimePrime q k - i + j) := by
  have hℓ : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr hp.pos
  have hH : H < ℓ := by nlinarith [Nat.le_mul_of_pos_left H hD]
  refine le_trans (b := ∑ j ∈ range H,
    ((if i = j then (n:ℝ)/ℓ else 0) - D * (4*n/(ℓ:ℝ)^2))) ?_ ?_
  · rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_range.mpr hi),sum_const,card_range,
      nsmul_eq_mul]
    have hl' : 8*D*(H:ℝ) ≤ ℓ := by exact_mod_cast hl.le
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) n)]
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  by_cases hij : i = j
  · subst j
    have hd (k : ℕ) (hk : k ∈ Ico n (2*n)) :
        w (coprimePrime q k) * w (coprimePrime q k - i + i) *
          atom ℓ (coprimePrime q k - i + i) = w (coprimePrime q k)^2 / (ℓ:ℝ) := by
      have hk' := mem_Ico.mp hk
      have hr := height_lower q k
      have hd : ¬ ℓ ∣ coprimePrime q k := by
        intro h
        have heq := (Nat.prime_dvd_prime_iff_eq hp (prime_coprimePrime (NeZero.ne q) k)).mp h
        omega
      rw [Nat.sub_add_cancel (by omega),atom,if_neg hd,sub_zero,← sq,mul_one_div]
    rw [sum_congr rfl hd,← sum_div,if_pos rfl]
    refine (sub_le_self _ (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hℓ.le
  · rw [if_neg hij,zero_sub]
    have hm := mixedLaw_proof q ℓ n i j hp hq (by omega) (by have := mem_range.mp hj; omega)
      hij (by omega) L E he hE w hw hu
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_div_assoc] at hm ⊢
    linarith only [(abs_le.mp hm).1,hsmall]

theorem weightedProjectionLaw_proof (q : ℕ) [NeZero q] : weightedProjectionLaw q := by
  intro A
  filter_upwards [shell_accurate q A,log_power_le A]
    with n he hn D H hD S hS w hw hu hs
  have hd : H*n*mass S / 2 = ∑ _i ∈ range H, ∑ ℓ ∈ S, (n:ℝ) * (1/ℓ) / 2 := by
    rw [sum_const,card_range,nsmul_eq_mul,← sum_div,← mul_sum,mass]
    ring
  rw [hd,mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  conv_rhs =>
    arg 2
    simp only [test,mul_sum,← mul_assoc]
    rw [sum_comm]
  -- The prime k is held fixed within the expansion of its shifted test.
  have swap {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
      (f : α → β → γ → ℝ) :
      ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c =
        ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
    simp_rw [sum_comm (s := t) (t := u)]
    rw [sum_comm]
  rw [swap (range H) (Ico n (2*n)) S,mul_sum]
  refine sum_le_sum fun ℓ hℓ ↦ ?_
  obtain ⟨hp,hq,hl,hlog⟩ := hS ℓ hℓ
  obtain ⟨L,E,h₀,h₁,h₂⟩ := he ℓ hp.pos hlog
  exact retain_weight hD (mem_range.mp hi) hl (Nat.cast_le.mp (hlog.trans hn)) hp hq h₀ h₁ h₂ hw hu hs

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.weightedProjectionLaw_proof
