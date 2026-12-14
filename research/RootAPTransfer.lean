/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootPrimeIndex
import RokickiConstantPNT.DigitDensity
import RokickiConstantPNT.CharacterSums

/-! # Repetition bounds from a modulo-four prime-counting estimate -/

open Filter Finset Real

namespace RokickiConstant.Stammer

/-- The square-root estimate for both reduced classes modulo four, with a common main
term (in the usual GRH estimate, half the logarithmic integral). Counts include x. -/
def rootAPEstimate (main : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℕ in atTop, ∀ a ∈ ({1,3} : Finset ℕ),
    |(PNT.classCount 4 a (x+1) : ℝ) - main x| ≤ A * sqrt x * log x

private theorem count_at_prime (n a : ℕ) (ha : a = 1 ∨ a = 3) :
    (PNT.classCount 4 a (oddPrime n) : ℝ) =
      ∑ k ∈ range n, if oddPrime k % 4 = a then (1 : ℝ) else 0 := by
  unfold PNT.classCount
  calc
    _ = ∑ _p ∈ (range (oddPrime n)).filter (fun p ↦ p.Prime ∧ p % 4 = a), (1 : ℝ) := by simp
    _ = _ := by
      rw [← filter_filter, sum_filter, PNT.sum_range_oddPrime]
      rcases ha with rfl | rfl <;> simp

private theorem excess_eq_sub_counts (n : ℕ) :
    excess 0 n = PNT.classCount 4 3 (oddPrime n) - (PNT.classCount 4 1 (oddPrime n) : ℝ) := by
  rw [count_at_prime n 3 (Or.inr rfl), count_at_prime n 1 (Or.inl rfl)]
  have h : (∑ k ∈ range n, if oddPrime k % 4 = 3 then (1 : ℝ) else 0) +
      (∑ k ∈ range n, if oddPrime k % 4 = 1 then (1 : ℝ) else 0) = n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range n, (1 : ℝ) := by
        apply sum_congr rfl
        intro k _
        rcases oddPrime_mod_four k with hk | hk <;> simp [hk]
      _ = _ := by simp
  have hd : excess 0 n = 2 * (∑ k ∈ range n, if oddPrime k % 4 = 3 then (1 : ℝ) else 0) - n := by
    simp [excess, Real.rokickiDigit, oddPrime, apply_ite Nat.cast]
    norm_cast
    simp only [Finset.card_filter]
  rw [hd]
  linarith

/-- The two inclusive prime counts evaluated just before the first excluded prime
control every prefix endpoint. -/
theorem rootPrefixBound_of_AP {main : ℕ → ℝ} (h : rootAPEstimate main) : rootPrefixBound := by
  obtain ⟨A,hA,hx⟩ := h
  apply rootPrefixBound_of_height (A := 2*A) (by positivity)
  have ht := (tendsto_sub_atTop_nat 1).comp oddPrime_strictMono.tendsto_atTop
  filter_upwards [ht.eventually hx] with n hn
  change ∀ a ∈ ({1,3} : Finset ℕ), _ at hn
  have h₁ := hn 1 (by simp)
  have h₃ := hn 3 (by simp)
  have hp := oddPrime_pos n
  simp only [Function.comp_apply, show oddPrime n - 1 + 1 = oddPrime n by omega] at h₁ h₃
  rw [excess_eq_sub_counts]
  rw [abs_le] at *
  constructor <;> linarith

/-- Under the fixed-modulus prime-counting estimate, the full per-copy excess
survives in the inverse square-root bound for every macroscopic repetition. -/
theorem rootPeriodBound_of_AP {main : ℕ → ℝ} (h : rootAPEstimate main) : rootPeriodBound :=
  rootPeriodBound_of_prefix (rootPrefixBound_of_AP h)

end RokickiConstant.Stammer
