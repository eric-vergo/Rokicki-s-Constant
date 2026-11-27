/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ReplacementSectionThresholds

/-! # Fixing whole finite-bit sections while varying the full sum -/

open Filter Set
open scoped Topology

namespace RokickiConstant.ErdosResidueTargets

/-- Every value in a single interval can be achieved with the first prescribed bit sections
identical to the prime sections, an independent family of sections and sharp truncation error. -/
def intervalWithPrescribedSections : Prop := ∀ (K N : ℕ) (h : ℕ → ℕ), Tendsto h atTop atTop →
  ∃ a b : ℝ, ErdosPrimeSeries.primeSeries < a ∧ a < b ∧
    b ≤ ErdosPrimeSeries.primeSeries + (↑(N + 1) + 1) / 2 ^ (N + 1) ∧
    ∀ v ∈ Icc a b, ∃ x : ℕ → ℕ, respects x (2 ^ max 2 K) (N + 1) (fun n ↦ min (h n) n) ∧
      hasValue x v ∧ (∀ k ≤ K, replacementSection x k = ErdosPrimeSeries.bitSection k) ∧
      (LinearIndependent ℚ fun o : Option ℕ ↦ o.elim 1 fun k ↦ replacementSection x (k + 2)) ∧
      Tendsto (replacementSection x) atTop (𝓝 v) ∧
      Tendsto (fun k ↦ (v - replacementSection x k) / (2 ^ k / 2 ^ threshold x k)) atTop (𝓝 1)

/-- Agreement modulo a power of two preserves every shallower section, including depth zero. -/
theorem replacementSection_eq_bitSection {x : ℕ → ℕ} {K k : ℕ}
    (h₀ : x 0 = p 0) (hx : ∀ n, x n ≡ p n [MOD 2 ^ K]) (hk : k ≤ K) :
    replacementSection x k = ErdosPrimeSeries.bitSection k := by
  have he (n : ℕ) : x (n + 1) % 2 ^ k = oddPrime n % 2 ^ k :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 hk) (hx (n + 1))
  simp only [replacementSection, ErdosPrimeSeries.bitSection, he, h₀, p,
    Nat.nth_prime_zero_eq_two, Nat.cast_ofNat]
  norm_num

/-- Prescribe the shallow sections for all interval values at once. -/
theorem intervalWithPrescribedSections_of_primeSections
    (hprime : LinearIndependent ℚ fun o : Option ℕ ↦
      o.elim 1 fun k ↦ ErdosPrimeSeries.bitSection (k + 2)) : intervalWithPrescribedSections := by
  intro K N h hh
  obtain ⟨a, b, ha, hab, hb, hv⟩ :=
    intervalNearPrimeSum_proof (2 ^ max 2 K) (N + 1) (by positivity) h hh
  refine ⟨a, b, ha, hab, hb, fun v hmem ↦ ?_⟩
  obtain ⟨x, hx, hval⟩ := hv v hmem
  refine ⟨x, hx, hval, fun k hk ↦ replacementSection_eq_bitSection (hx.1.2.1 0 (by omega))
    hx.1.2.2 (hk.trans (le_max_right ..)), ?_, tendsto_replacementSection hval, ?_⟩
  · refine linearIndependent_option_elim_of_exists_rat hprime fun k ↦ ?_
    obtain ⟨z, d, he⟩ := dyadicSectionShift_proof x (k + 2) (hx.2.2 _ (by positivity))
    exact ⟨z / 2 ^ d, by rw [he]; push_cast; ring⟩
  · exact tendsto_sub_replacementSection_div_of_le_add hx.1.1
      (fun n ↦ ⟨(hx.2.1 n).1, (hx.2.1 n).2.trans (Nat.add_le_add_left (min_le_right _ _) _)⟩) hval

end RokickiConstant.ErdosResidueTargets

#print axioms RokickiConstant.ErdosResidueTargets.intervalWithPrescribedSections_of_primeSections
