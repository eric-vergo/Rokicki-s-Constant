/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWheelIdentity
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Lemmas

/-! # The common reduced denominator of all phases of a fixed wheel -/

open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

private theorem next_successor {W : ℕ} (hW : 0 < W) (p j : ℕ) :
    coprimeSuccessor W (coprimeSuccessor W p j) 0 = coprimeSuccessor W p (j + 1) := by
  induction j generalizing p with
  | zero => exact coprimeSuccessor_shift hW 0
  | succ j ih =>
    rw [← coprimeSuccessor_shift (p := p) hW (j + 1), ← coprimeSuccessor_shift (p := p) hW j]
    exact ih _

private theorem successor_affine {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) (j : ℕ) :
    ∃ z : ℤ, wheelValue W (coprimeSuccessor W p j) = 2 ^ (j + 1) * wheelValue W p - z := by
  induction j with
  | zero =>
    refine ⟨(coprimeSuccessor W p 0 : ℤ) - p, ?_⟩
    push_cast
    linarith [wheelValue_succ hW hp]
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    let a := coprimeSuccessor W p j
    let b := coprimeSuccessor W p (j + 1)
    have hnext : coprimeSuccessor W a 0 = b := next_successor hW p j
    have hs := wheelValue_succ hW (coprimeSuccessor_mem (p := p) hW j).2
    change 2 * wheelValue W a = (coprimeSuccessor W a 0 : ℝ) - a + wheelValue W (coprimeSuccessor W a 0) at hs
    rw [hnext] at hs
    refine ⟨2 * z + b - a, ?_⟩
    change wheelValue W b = _
    push_cast
    rw [pow_succ]
    change wheelValue W a = _ at hz
    linarith only [hs, hz]

private theorem count_wheel_period {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) :
    Nat.count (fun x ↦ p < x ∧ x.Coprime W) (p + W) + 1 = W.totient := by
  have h : p < p + W ∧ (p + W).Coprime W := ⟨by omega, by simpa using hp⟩
  have hs := Nat.count_succ_eq_succ_count (p := fun x ↦ p < x ∧ x.Coprime W) h
  rw [← hs, Nat.count_eq_card_filter_range,
    ← Nat.filter_coprime_Ico_eq_totient W (p + 1)]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, show W.Coprime a ↔ a.Coprime W from Nat.coprime_comm]
  omega

/-- Every phase has a rational wheel value whose reduced denominator divides
2^φ(W)−1. Cancellation in this integer can occur. -/
theorem wheelValue_rational {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) :
    ∃ r : ℚ, (r : ℝ) = wheelValue W p ∧ r.den ∣ 2 ^ W.totient - 1 := by
  let j := Nat.count (fun x ↦ p < x ∧ x.Coprime W) (p + W)
  have he : coprimeSuccessor W p j = p + W := Nat.nth_count (show p < p + W ∧ (p + W).Coprime W from
    ⟨by omega, by simpa using hp⟩)
  obtain ⟨z, hz⟩ := successor_affine hW hp j
  rw [he, wheelValue_add_period hW, show j + 1 = W.totient from count_wheel_period hW hp] at hz
  let d := 2 ^ W.totient - 1
  have hpow : 1 < (2 : ℕ) ^ W.totient := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr hW).ne'
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : (d : ℝ) = 2 ^ W.totient - 1 := by dsimp [d]; rw [Nat.cast_sub hpow.le]; norm_cast
  refine ⟨Rat.divInt z d, ?_, ?_⟩
  · rw [Rat.cast_divInt, Int.cast_natCast]
    apply (div_eq_iff (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)).2
    rw [hd']; linarith
  · exact_mod_cast Rat.den_dvd z (d : ℤ)

private theorem wheelValue_add_mul_period {W p : ℕ} (hW : 0 < W) (k : ℕ) :
    wheelValue W (p + k * W) = wheelValue W p := by
  induction k with
  | zero => simp
  | succ k ih => simpa [Nat.succ_mul, ← Nat.add_assoc, wheelValue_add_period hW] using ih

private theorem phase_den_dvd {W p q : ℕ} (hW : 0 < W) (hp : p.Coprime W) (hq : q.Coprime W)
    {r s : ℚ} (hr : (r : ℝ) = wheelValue W p) (hs : (s : ℝ) = wheelValue W q) :
    s.den ∣ r.den := by
  let b := q + (p + 1) * W
  have hb : p < b := by
    have := Nat.le_mul_of_pos_right (p + 1) hW
    dsimp [b]; omega
  have hbc : b.Coprime W := by simpa [b] using hq
  obtain ⟨j, he⟩ := Nat.subset_range_nth (p := fun x ↦ p < x ∧ x.Coprime W) ⟨hb,hbc⟩
  change coprimeSuccessor W p j = b at he
  obtain ⟨z,hz⟩ := successor_affine hW hp j
  rw [he, show wheelValue W b = wheelValue W q from wheelValue_add_mul_period hW _, ← hs, ← hr] at hz
  have hrat : s = ((2 ^ (j + 1) : ℕ) : ℚ) * r - z := by exact_mod_cast hz
  rw [hrat, Rat.sub_intCast_den]
  simpa using Rat.mul_den_dvd ((2 ^ (j + 1) : ℕ) : ℚ) r

/-- All surviving phases have the same reduced denominator; that denominator divides the odd
integer 2^φ(W)−1. -/
theorem exists_common_reduced_denominator {W : ℕ} (hW : 0 < W) :
    ∃ d : ℕ, d ∣ 2 ^ W.totient - 1 ∧ ∀ p : ℕ, p.Coprime W →
      ∃ r : ℚ, (r : ℝ) = wheelValue W p ∧ r.den = d := by
  obtain ⟨s, hs, hd⟩ := wheelValue_rational hW (Nat.coprime_one_left W)
  refine ⟨s.den, hd, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, _⟩ := wheelValue_rational hW hp
  exact ⟨r, hr, Nat.dvd_antisymm (phase_den_dvd hW (Nat.coprime_one_left W) hp hs hr)
    (phase_den_dvd hW hp (Nat.coprime_one_left W) hr hs)⟩

end RokickiConstant.GapWheelTargets

#print axioms RokickiConstant.GapWheelTargets.exists_common_reduced_denominator
