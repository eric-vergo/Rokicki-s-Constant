/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib

/-! # Bilateral limits of integer translates of sparse tails -/

namespace RokickiConstant.CrossBase

/-- Points of `s` lie arbitrarily close to `x` on each strict side. -/
def Bilateral (s : Set ℝ) (x : ℝ) : Prop :=
  ∀ e > 0, (∃ y ∈ s, x - e < y ∧ y < x) ∧ (∃ y ∈ s, x < y ∧ y < x + e)

/-- If a bounded set has width less than one, a bilateral limit of its integer translates
lifts uniquely to a bilateral limit in the interior of its bounding interval. -/
def bilateralLift : Prop := ∀ (s : Set ℝ) (a b x : ℝ), s ⊆ Set.Icc a b → b - a < 1 →
  Bilateral {z | ∃ n : ℤ, z - n ∈ s} x →
    ∃! n : ℤ, x - n ∈ Set.Ioo a b ∧ Bilateral s (x - n)

private theorem int_eq_of_dist_lt_one {n m : ℤ} (h₁ : (n : ℝ) < m + 1)
    (h₂ : (m : ℝ) < n + 1) : n = m := by
  have h₁' : n < m + 1 := by exact_mod_cast h₁
  have h₂' : m < n + 1 := by exact_mod_cast h₂
  omega

/-- Near a bilateral limit, all sufficiently close witnesses use the same integer translate. -/
theorem bilateralLift_proof : bilateralLift := by
  intro s a b x hs hw hx
  let d := (1 - (b - a)) / 4
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨y, ⟨n, hyn⟩, hyl, hyr⟩ := (hx d hd).1
  obtain ⟨hay, hyb⟩ := hs hyn
  have pin {z : ℝ} {m : ℤ} (hz : z - m ∈ s) (hl : x - d < z) (hr : z < x + d) :
      m = n := by
    obtain ⟨haz, hzb⟩ := hs hz
    dsimp [d] at *
    apply int_eq_of_dist_lt_one <;> linarith
  have hbil : Bilateral s (x - n) := by
    intro e he
    let t := min e d
    have ht : 0 < t := lt_min he hd
    have hte : t ≤ e := min_le_left _ _
    have htd : t ≤ d := min_le_right _ _
    obtain ⟨⟨l, ⟨m, hl⟩, hll, hlr⟩, ⟨r, ⟨k, hr⟩, hrl, hrr⟩⟩ := hx t ht
    obtain rfl := pin hl (by linarith) (by linarith)
    obtain rfl := pin hr (by linarith) (by linarith)
    exact ⟨⟨_, hl, by linarith, by linarith⟩, ⟨_, hr, by linarith, by linarith⟩⟩
  obtain ⟨⟨l, hl, -, hlx⟩, ⟨r, hr, hxr, -⟩⟩ := hbil 1 one_pos
  have hint : x - n ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (hs hl).1 hlx, lt_of_lt_of_le hxr (hs hr).2⟩
  refine ⟨n, ⟨hint, hbil⟩, ?_⟩
  rintro m ⟨⟨ham, hmb⟩, -⟩
  obtain ⟨han, hnb⟩ := hint
  apply int_eq_of_dist_lt_one <;> linarith

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.bilateralLift_proof
