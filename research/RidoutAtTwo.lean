/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ConvergentError
import RokickiConstant.General.Irrational

/-! # A two-adic criterion for transcendence from ordinary convergents -/

open Real Filter Topology

namespace RokickiConstant.ThirdGrid

/-- Choose numerator or denominator in Ridout's one-place theorem. -/
def valuationEntry (numerator : Bool) (r : ℚ) : ℕ :=
  if numerator then r.num.natAbs else r.den

/-- Ridout's theorem restricted to the single finite place 2, on either side.
The reduced denominator must exceed one. The selected nonzero entry
has normalized two-adic absolute value 1 / 2^v₂. -/
def RidoutAtTwo : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → ∀ δ : ℝ, 0 < δ → ∀ side : Bool,
    {r : ℚ | 1 < r.den ∧ valuationEntry side r ≠ 0 ∧
      |x - r| / (2 : ℝ) ^ (valuationEntry side r).factorization 2 <
        1 / (r.den : ℝ) ^ (2 + δ)}.Finite

/-- Infinitely often, one nonzero entry of a reduced convergent has a two-part
at least the denominator to a fixed positive power. -/
def FrequentLargeTwoPart (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
    let r := x.convergent n
    1 < r.den ∧ ∃ side : Bool, valuationEntry side r ≠ 0 ∧
      (r.den : ℝ) ^ ε ≤ (2 : ℝ) ^ (valuationEntry side r).factorization 2

/-- The two-adic criterion requires no improvement on the ordinary quadratic
approximation bound for convergents. -/
theorem transcendental_of_frequentLargeTwoPart {x : ℝ} (hx : Irrational x)
    (hR : RidoutAtTwo) (hp : FrequentLargeTwoPart x) : Transcendental ℚ x := by
  intro ha
  obtain ⟨ε, hε, hf⟩ := hp
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let S (side : Bool) := {r : ℚ | 1 < r.den ∧ valuationEntry side r ≠ 0 ∧
    |x - r| / (2 : ℝ) ^ (valuationEntry side r).factorization 2 <
      1 / (r.den : ℝ) ^ (2 + δ)}
  have hfin : (S false ∪ S true).Finite := (hR x ha δ hδ false).union (hR x ha δ hδ true)
  have hc : Tendsto (fun n ↦ (x.convergent n : ℝ)) atTop (𝓝 x) := by
    simpa only [← Real.convs_eq_convergent] using GenContFract.of_convergence (v := x)
  have havoid := (hfin.eventually_all (p := fun r n ↦ x.convergent n ≠ r)).2
    (fun r _ ↦ (hc.eventually_ne (hx ∘ fun he ↦ ⟨r, he.symm⟩)).mono
      (fun _ hn he ↦ hn (congrArg ((↑) : ℚ → ℝ) he)))
  obtain ⟨n, hn, havoid⟩ := (hf.and_eventually havoid).exists
  obtain ⟨hd, side, hside, hpow⟩ := hn
  let r := x.convergent n
  have hd' : (1 : ℝ) < r.den := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < r.den := zero_lt_one.trans hd'
  have hl : (r.den : ℝ) ^ δ < (r.den : ℝ) ^ ε :=
    Real.rpow_lt_rpow_of_exponent_lt hd' (by dsimp [δ]; linarith)
  have hmem : r ∈ S side := by
    refine ⟨hd, hside, ?_⟩
    calc
      |x - r| / (2 : ℝ) ^ (valuationEntry side r).factorization 2 ≤
          (1 / (r.den : ℝ) ^ 2) / (2 : ℝ) ^ (valuationEntry side r).factorization 2 :=
        div_le_div_of_nonneg_right (abs_sub_convergent_le hx n) (by positivity)
      _ < (1 / (r.den : ℝ) ^ 2) / (r.den : ℝ) ^ δ :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (hl.trans_le hpow)
      _ = 1 / (r.den : ℝ) ^ (2 + δ) := by rw [Real.rpow_add hd0, Real.rpow_two, div_div]
  apply havoid r _ rfl
  cases side with
  | false => exact Or.inl hmem
  | true => exact Or.inr hmem

/-- The original Rokicki constant satisfies the transcendence criterion. -/
theorem transcendental_rokickiConstant_of_frequentLargeTwoPart
    (hR : RidoutAtTwo) (hp : FrequentLargeTwoPart rokickiConstant) :
    Transcendental ℚ rokickiConstant :=
  transcendental_of_frequentLargeTwoPart irrational_rokickiConstant' hR hp

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.transcendental_rokickiConstant_of_frequentLargeTwoPart
