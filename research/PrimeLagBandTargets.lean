/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagFourthTargets

/-! # Independent truncations on prime bands for the fourth moment -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Primes whose logarithms lie in one dyadic interval, without rounding roots. -/
def primes (y j : ℕ) :=
  (Icc 2 y).filter fun p ↦ p.Prime ∧ p^(2^j) ≤ y ∧ y < p^(2^(j+1))

/-- The local term μ(p) cₚ(i) / φ(p). -/
noncomputable def localTerm (p i : ℕ) : ℝ := if p ∣ i then -1 else 1 / (p-1:ℝ)

/-- Keep at most L primes of this band in each divisor. -/
noncomputable def truncated (B : Finset ℕ) (L i : ℕ) : ℝ :=
  ∑ s ∈ B.powerset.filter (fun s ↦ s.card ≤ L), ∏ p ∈ s, localTerm p i

/-- Independent band caps bound every resulting modulus by y^(2b+2). -/
noncomputable def test (y b i : ℕ) : ℝ :=
  ∏ j ∈ range (y+1), truncated (primes y j) (b+j) i

/-- Signed window sum over all integers in the prime-bounded shell [Y,Z).
Only the mixed projection and the window multiplicities sample prime anchors. -/
noncomputable def windowTest (n H y b : ℕ) :=
  let Y := oddPrime n
  let Z := oddPrime (2*n)
  testWindow Z H turnIm (fun i ↦ if i ∈ Ico Y Z then testScale Y Z * test y b i else 0)

/-- One positive cutoff exponent, with all fourfold lcms in the progression range. -/
def bandInput : Prop :=
  ∃ b B : ℕ, 0 < b ∧ 0 < B ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      let y := ⌊(n:ℝ)^((1:ℝ)/(12*(2*b+2)))⌋₊
      let H := ⌈(B:ℝ) * d^2 * log n⌉₊
      let T := windowTest n H y b
      0 < H ∧ ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 ∧
        κ * H * n ≤ projection n H T ∧ weightedFourth n H T ≤ C * d^4 * H * (n:ℝ)

/-- Four slots, possibly repeated, sampled from a common unit residue modulo the band. -/
noncomputable def unitMean {m : ℕ} (B : Finset ℕ) (L : ℕ) (σ : Fin 4 → Fin m)
    (a : Fin m → ℕ) : ℝ :=
  let P := ∏ p ∈ B, p
  let U := (range P).filter fun u ↦ Nat.Coprime u P
  (∑ u ∈ U, ∏ i, truncated B L (u + a (σ i))) / U.card

/-- No condition, a common residue on a subset, or zero on a subset. -/
abbrev Label (m : ℕ) := Option (Bool × Finset (Fin m))

noncomputable def hit {m : ℕ} (p : ℕ) (a : Fin m → ℕ) : Label m → ℝ
  | none => 1
  | some (true,s) => if s.Nonempty ∧ ∀ i ∈ s, p ∣ a i then 1 else 0
  | some (false,s) =>
    if 2 ≤ s.card ∧ ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD p] then 1 else 0

/-- Coefficients independent of the shifts. On each exceptional prime pay O(1/p).
In the absence of any exception, the omitted terms cost O(2^(-L)) uniformly in L. -/
def bandExpansionLaw : Prop :=
  ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
    ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → (∑ p ∈ B, 1/(p:ℝ)) ≤ D →
    ∀ L m : ℕ, ∀ σ : Fin 4 → Fin m, Function.Surjective σ →
    ∃ c : (↥B → Label m) → ℝ,
      (∀ a : Fin m → ℕ, unitMean B L σ a =
        ∑ e, c e * ∏ p : ↥B, hit p.val a (e p)) ∧
      (∀ e, |c e| ≤ K * ∏ p : ↥B, if (e p).isSome then K/(p.val:ℝ) else 1) ∧
      |c (fun _ ↦ none) - ∏ p ∈ B, ((p:ℝ)/(p-1))^4 * (1-(m:ℝ)/(p-1))| ≤ K / 2^L

end RokickiConstant.MarkedMoments.Lag.Band
