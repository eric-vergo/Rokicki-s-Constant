/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeRaceEnergy

/-! # Triangular smoothing on a fixed finite prime support -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

/-- Each selection is counted once per containing window, normalized by
width times sample size. Both endpoint indices are below N. -/
noncomputable def smoothCoeff {r : ℕ} (F : Word (r + 2) → ℝ) (H N d : ℕ) : ℝ :=
  (∑ m ∈ range (N - (r + 1 + d)),
    (overlap H m (m + (r + 1 + d)) : ℝ) *
      ∑ f : Fin r ↪o Fin (r + d), F (selection m f)) / (H * (N : ℝ))

/-- For arbitrarily large fixed multiples of the logarithmic window,
impose signed cancellation and a geometric absolute-moment bound. -/
def smoothInput {r : ℕ} (F : Word (r + 2) → ℝ) : Prop :=
  ∀ M : ℕ, ∃ B ≥ M, let a := fun N ↦ smoothCoeff F (width B N) N
    (∀ k, Tendsto (fun N ↦ moment (N + 1) (a N) 1 k) atTop (𝓝 0)) ∧
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ k, ∀ᶠ N in atTop,
      moment (N + 1) (fun d ↦ |a N d|) 1 k ≤ C * A ^ k

/-- The sign is the product of the two class signs. -/
def pairSign (w : Word 2) : ℝ := if w 0 = w 1 then 1 else -1

/-- All four overlapping pair frequencies tend to one quarter. -/
def pairUniform : Prop :=
  ∀ w : Word 2, Tendsto (fun N : ℕ ↦
    (count (fun i ↦ (rokickiDigit i : Bit)) w N : ℝ) / N) atTop (𝓝 (1 / 4))

/-- Smoothed cancellation recovers the consecutive statistic. -/
def smoothTransfer : Prop :=
  ∀ r (F : Word (r + 2) → ℝ), (∀ w, |F w| ≤ 1) → smoothInput F →
    Tendsto (fun N : ℕ ↦
      (∑ m ∈ range N, F (block (fun i ↦ (rokickiDigit i : Bit)) (r + 2) m)) / N) atTop (𝓝 0)

/-- The zeroth signed pair moment is exactly a normalized second moment.
All orders together would give the four limiting pair frequencies. -/
def smoothRaceLaw : Prop :=
  (∀ H N : ℕ, moment (N + 1) (smoothCoeff pairSign H N) 1 0 =
    (raceEnergy N H - H * (N : ℝ)) / (2 * H * (N : ℝ))) ∧
    (smoothInput pairSign → pairUniform)

/-- Smoothed word biases suffice for binary normality of ρ. -/
def smoothWordLaw : Prop :=
  (∀ r (w : Word (r + 2)),
    smoothInput (fun v ↦ (if v = w then (1 : ℝ) else 0) - 1 / 2 ^ (r + 2))) →
      rokickiConstant.IsNormal 2

end RokickiConstant.MarkedMoments
