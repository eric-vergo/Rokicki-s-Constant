/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFarPeriodTargets

/-! # Layer bounds for signed displacement vectors and anchored clusters -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

def offsetVector (u v : ℕ × ℕ) : ℤ × ℤ := ((u.1:ℤ)-v.1,(u.2:ℤ)-v.2)

def cross (v w : ℤ × ℤ) : ℤ := v.1*w.2 - w.1*v.2

def radius (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

/-- Collinearity here means containment in a line through zero. -/
def parallelVectors (F : Finset (ℤ × ℤ)) : Prop :=
  ∀ v ∈ F, ∀ w ∈ F, cross v w = 0

/-- In the parallel case R can be taken to be the least positive distance
in the maximum norm. No minimum is required for an empty set or singleton. -/
def layerEstimate (k P : ℕ) (F : Finset (ℤ × ℤ)) : Prop :=
  (¬ parallelVectors F → F.card * P ≤ 24*k^2) ∧
  (parallelVectors F → 1 < F.card → ∃ R : ℕ, 0 < R ∧ P < 6^R ∧ (F.card-1)*R ≤ 2*k)

/-- One period works for every set of distinct vectors in the strip. -/
def mixedLayerLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∀ n J : ℕ, n ≤ C*H → H ≤ J →
    let k := ⌊δ*H/16⌋₊
    ∀ u v : ℕ × ℕ, u ≠ v → heightEdge δ J k n u v →
      ∃ P : ℕ, ⌊δ*J/16⌋₊ < P^7 ∧
        ∀ F : Finset (ℤ × ℤ),
          (∀ x ∈ F, ∃ a b, heightEdge δ H k n a b ∧ x = offsetVector a b) →
          layerEstimate k P F

/-- Each hit in one window gives one vector relative to a fixed hit.
Here the cardinality really counts positions, even for collinear hits. -/
def mixedLayerClusterLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∀ n J : ℕ, n ≤ C*H → H ≤ J →
    let k := ⌊δ*H/16⌋₊
    ∀ u v : ℕ × ℕ, u ≠ v → heightEdge δ J k n u v →
      ∃ P : ℕ, ⌊δ*J/16⌋₊ < P^7 ∧
        ∀ (m : ℕ) (F : Finset (ℕ × ℕ)),
          (∀ w ∈ F, w.1 ≤ k ∧ w.2 ≤ k ∧ H ≤ max (n+w.1) (m+w.2) ∧
            shiftHit (n+w.1) (m+w.2) (1 / |(2:ℝ)^(n+w.1)-3^(m+w.2)|^δ)) →
          ∀ a ∈ F, let G := F.image (fun w ↦ offsetVector w a)
                   G.card = F.card ∧ layerEstimate k P G

end RokickiConstant.MixedPower
