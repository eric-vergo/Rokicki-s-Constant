/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankMinimumTargets
import research.GapPacketCode
import Mathlib.Data.Nat.Totient

/-! # Signature words at arbitrary stride and the consecutive-prime obstruction -/

open Finset
namespace RokickiConstant.GapCarry

/-- h transitions, h+1 observations. The length of each past packet is L. -/
noncomputable def signatureWord (L d h i : ℕ) (j : Fin (h+1)) := pastLabel L (i+d*j.val)

/-- The phase tag costs just one symbol per word. -/
noncomputable def taggedWord (N d h i : ℕ) :=
  (i % rankPeriod N,signatureWord (rankDepth N) d h i)

/-- At stride one a fixed wheel restricts all h forward offsets.
All but the indicated number of starts have full words inside the shell. -/
def wheelWordLaw : Prop :=
  ∀ N L h P H : ℕ, L ≤ N → h ≤ N → 0 < P → P < N →
    ∃ I ⊆ Ico N (2*N), (∀ i ∈ I, i+h < 2*N) ∧
      (N-I.card)*(H+1) ≤ h*(H+1) + h*allPrime (3*N) ∧
      (I.image (signatureWord L 1 h)).card ≤
        P * (2^L * (P.totient * (H/P+1)).choose h)

/-- For any stride, a small total rank forces many words into a small set.
The missing d*h starts are exactly the boundary cost. -/
def rankWordLaw : Prop :=
  ∀ N d h A : ℕ, d*h ≤ N →
    ∃ I ⊆ Ico N (2*N), (∀ i ∈ I, i+d*h < 2*N) ∧
      (N-d*h-I.card)*(A+1) ≤ (h+1)*shortRankSum N ∧
      (I.image (signatureWord (rankDepth N) d h)).card ≤ rankPeriod N * (A+h+1).choose (h+1)

/-- The same count retains the initial phase. -/
def taggedWordLaw : Prop :=
  ∀ N d h A : ℕ, d*h ≤ N →
    ∃ I ⊆ Ico N (2*N), (∀ i ∈ I, i+d*h < 2*N) ∧
      (N-d*h-I.card)*(A+1) ≤ (h+1)*shortRankSum N ∧
      (I.image (taggedWord N d h)).card ≤ rankPeriod N * (A+h+1).choose (h+1)

end RokickiConstant.GapCarry
