/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleTargets

/-! # Tracking the exceptional starts of a path inside a binary block -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

variable {w : ℕ → ℕ} {s : Finset ℕ} {x y z k l M N b n d : ℕ}

def symbol (w : ℕ → ℕ) (i : ℕ) : ℤ := if w i = 0 then 1 else -1

/-- A path negates the sign at each unmatched step. -/
def path (w : ℕ → ℕ) (s : Finset ℕ) (x y k M : ℕ) : Prop :=
  ∃ bad : Finset ℕ, bad.card ≤ M ∧
    ∀ i ∈ s, i ∉ bad → symbol w (i+x) = (-1)^k * symbol w (i+y)

theorem path.zero (w : ℕ → ℕ) (s : Finset ℕ) (x : ℕ) : path w s x x 0 0 :=
  ⟨∅,by simp,by simp⟩

theorem path.trans (h : path w s x y k M) (g : path w s y z l N) : path w s x z (k+l) (M+N) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := g
  refine ⟨a ∪ b,(card_union_le ..).trans (Nat.add_le_add ha hb),?_⟩
  intro i hi hn
  rw [hu i hi (fun h ↦ hn (mem_union_left _ h)),hv i hi (fun h ↦ hn (mem_union_right _ h)),
    pow_add,mul_assoc]

theorem path.reverse (h : path w s x y 1 M) : path w s y x 1 M := by
  obtain ⟨a,ha,hu⟩ := h
  exact ⟨a,ha,fun i hi hn ↦ by rw [hu i hi hn]; ring⟩

theorem path.shift (h : path w s x y k M) {u v i j : ℕ}
    (hx : x = u) (hy : y = v) (hk : k = i) (hm : M = j) : path w s u v i j :=
  hx ▸ hy ▸ hk ▸ hm ▸ h

theorem path.closed (h : path w s x x k M) (hk : Odd k) : s.card ≤ M := by
  obtain ⟨a,ha,hu⟩ := h
  refine (card_le_card ?_).trans ha
  intro i hi
  by_contra hn
  have h := hu i hi hn
  rw [hk.neg_one_pow,symbol] at h
  split at h <;> norm_num at h

theorem path.forward (hw : ∀ i, w i ≤ 1)
    (hb : ∀ i ∈ s, b ≤ i+x) (hn : ∀ i ∈ s, i+x+d < b+n) :
    path w s x (x+d) 1 (hits w b n d) := by
  let T := s.filter fun i ↦ w (i+x) = w (i+x+d)
  refine ⟨T,?_,?_⟩
  · unfold hits
    refine card_le_card_of_injOn (fun i ↦ i+x) ?_ ?_
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hb i hi,by dsimp; have := hn i hi; omega⟩,he⟩
    exact fun _ _ _ _ he ↦ Nat.add_right_cancel he
  intro i hi ht
  have he : w (i+x) ≠ w (i+x+d) := fun h ↦ ht (mem_filter.mpr ⟨hi,h⟩)
  have hx := hw (i+x)
  have hy := hw (i+x+d)
  rw [← add_assoc,pow_one,neg_one_mul,symbol,symbol]
  split_ifs <;> omega

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.path.closed
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.path.forward
