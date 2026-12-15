/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRaceTargets
import research.CrossBaseSync

/-! # The integer carry records the race lead modulo three -/

namespace RokickiConstant.CrossBase.Sync

/-- Three leading bits distinguish the four possible integer carries. -/
def tag (x y z : ℕ) : ℤ :=
  if x = y ∧ y = z then 3 * (x : ℤ) else 1 + (x : ℤ)

set_option maxHeartbeats 2000000 in
/-- An allowed overlapping pair of three-bit words obeys the exact
carry identity, including both signed boundaries. -/
theorem tag_step {e b x y u v w : ℕ} (he : e ≤ 1) (hb : b ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (h : Allowed e b x y u v w) :
    tag u v w = 4 * tag x y u + ((b : ℤ) - e) - 3 * (2 * (x : ℤ) + y) := by
  obtain ⟨z, h, h'⟩ := h
  have hz : 0 ≤ z := by omega
  have hz' : z ≤ 3 := by omega
  interval_cases z <;> interval_cases e <;> interval_cases b <;>
    unfold tag <;> split_ifs <;> first | omega | interval_cases x <;> omega

/-- The carry of the output word at index 2i. -/
def state (d : ℕ → ℕ) (i : ℕ) : ℤ :=
  tag (d (2 * i)) (d (2 * i + 1)) (d (2 * i + 2))

/-- Excess of ones in the alternating word of phase a. -/
def phaseLead (a i : ℕ) : ℤ := if i % 2 = 0 then 0 else 2 * (a : ℤ) - 1

private def residue (d : ℕ → ℕ) (s : ℤ) (a i : ℕ) : ℤ :=
  lead d i - phaseLead a i - 2 * s * state d i

variable {d : ℕ → ℕ} {s : ℤ} {a t : ℕ}

private theorem step (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1) (ha : a ≤ 1)
    (hw : Windows d s a t) (i : ℕ) (hi : t ≤ 2 * i) :
    residue d s a (i + 1) % 3 = residue d s a i % 3 := by
  have hb : bit a i ≤ 1 := by unfold bit; omega
  have hl : ∀ b ≤ 1, normBit s b ≤ 1 := by intros; unfold normBit; split <;> omega
  have hm := tag_step (hl _ hb) (hl _ (hd i)) (hd _) (hd _) (hd _) (hd _) (hd _) (hw i hi)
  have he : phaseLead a (i + 1) = phaseLead a i + (2 * (bit a i : ℤ) - 1) := by
    unfold phaseLead bit
    split_ifs <;> omega
  have hδ : state d (i + 1) = 4 * state d i +
      ((normBit s (d i) : ℤ) - normBit s (bit a i)) - 3 * (2 * (d (2 * i) : ℤ) + d (2 * i + 1)) := by
    unfold state
    rw [show 2 * (i + 1) = 2 * i + 2 by omega]
    exact hm
  unfold residue lead
  rw [Finset.sum_range_succ, he, hδ]
  have := hd i
  rcases hs with rfl | rfl <;> norm_num [normBit] <;> omega

theorem fifteenthsRace_proof : fifteenthsRace := by
  intro d s A t hd hs hr hc
  obtain ⟨a, ha, h⟩ : ∃ a : ℕ, a ≤ 1 ∧ (15 : ℤ) ∣ A + s * 2 ^ t * (1 + 3 * a) := by
    rcases hc with h | h
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by norm_num; exact h⟩
  have hw : Windows d s a t := fun _ ht ↦ window hd hs hr ha h ht
  let r := residue d s a ((t + 1) / 2)
  refine ⟨r, r + (2 * (a : ℤ) - 1), by omega, ?_⟩
  intro i hi
  have hs' : residue d s a i % 3 = r % 3 := by
    have h₀ : (t + 1) / 2 ≤ i := by omega
    induction i, h₀ using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (step hd hs ha hw j (by omega)).trans (ih (by omega))
  have := hd (2 * i)
  unfold residue phaseLead state tag at hs'
  rcases hs with rfl | rfl <;> split_ifs at hs' ⊢ <;> omega

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.tag_step
#print axioms RokickiConstant.CrossBase.Sync.fifteenthsRace_proof
