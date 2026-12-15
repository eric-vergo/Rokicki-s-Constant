/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandLocalTargets

/-! # Counting one common residue over the nonzero classes -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {m p : ℕ}

private theorem unique_slot {s : Finset (Fin m)}
    (a : Fin m → ℕ) (hp : p.Prime) (i : Fin m) (hi : i ∈ s)
    (he : ∀ j ∈ s, ∀ k ∈ s, a j ≡ a k [MOD p]) (hn : ¬p ∣ a i) :
    (∑ u ∈ Ico 1 p, if ∀ j ∈ s, p ∣ u + a j then (1:ℝ) else 0) = 1 := by
  let v := p - a i % p
  have h₁ := Nat.mod_lt (a i) hp.pos
  have h₂ : a i % p ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn
  have hv : v ∈ Ico 1 p := mem_Ico.mpr (by unfold v; omega)
  have h₃ : p ∣ v + a i := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod, Nat.mod_eq_of_lt (mem_Ico.mp hv).2]
    unfold v
    rw [Nat.sub_add_cancel h₁.le,Nat.mod_self]
  rw [sum_eq_single_of_mem v hv]
  · apply if_pos
    intro j hj
    exact Nat.modEq_zero_iff_dvd.mp
      (((he j hj i hi).add_left v).trans (Nat.modEq_zero_iff_dvd.mpr h₃))
  intro u hu hne
  refine if_neg fun h ↦ hne ?_
  have hv' := (Nat.modEq_zero_iff_dvd.mpr (h i hi)).trans (Nat.modEq_zero_iff_dvd.mpr h₃).symm
  rw [add_comm u,add_comm v] at hv'
  exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hv').eq_of_lt_of_lt
    (mem_Ico.mp hu).2 (mem_Ico.mp hv).2

theorem unit_slot_count {s : Finset (Fin m)} (hs : s.Nonempty)
    (a : Fin m → ℕ) (hp : p.Prime) :
    (∑ u ∈ Ico 1 p, if ∀ i ∈ s, p ∣ u + a i then (1:ℝ) else 0) =
      (if s.card = 1 then 1 else 0) + hit p a (some (false,s)) - hit p a (some (true,s)) := by
  obtain ⟨i,hi⟩ := hs
  have hu : s.Nonempty := ⟨i,hi⟩
  let E := ∀ j ∈ s, ∀ k ∈ s, a j ≡ a k [MOD p]
  have hd : (if s.card = 1 then (1:ℝ) else 0) + hit p a (some (false,s)) =
      if E then 1 else 0 := by
    by_cases h : s.card = 1
    · obtain ⟨j,hj⟩ := card_eq_one.mp h
      have he : E := by simp [E,hj,Nat.ModEq.refl]
      simp [hit,h,he]
    have h' : 2 ≤ s.card := by have := card_pos.mpr hu; omega
    simp [hit,h,h',E]
  rw [hd]
  by_cases he : E
  · rw [if_pos he]
    by_cases hn : p ∣ a i
    · have hall (j) (hj : j ∈ s) : p ∣ a j :=
        Nat.modEq_zero_iff_dvd.mp ((he j hj i hi).trans (Nat.modEq_zero_iff_dvd.mpr hn))
      rw [show hit p a (some (true,s)) = 1 from if_pos ⟨hu,hall⟩,sub_self]
      refine sum_eq_zero fun u h ↦ if_neg fun ha ↦ ?_
      have hh := Nat.le_of_dvd (mem_Ico.mp h).1 ((Nat.dvd_add_iff_left hn).mpr (ha i hi))
      exact (mem_Ico.mp h).2.not_ge hh
    have h₀ : ¬ (s.Nonempty ∧ ∀ j ∈ s, p ∣ a j) := fun h ↦ hn (h.2 i hi)
    rw [show hit p a (some (true,s)) = 0 from if_neg h₀,sub_zero]
    exact unique_slot a hp i hi he hn
  have h₀ : ¬ (s.Nonempty ∧ ∀ j ∈ s, p ∣ a j) := fun h ↦ he fun j hj k hk ↦
    (Nat.modEq_zero_iff_dvd.mpr (h.2 j hj)).trans (Nat.modEq_zero_iff_dvd.mpr (h.2 k hk)).symm
  rw [if_neg he,show hit p a (some (true,s)) = 0 from if_neg h₀,sub_zero]
  refine sum_eq_zero fun u _ ↦ if_neg fun ha ↦ he fun j hj k hk ↦ ?_
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl u)
    ((Nat.modEq_zero_iff_dvd.mpr (ha j hj)).trans (Nat.modEq_zero_iff_dvd.mpr (ha k hk)).symm)

end RokickiConstant.MarkedMoments.Lag.Band
