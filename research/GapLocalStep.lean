/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapRealizes
import research.GapBoundedChain

/-! # Gaps inside groups and at the seams between groups -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {a b c n : ℕ} {x d : ℕ → ℕ}

theorem Group.ceiling_eq (G : S.Group a b) (hn : n ∈ Ico a b) :
    S.ceiling n = S.ceiling a := by
  rw [ceiling, ite_eq_left (G.late.trans (mem_Ico.mp hn).1), G.stage hn,
    ceiling, ite_eq_left G.late]

theorem Group.small_inside (G : S.Group a b) (O : S.Output a b d x)
    (hn : n ∈ Ico a b) (hu : n+1 < b) (hg : step primes n ≤ 2 * S.ceiling n) :
    step x n = step primes n := by
  have hl := (mem_Ico.mp hn).1
  have h₀ : ¬S.isolated a := by
    intro h
    rw [G.ceiling_eq hn] at hg
    exact (h.2 n (mem_Ico.mpr (by have := G.full h; omega))).not_ge hg
  obtain ⟨t, _, _, he⟩ := O.packed h₀
  have hp := primes_mono.monotone hl
  have hq := primes_mono.monotone (hl.trans (Nat.le_succ n))
  rw [step, he _ hn, he _ (mem_Ico.mpr ⟨by omega, hu⟩), step]
  omega

theorem Group.diameter (G : S.Group a b) (hi : ¬S.isolated a) (hn : n ∈ Ico a b) :
    primes n - primes a < S.amplitude a := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  obtain ⟨hb,hg,_⟩ := G.packed hi
  have ha := chain_span (n := a) (k := n-a) (B := S.B (S.idx a)) (fun j hj ↦
    hg j (mem_Ico.mpr (by have := mem_Ico.mp hj; omega)))
  rw [Nat.add_sub_of_le hl] at ha
  have ht := Nat.mul_le_mul_left (S.B (S.idx a))
    (show n-a ≤ (S.level (S.idx a)).K by omega)
  have he := (S.level (S.idx a)).large
  rw [amplitude, ite_eq_left G.late]
  omega

theorem Group.boundary (G : S.Group a b) (H : S.Group b c)
    (O : S.Output a b d x) (U : S.Output b c d x) (hn : n+1=b)
    (hg : step primes n ≤ 2*S.ceiling n) :
    S.B (S.idx n) < step primes n ∧ S.B (S.idx n) < step x n := by
  have hp := G.pos
  have hm : n ∈ Ico a b := mem_Ico.mpr (by omega)
  have hj := G.stage hm
  have hw := G.within
  have hs : b < S.cut (S.idx a + 1) := by
    by_contra! hbad
    have he : n = S.cut (S.idx a + 1) - 1 := by omega
    have hv := S.seam (S.idx a+1)
    rw [← he, S.succ, pow_succ] at hv
    rw [G.ceiling_eq hm, ceiling, ite_eq_left G.late] at hg
    omega
  have hk := S.idx_eq ((S.cut_idx G.late).trans hp.le) hs
  have hi : ¬S.isolated a := by
    intro ha
    rw [G.ceiling_eq hm] at hg
    exact (ha.2 n (mem_Ico.mpr (by have := G.full ha; omega))).not_ge hg
  have ht : ¬S.isolated b := by
    intro hb
    exact (hb.2 n (mem_Ico.mpr (by omega))).not_ge
      (hg.trans (Nat.mul_le_mul_left _ (S.ceiling_mono (by omega))))
  rw [hj]
  refine ⟨by simpa only [show b-1=n by omega] using (G.packed hi).2.2, ?_⟩
  obtain ⟨t, _, hu, ho⟩ := O.packed hi
  obtain ⟨v, _, _, hv⟩ := U.packed ht
  have hl := (S.valid _ _ (S.cut_idx G.late)).2.2.2.2.1
  have hr := ((S.level (S.idx a)).slots a hl).2.2.2 b hp
  have hd := G.diameter hi hm
  have hB := threshold_lt_amplitude G.late
  rw [step, hn, ho n hm, hv b (mem_Ico.mpr ⟨le_rfl,H.pos⟩), anchor, anchor, hk]
  rw [amplitude, ite_eq_left G.late] at hd hu hB
  omega

end RokickiConstant.GapModel.Schedule
