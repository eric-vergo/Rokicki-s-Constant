/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftWheel
import research.GapLiftPairSwitchTargets

/-! # Reserving widely separated pairs of gaps, uniformly in the coded output -/

open Filter Finset Real
namespace RokickiConstant.GapModel

lemma twin_space {H : ℕ → ℕ} (h : tinyCap H) (L : ℕ) :
    ∃ i ≥ L, H i < step primes i ∧ H (i+1) < step primes (i+1) := by
  obtain ⟨n,hn,hl,hs⟩ := ((eventually_ge_atTop (L+2)).and
    ((loglog_grows.eventually_ge_atTop 4).and (tiny_short h zero_lt_one))).exists
  obtain ⟨b,hb,hc⟩ := hs
  by_contra! he
  let S := (range (3*n)).filter fun i ↦ step primes i ≤ b
  have hu : Ico n (2*n-1) ⊆ S ∪ S.image (fun i ↦ i-1) := by
    intro i hi
    obtain ⟨ha,ha'⟩ := mem_Ico.mp hi
    by_cases hg : H i < step primes i
    · have hg' := he i (by omega) hg
      exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),hg'.trans (hb _ (mem_Ico.mpr (by omega)))⟩,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (by omega),(not_lt.mp hg).trans (hb _ (mem_Ico.mpr (by omega)))⟩)
  have hu' := (card_le_card hu).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))
  rw [Nat.card_Ico] at hu'
  have hb' : (shortCount b (3*n) : ℝ)*4 ≤ n :=
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (by simpa using hc)
  have hs' : S.card*4 ≤ n := by unfold shortCount at hb'; exact_mod_cast hb'
  omega

namespace LiftWheel

variable {M N : ℕ} (W : LiftWheel M N)

lemma tiny_three : tinyCap (fun i ↦ 3*W.cap i) := by
  intro ε he
  filter_upwards [W.tiny (ε/3) (by positivity)] with i hi
  push_cast
  linarith

/-- A reserve amount at i may instead be spent twice at i+1. -/
structure Slots (a : ℕ → ℕ) : Prop where
  valid : ∀ i, a i ≠ 0 → W.cut 0 ≤ i ∧ a i = W.amp i ∧
    3*W.cap i < step primes i ∧ 3*W.cap (i+1) < step primes (i+1)
  sparse : ∀ i j, a i ≠ 0 → a j ≠ 0 → i < j → 2*(i+1) < j
  often : ∃ᶠ i in atTop, 0 < a i

lemma slots : ∃ a, W.Slots a := by
  classical
  choose pick hp hs using twin_space W.tiny_three
  let f : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (pick (W.cut 0)) (fun _ i ↦ pick (2*(i+1)+1))
  have hg (i : ℕ) : 2*(f i+1) < f (i+1) := hp _
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun i ↦ by have := hg i; omega
  have hc (i : ℕ) : W.cut 0 ≤ f i :=
    (show W.cut 0 ≤ f 0 from hp _).trans (hf.monotone (Nat.zero_le _))
  let a := (Set.range f).indicator W.amp
  have hm (i) (hi : a i ≠ 0) : i ∈ Set.range f := by
    by_contra h
    exact hi (Set.indicator_of_notMem h _)
  refine ⟨a,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := hm i hi
    refine ⟨hc j,Set.indicator_of_mem (Set.mem_range_self _) _,?_⟩
    cases j with
    | zero => exact hs (W.cut 0)
    | succ j => exact hs (2*(f j+1)+1)
  · intro i j hi hj hij
    obtain ⟨u,rfl⟩ := hm i hi
    obtain ⟨v,rfl⟩ := hm j hj
    exact (hg u).trans_le (hf.monotone (hf.lt_iff_lt.mp hij))
  · refine frequently_atTop.mpr fun n ↦ ⟨f n,hf.id_le n,?_⟩
    rw [show a (f n) = W.amp (f n) from Set.indicator_of_mem (Set.mem_range_self _) _,W.amplitude (hc n)]
    exact (W.active _).pos

end LiftWheel

end RokickiConstant.GapModel
