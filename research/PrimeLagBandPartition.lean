/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMassTargets

/-! # The prime bands partition all primes through the cutoff -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {y b : ℕ}

theorem primes_sub (y j : ℕ) : primes y j ⊆ allPrimes y := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩

private theorem index_lt {j p : ℕ} (hp : 2 ≤ p) (h : p^(2^j) ≤ y) : j < y :=
  (show j < 2^j from Nat.lt_two_pow_self).trans ((show 2^j < 2^(2^j) from Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left hp _).trans h))

theorem prime_band_cover (y : ℕ) :
    (univ : Finset (Fin (y+1))).biUnion (fun j : Fin (y+1) ↦ primes y j.val) = allPrimes y := by
  ext p
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact primes_sub _ _ hj
  intro hp
  obtain ⟨hn,hp⟩ := mem_filter.mp hp
  let A := (range (y+1)).filter fun j ↦ p^(2^j) ≤ y
  have hA : A.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,by simpa using (mem_Icc.mp hn).2⟩⟩
  let j := A.max' hA
  obtain ⟨hj,h₁⟩ := mem_filter.mp (show j ∈ A from max'_mem _ hA)
  refine mem_biUnion.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,mem_filter.mpr ⟨hn,hp,h₁,?_⟩⟩
  change y < p^(2^(j+1))
  by_contra! h
  have he := index_lt hp.two_le h
  exact (Nat.lt_succ_self j).not_ge (le_max' A (j+1)
    (mem_filter.mpr ⟨mem_range.mpr (he.trans (Nat.lt_succ_self y)),h⟩))

theorem same_band {i j p : ℕ} (hi : p ∈ primes y i) (hj : p ∈ primes y j) : i = j := by
  have h {i j : ℕ} (hi : p ∈ primes y i) (hj : p ∈ primes y j) : ¬ i < j := by
    intro hlt
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    exact h₁.2.2.not_ge ((Nat.pow_le_pow_right h₁.1.pos
      (Nat.pow_le_pow_right (by decide : 0 < 2) hlt)).trans h₂.2.1)
  exact le_antisymm (not_lt.mp (h hj hi)) (not_lt.mp (h hi hj))

theorem prime_band_disjoint (y : ℕ) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin (y+1)))) (fun j : Fin (y+1) ↦ primes y j.val) :=
  fun _ _ _ _ h ↦ disjoint_left.mpr fun _ ha hb ↦ h (Fin.ext (same_band ha hb))

theorem part_sub {s : Fin (y+1) → Finset ℕ} (hs : s ∈ selections y b) (j : Fin (y+1)) :
    s j ⊆ primes y j.val ∧ (s j).card ≤ b+j.val := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hs j)
  exact ⟨mem_powerset.mp h₁,h₂⟩

theorem part_disjoint {s : Fin (y+1) → Finset ℕ} (hs : s ∈ selections y b) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin (y+1)))) s :=
  fun i hi j hj h ↦ Disjoint.mono (part_sub hs i).1 (part_sub hs j).1
    (prime_band_disjoint y hi hj h)

theorem selected_sub {s : Fin (y+1) → Finset ℕ} (hs : s ∈ selections y b) :
    selected s ⊆ allPrimes y := by
  intro p hp
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
  exact primes_sub _ _ ((part_sub hs j).1 hj)

theorem part_unique : Set.InjOn (fun s ↦ period (selected (y := y) s))
    (↑(selections y b) : Set _) := by
  have he {s : Fin (y+1) → Finset ℕ} (hs : s ∈ selections y b) :
      (period (selected s)).primeFactors = selected s :=
    Nat.primeFactors_prod fun _ hp ↦ (mem_filter.mp (selected_sub hs hp)).2
  have hh {s : Fin (y+1) → Finset ℕ} (hs : s ∈ selections y b) (j) :
      s j = selected s ∩ primes y j.val := by
    ext p
    refine ⟨fun hp ↦ mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hp⟩,(part_sub hs j).1 hp⟩,
      fun h ↦ ?_⟩
    obtain ⟨hp,hj⟩ := mem_inter.mp h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
    have : k = j := Fin.ext (same_band ((part_sub hs k).1 hk) hj)
    exact this ▸ hk
  intro s hs t ht h
  have hg : selected s = selected t := (he hs).symm.trans
    ((congrArg Nat.primeFactors h).trans (he ht))
  exact funext fun j ↦ (hh hs j).trans ((congrArg (· ∩ primes y j.val) hg).trans (hh ht j).symm)

theorem test_expand (y b i : ℕ) :
    test y b i = ∑ s ∈ selections y b, ∏ p ∈ selected s, localTerm p i := by
  rw [test,← Fin.prod_univ_eq_prod_range]
  unfold truncated
  rw [prod_univ_sum]
  exact sum_congr rfl fun _ hs ↦ (prod_biUnion (part_disjoint hs)).symm

end RokickiConstant.MarkedMoments.Lag.Band
