/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasRunEndTargets

/-! # The exact run containing the first unused digit -/

open Filter Real Finset

namespace RokickiConstant.CrossBase

private theorem runEnd_mem (N : ℕ) : N ≤ primeRunEnd N ∧ rokickiDigit (primeRunEnd N) ≠ rokickiDigit N := by
  apply Nat.sInf_mem (s := {j : ℕ | N ≤ j ∧ rokickiDigit j ≠ rokickiDigit N})
  change ∃ j, N ≤ j ∧ rokickiDigit j ≠ rokickiDigit N
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one N) with h | h
  · simpa [h] using rokickiDigit_frequently_ne_zero N
  · simpa [h] using rokickiDigit_frequently_ne_one N

theorem lt_primeRunEnd (N : ℕ) : N < primeRunEnd N :=
  lt_of_le_of_ne (runEnd_mem N).1 (fun h ↦ (runEnd_mem N).2 (congrArg rokickiDigit h.symm))

theorem digit_eq_before_runEnd {N j : ℕ} (hNj : N ≤ j) (hj : j < primeRunEnd N) :
    rokickiDigit j = rokickiDigit N := by
  by_contra! hn
  exact (not_le.mpr hj) (Nat.sInf_le (s := {i : ℕ | N ≤ i ∧ rokickiDigit i ≠ rokickiDigit N})
    (show N ≤ j ∧ rokickiDigit j ≠ rokickiDigit N from ⟨hNj,hn⟩))

/-- Every earlier mismatch sees the same digit as its original digit again no later
than the exclusive end of the run containing the first unused position. -/
theorem exists_matching_digit_le_runEnd {m N : ℕ} (hm : m < N) :
    ∃ j, m < j ∧ j ≤ primeRunEnd N ∧ rokickiDigit j = rokickiDigit m := by
  by_cases he : rokickiDigit N = rokickiDigit m
  · exact ⟨N,hm,(runEnd_mem N).1,he⟩
  refine ⟨primeRunEnd N,hm.trans (lt_primeRunEnd N),le_rfl,?_⟩
  have := (runEnd_mem N).2
  have := rokickiDigit_le_one N
  have := rokickiDigit_le_one m
  have := rokickiDigit_le_one (primeRunEnd N)
  omega

/-- Once both bits have appeared beyond the seed, the entire run containing the
first unused digit has an opposite predecessor at or beyond the seed and before N. -/
theorem eventually_run_predecessor (S : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ m ≥ S, m < N ∧ rokickiDigit m ≠ rokickiDigit N ∧
      ∀ j, m < j → j < primeRunEnd N → rokickiDigit j = rokickiDigit N := by
  obtain ⟨x,hSx,hx⟩ := rokickiDigit_frequently_ne_zero S
  obtain ⟨y,hSy,hy⟩ := rokickiDigit_frequently_ne_one S
  filter_upwards [eventually_gt_atTop (max x y)] with N hN
  let T := (range N).filter fun j ↦ S ≤ j ∧ rokickiDigit j ≠ rokickiDigit N
  have hT : T.Nonempty := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one N) with he | he
    · exact ⟨x, mem_filter.mpr ⟨mem_range.mpr ((le_max_left _ _).trans_lt hN),hSx,he ▸ hx⟩⟩
    · exact ⟨y, mem_filter.mpr ⟨mem_range.mpr ((le_max_right _ _).trans_lt hN),hSy,he ▸ hy⟩⟩
  let m := T.max' hT
  obtain ⟨hmN,hSm,hm⟩ := mem_filter.mp (T.max'_mem hT)
  refine ⟨m,hSm,mem_range.mp hmN,hm,?_⟩
  intro j hmj hj
  by_cases h : j < N
  · by_contra! hn
    exact (not_le.mpr hmj) (T.le_max' j (mem_filter.mpr ⟨mem_range.mpr h,hSm.trans hmj.le,hn⟩))
  · exact digit_eq_before_runEnd (by omega) hj

/-- There are arbitrarily late N immediately before a change. -/
theorem frequently_runEnd_eq_succ : ∃ᶠ N : ℕ in atTop, primeRunEnd N = N+1 := by
  apply frequently_atTop.mpr
  intro T
  let N := primeRunEnd T - 1
  have h := lt_primeRunEnd T
  have hN : N+1 = primeRunEnd T := by dsimp [N]; omega
  have he := digit_eq_before_runEnd (show T ≤ N by omega) (show N < primeRunEnd T by omega)
  have hne : rokickiDigit (N+1) ≠ rokickiDigit N := by rw [hN,he]; exact (runEnd_mem T).2
  refine ⟨N,by omega,le_antisymm ?_ (lt_primeRunEnd N)⟩
  exact Nat.sInf_le (s := {j : ℕ | N ≤ j ∧ rokickiDigit j ≠ rokickiDigit N})
    (show N ≤ N+1 ∧ rokickiDigit (N+1) ≠ rokickiDigit N from ⟨by omega,hne⟩)

private def samplePrimes : List ℕ := [383,389,397,401,409,419,421]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sampleDigits (i : Fin 7) :
    rokickiDigit (74+i.val) = if i.val = 0 ∨ i.val = 5 then 1 else 0 := by
  have hc : ∀ j : Fin 7, (samplePrimes[j.val]!).Prime ∧
      Nat.count Nat.Prime (samplePrimes[j.val]!) = 74+j.val+1 ∧
      (samplePrimes[j.val]! % 4 = 3 ↔ j.val = 0 ∨ j.val = 5) := by decide +kernel
  obtain ⟨hp,hp',hr⟩ := hc i
  have he := Nat.nth_count hp
  rw [hp'] at he
  simp only [rokickiDigit,he,hr]

/-- The first unused convention distinguishes a run boundary at depth 75 from the
preceding target digit at 74. Depth 77 is internal to the same run. -/
theorem primeRunEnd_fixture :
    primeRunEnd 74 = 75 ∧ primeRunEnd 75 = 79 ∧ primeRunEnd 77 = 79 ∧ primeRunEnd 79 = 80 := by
  have hd {i : ℕ} (hi : 74 ≤ i) (hj : i ≤ 80) :
      rokickiDigit i = if i=74 ∨ i=79 then 1 else 0 := by
    have h := sampleDigits ⟨i-74,by omega⟩
    simpa [show 74+(i-74)=i by omega, show i-74=0 ↔ i=74 by omega,
      show i-74=5 ↔ i=79 by omega] using h
  have h {N R : ℕ} (hNR : N ≤ R) (hR : rokickiDigit R ≠ rokickiDigit N)
      (he : ∀ j, N ≤ j → j < R → rokickiDigit j = rokickiDigit N) : primeRunEnd N = R := by
    apply le_antisymm (Nat.sInf_le (s := {j : ℕ | N ≤ j ∧ rokickiDigit j ≠ rokickiDigit N})
      (show N ≤ R ∧ rokickiDigit R ≠ rokickiDigit N from ⟨hNR,hR⟩))
    exact le_of_not_gt fun hx ↦ (runEnd_mem N).2 (he _ (runEnd_mem N).1 hx)
  repeat' constructor
  all_goals apply h (by decide)
  all_goals first
    | rw [hd (by decide) (by decide),hd (by decide) (by decide)]; decide
    | intro j hj hk; rw [hd (by omega) (by omega),hd (by decide) (by decide)]; split <;> split <;> omega

end RokickiConstant.CrossBase
