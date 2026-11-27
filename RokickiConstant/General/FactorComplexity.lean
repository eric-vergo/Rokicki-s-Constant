/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases

/-!
# Factor complexity of binary sequences with long runs of both symbols

For a sequence `a : ℕ → Fin 2`, the factor complexity `p(L)` is the number of distinct words of
length `L` that occur in `a`, that is, the cardinality of the set of blocks
`(a n, a (n + 1), …, a (n + L - 1))`. A word `w` is right-special if both `w 0` and `w 1` occur.
Every occurring word has at least one occurring extension, so
`p(L + 1) ≥ p(L) + #{right-special words of length L}`.

If `a` has arbitrarily long runs of `0` and arbitrarily long runs of `1`, then for every `L ≥ 1`
the constant words `0ᴸ` and `1ᴸ` are right-special, so `p(L + 1) ≥ p(L) + 2`. Moreover the
lengths `r` of interior maximal runs of ones (a `0`, then exactly `r` ones, then a `0`) are
unbounded, and for each such length `r ≥ 1` the word `0 1ʳ` is right-special as well: it is
followed by `0` at the end of that run and by `1` inside any longer run. Hence `p(L) - 2L` tends
to infinity.

## Main definitions

* `RokickiConstant.BinarySeq.factor a L n`: the word of length `L` at position `n`.
* `RokickiConstant.BinarySeq.complexity a L`: the number of distinct words of length `L`
  occurring in `a`.
* `RokickiConstant.BinarySeq.IsRightSpecial a w`: both one-letter extensions of `w` occur.
* `RokickiConstant.BinarySeq.IsInteriorOneRun a r`: some `0 1ʳ 0` occurs.

## Main statements

* `RokickiConstant.BinarySeq.complexity_add_card_le`:
  `p(L) + #{right-special words of length L} ≤ p(L + 1)`, for every sequence.
* `RokickiConstant.BinarySeq.complexity_add_two_le`: `p(L) + 2 ≤ p(L + 1)` for `L ≥ 1`.
* `RokickiConstant.BinarySeq.complexity_add_three_le`: `p(r + 1) + 3 ≤ p(r + 2)` whenever
  `r ≥ 1` is the length of an interior maximal run of ones.
* `RokickiConstant.BinarySeq.two_mul_le_complexity`: `2L ≤ p(L)` for `L ≥ 1`.
* `RokickiConstant.BinarySeq.tendsto_complexity_sub_two_mul`: `p(L) - 2L → ∞`.

The last two use only the hypothesis that both symbols have runs of every length.
-/

open Filter

namespace RokickiConstant.BinarySeq

variable (a : ℕ → Fin 2)

/-- The word of length `L` that occurs at position `n` of `a`. -/
def factor (L n : ℕ) (t : Fin L) : Fin 2 := a (n + t)

/-- The factor complexity of `a`: the number of distinct words of length `L` that occur in `a`. -/
noncomputable def complexity (L : ℕ) : ℕ := Nat.card (Set.range (factor a L))

/-- A word is right-special in `a` if both of its one-letter extensions occur in `a`. -/
def IsRightSpecial {L : ℕ} (w : Fin L → Fin 2) : Prop :=
  ∀ c : Fin 2, Fin.snoc w c ∈ Set.range (factor a (L + 1))

/-- `a` has an interior maximal run of exactly `r` ones: the word `0 1ʳ 0` occurs in `a`. -/
def IsInteriorOneRun (r : ℕ) : Prop :=
  ∃ m, a m = 0 ∧ (∀ i < r, a (m + 1 + i) = 1) ∧ a (m + 1 + r) = 0

variable {a}

theorem factor_succ (L n : ℕ) : factor a (L + 1) n = Fin.snoc (factor a L n) (a (n + L)) := by
  funext t
  refine Fin.lastCases ?_ (fun i ↦ ?_) t
  · simp [factor]
  · simp only [Fin.snoc_castSucc]
    rfl

/-- The extension of `w` by `c` occurs exactly when some occurrence of `w` is followed by `c`. -/
theorem snoc_mem_range_factor_iff {L : ℕ} {w : Fin L → Fin 2} {c : Fin 2} :
    Fin.snoc w c ∈ Set.range (factor a (L + 1)) ↔
      ∃ n, (∀ t : Fin L, a (n + t) = w t) ∧ a (n + L) = c := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun t ↦ ?_, ?_⟩, fun ⟨n, hw, hc⟩ ↦ ⟨n, ?_⟩⟩
  · rw [factor_succ] at hn
    have := congrArg Fin.init hn
    simp only [Fin.init_snoc] at this
    exact congrFun this t
  · rw [factor_succ] at hn
    simpa using congrFun hn (Fin.last L)
  · rw [factor_succ, hc]
    congr 1
    funext t
    exact hw t

theorem mem_range_factor_of_snoc {L : ℕ} {w : Fin L → Fin 2} {c : Fin 2}
    (h : Fin.snoc w c ∈ Set.range (factor a (L + 1))) : w ∈ Set.range (factor a L) := by
  obtain ⟨n, hw, -⟩ := snoc_mem_range_factor_iff.mp h
  exact ⟨n, funext hw⟩

/-- **Right extensions.** Every occurring word has an occurring extension and every
right-special word has two, so `p(L) + #{right-special words of length L} ≤ p(L + 1)`. -/
theorem complexity_add_card_le (L : ℕ) :
    complexity a L + Nat.card {w : Fin L → Fin 2 // IsRightSpecial a w} ≤
      complexity a (L + 1) := by
  classical
  -- The preferred extension of an occurring word: `0` if it occurs, `1` otherwise.
  let e (w : Fin L → Fin 2) : Fin 2 := if Fin.snoc w 0 ∈ Set.range (factor a (L + 1)) then 0 else 1
  have he (w : Set.range (factor a L)) : Fin.snoc w.1 (e w.1) ∈ Set.range (factor a (L + 1)) := by
    obtain ⟨n, hn⟩ := w.2
    have hocc : Fin.snoc w.1 (a (n + L)) ∈ Set.range (factor a (L + 1)) :=
      ⟨n, by rw [factor_succ, hn]⟩
    simp only [e]
    split_ifs with h0
    · exact h0
    · rcases Fin.exists_fin_two.mp ⟨a (n + L), rfl⟩ with h | h
      · exact absurd (h ▸ hocc) h0
      · exact h ▸ hocc
  let f : Set.range (factor a L) ⊕ {w : Fin L → Fin 2 // IsRightSpecial a w} →
      Set.range (factor a (L + 1)) :=
    Sum.elim (fun w ↦ ⟨_, he w⟩) (fun w ↦ ⟨_, w.2 1⟩)
  have hf : Function.Injective f := by
    rintro (⟨w, hw⟩ | ⟨w, hw⟩) (⟨v, hv⟩ | ⟨v, hv⟩) h <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h <;>
      obtain ⟨rfl, hc⟩ := Fin.snoc_injective2 h
    · rfl
    · simp only [e] at hc
      split_ifs at hc with h0
      · exact absurd hc (by decide)
      · exact absurd (hv 0) h0
    · simp only [e] at hc
      split_ifs at hc with h0
      · exact absurd hc (by decide)
      · exact absurd (hw 0) h0
    · rfl
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_sum] at this

private theorem fin_two_eq_of_ne {x c d : Fin 2} (hcd : c ≠ d) (hx : x ≠ d) : x = c := by
  revert x c d
  decide

section Runs

variable (hrun : ∀ c : Fin 2, ∀ L, ∃ s, ∀ i < L, a (s + i) = c)
include hrun

/-- Each symbol occurs at arbitrarily late positions. -/
theorem exists_le_eq (c : Fin 2) (N : ℕ) : ∃ n, N ≤ n ∧ a n = c := by
  obtain ⟨s, hs⟩ := hrun c (N + 1)
  exact ⟨s + N, by omega, hs N (by omega)⟩

/-- Each symbol has runs of every length beginning at arbitrarily late positions. -/
theorem exists_le_forall_lt_eq (c : Fin 2) (N L : ℕ) :
    ∃ s, N ≤ s ∧ ∀ i < L, a (s + i) = c := by
  obtain ⟨s, hs⟩ := hrun c (N + L)
  refine ⟨max s N, le_max_right _ _, fun i hi ↦ ?_⟩
  have := hs (max s N - s + i) (by omega)
  rwa [show s + (max s N - s + i) = max s N + i by omega] at this

/-- A run of `c` of length `L` at `s` ends, at the first later occurrence of the other symbol. -/
private theorem exists_run_then_ne {c d : Fin 2} (hcd : c ≠ d) {s L : ℕ}
    (hs : ∀ i < L, a (s + i) = c) :
    ∃ n, s ≤ n ∧ (∀ i < L, a (n + i) = c) ∧ a (n + L) = d := by
  classical
  have hex : ∃ m, s + L ≤ m ∧ a m = d := exists_le_eq hrun d (s + L)
  let m := Nat.find hex
  obtain ⟨hm, hmd⟩ : s + L ≤ m ∧ a m = d := Nat.find_spec hex
  have hc : ∀ j, s ≤ j → j < m → a j = c := by
    intro j hsj hjm
    by_cases hj : j < s + L
    · simpa [show s + (j - s) = j by omega] using hs (j - s) (by omega)
    · have hne : a j ≠ d := fun h ↦ Nat.find_min hex hjm ⟨by omega, h⟩
      exact fin_two_eq_of_ne hcd hne
  refine ⟨m - L, by omega, fun i hi ↦ hc _ (by omega) (by omega), ?_⟩
  rwa [show m - L + L = m by omega]

/-- **Constant words are right-special.** -/
theorem isRightSpecial_const (L : ℕ) (c : Fin 2) : IsRightSpecial a (fun _ : Fin L ↦ c) := by
  intro d
  rw [snoc_mem_range_factor_iff]
  by_cases hcd : c = d
  · subst hcd
    obtain ⟨s, hs⟩ := hrun c (L + 1)
    exact ⟨s, fun t ↦ hs t (by omega), hs L (by omega)⟩
  · obtain ⟨s, hs⟩ := hrun c L
    obtain ⟨n, -, hn, hnd⟩ := exists_run_then_ne hrun hcd hs
    exact ⟨n, fun t ↦ hn t t.isLt, hnd⟩

/-- **Interior maximal runs of ones have unbounded lengths.** -/
theorem exists_isInteriorOneRun (N : ℕ) : ∃ r, N ≤ r ∧ IsInteriorOneRun a r := by
  classical
  obtain ⟨z, -, hz⟩ := exists_le_eq hrun 0 0
  obtain ⟨t, hzt, ht⟩ := exists_le_forall_lt_eq hrun 1 (z + 1) N
  -- the last zero before `t`, and the first zero after the run at `t`
  let m := Nat.findGreatest (fun j ↦ a j = 0) (t - 1)
  have hzm : z ≤ m := Nat.le_findGreatest (by omega) hz
  have hm0 : a m = 0 := Nat.findGreatest_spec (P := fun j ↦ a j = 0) (by omega : z ≤ t - 1) hz
  have hmt : m ≤ t - 1 := Nat.findGreatest_le _
  have hex : ∃ k, t ≤ k ∧ a k = 0 := exists_le_eq hrun 0 t
  let e := Nat.find hex
  obtain ⟨hte, he0⟩ : t ≤ e ∧ a e = 0 := Nat.find_spec hex
  have hone : ∀ j, a j ≠ 0 → a j = 1 := fun j ↦ fin_two_eq_of_ne (by decide)
  have hNe : t + N ≤ e := by
    by_contra! h
    have := ht (e - t) (by omega)
    rw [show t + (e - t) = e by omega, he0] at this
    exact absurd this (by decide)
  refine ⟨e - m - 1, by omega, m, hm0, fun i hi ↦ hone _ fun h ↦ ?_, ?_⟩
  · by_cases hi' : m + 1 + i ≤ t - 1
    · exact Nat.findGreatest_is_greatest (P := fun j ↦ a j = 0) (by omega) hi' h
    · exact Nat.find_min hex (show m + 1 + i < e by omega) ⟨by omega, h⟩
  · rwa [show m + 1 + (e - m - 1) = e by omega]

omit hrun in
/-- **`0 1ʳ` is right-special** when `r` is the length of an interior maximal run of ones and a
longer such run exists: it is followed by `0` at the end of the first run and by `1` inside the
second. -/
theorem isRightSpecial_zero_ones {r r' : ℕ} (hr : IsInteriorOneRun a r)
    (hr' : IsInteriorOneRun a r') (hlt : r < r') :
    IsRightSpecial a (Fin.cons 0 fun _ ↦ 1 : Fin (r + 1) → Fin 2) := by
  have occ {m : ℕ} (h0 : a m = 0) (h1 : ∀ i < r, a (m + 1 + i) = 1) :
      ∀ t : Fin (r + 1), a (m + t) = (Fin.cons 0 fun _ ↦ 1 : Fin (r + 1) → Fin 2) t := by
    intro t
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · simpa using h0
    · rw [Fin.cons_succ, Fin.val_succ, show m + (↑i + 1) = m + 1 + ↑i by omega]
      exact h1 i i.isLt
  obtain ⟨m, hm0, hm1, hme⟩ := hr
  obtain ⟨m', hm0', hm1', -⟩ := hr'
  intro c
  rw [snoc_mem_range_factor_iff]
  rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
  · exact ⟨m, occ hm0 hm1, by rwa [show m + (r + 1) = m + 1 + r by omega]⟩
  · refine ⟨m', occ hm0' fun i hi ↦ hm1' i (by omega), ?_⟩
    rw [show m' + (r + 1) = m' + 1 + r by omega]
    exact hm1' r hlt

/-- **`p(L + 1) ≥ p(L) + 2`** for every `L ≥ 1`: both `0ᴸ` and `1ᴸ` are right-special. -/
theorem complexity_add_two_le {L : ℕ} (hL : 1 ≤ L) : complexity a L + 2 ≤ complexity a (L + 1) := by
  refine le_trans ?_ (complexity_add_card_le L)
  gcongr
  let f : Fin 2 → {w : Fin L → Fin 2 // IsRightSpecial a w} :=
    fun c ↦ ⟨fun _ ↦ c, isRightSpecial_const hrun L c⟩
  have hf : Function.Injective f := fun c d h ↦
    congrFun (congrArg Subtype.val h) ⟨0, hL⟩
  simpa using Nat.card_le_card_of_injective f hf

/-- **`p(r + 2) ≥ p(r + 1) + 3`** when `r ≥ 1` is the length of an interior maximal run of
ones: `0ʳ⁺¹`, `1ʳ⁺¹` and `0 1ʳ` are right-special. -/
theorem complexity_add_three_le {r : ℕ} (hr0 : 0 < r) (hr : IsInteriorOneRun a r) :
    complexity a (r + 1) + 3 ≤ complexity a (r + 2) := by
  refine le_trans ?_ (complexity_add_card_le (r + 1))
  gcongr
  obtain ⟨r', hr', hrr'⟩ := exists_isInteriorOneRun hrun (r + 1)
  let w : Fin 3 → Fin (r + 1) → Fin 2 := ![fun _ ↦ 0, fun _ ↦ 1, Fin.cons 0 fun _ ↦ 1]
  have hinj : Function.Injective w := by
    have v0 (i : Fin 3) : w i 0 = ![0, 1, 0] i := by fin_cases i <;> rfl
    have v1 (i : Fin 3) : w i (Fin.succ ⟨0, hr0⟩) = ![0, 1, 1] i := by fin_cases i <;> rfl
    intro i j h
    have e0 := (v0 i).symm.trans ((congrFun h 0).trans (v0 j))
    have e1 := (v1 i).symm.trans ((congrFun h _).trans (v1 j))
    fin_cases i <;> fin_cases j <;> simp at e0 e1 ⊢
  have hw (i : Fin 3) : IsRightSpecial a (w i) := by
    fin_cases i
    · exact isRightSpecial_const hrun _ 0
    · exact isRightSpecial_const hrun _ 1
    · exact isRightSpecial_zero_ones hr hrr' (by omega)
  let f : Fin 3 → {w : Fin (r + 1) → Fin 2 // IsRightSpecial a w} := fun i ↦ ⟨w i, hw i⟩
  have hf : Function.Injective f := fun i j h ↦ hinj (congrArg Subtype.val h)
  simpa using Nat.card_le_card_of_injective f hf

/-- **`p(L) ≥ 2L`** for every `L ≥ 1`. -/
theorem two_mul_le_complexity {L : ℕ} (hL : 1 ≤ L) : 2 * L ≤ complexity a L := by
  induction L, hL using Nat.le_induction with
  | base =>
    have h : _ ≤ complexity a 1 := complexity_add_card_le (a := a) 0
    have h0 : 1 ≤ complexity a 0 := Nat.card_pos (α := Set.range (factor a 0))
    have : Nonempty {w : Fin 0 → Fin 2 // IsRightSpecial a w} :=
      ⟨⟨_, isRightSpecial_const hrun 0 0⟩⟩
    have hs : 1 ≤ Nat.card {w : Fin 0 → Fin 2 // IsRightSpecial a w} := Nat.card_pos
    omega
  | succ L hL ih =>
    have := complexity_add_two_le hrun hL
    omega

/-- **`p(L) - 2L → ∞`.** The excess `p(L) - 2L` never decreases for `L ≥ 1`, and it grows at
`L = r + 2` for every length `r ≥ 1` of an interior maximal run of ones; these lengths are
unbounded. -/
theorem tendsto_complexity_sub_two_mul :
    Tendsto (fun L ↦ (complexity a L : ℤ) - 2 * L) atTop atTop := by
  set D : ℕ → ℤ := fun L ↦ (complexity a L : ℤ) - 2 * L
  have hmono : ∀ L, 1 ≤ L → ∀ k, D L ≤ D (L + k) := by
    intro L hL k
    induction k with
    | zero => simp
    | succ k ih =>
      have := complexity_add_two_le hrun (L := L + k) (by omega)
      simp only [D, ← Nat.add_assoc] at ih ⊢
      push_cast at this ⊢
      omega
  have hgrow : ∀ K : ℕ, ∃ L, 1 ≤ L ∧ (K : ℤ) ≤ D L := by
    intro K
    induction K with
    | zero => exact ⟨1, le_rfl, by have := two_mul_le_complexity hrun le_rfl; simp [D]; omega⟩
    | succ K ih =>
      obtain ⟨L, hL, hK⟩ := ih
      obtain ⟨r, hLr, hr⟩ := exists_isInteriorOneRun hrun L
      have h3 := complexity_add_three_le hrun (by omega) hr
      have hm := hmono L hL (r + 1 - L)
      rw [show L + (r + 1 - L) = r + 1 by omega] at hm
      refine ⟨r + 2, by omega, ?_⟩
      simp only [D] at hK hm ⊢
      push_cast at hm h3 ⊢
      omega
  refine tendsto_atTop_atTop.2 fun b ↦ ?_
  obtain ⟨L, hL, hK⟩ := hgrow b.toNat
  refine ⟨L, fun L' hL' ↦ ?_⟩
  have := hmono L hL (L' - L)
  rw [show L + (L' - L) = L' by omega] at this
  have : b ≤ (b.toNat : ℤ) := Int.self_le_toNat b
  omega

end Runs

end RokickiConstant.BinarySeq
