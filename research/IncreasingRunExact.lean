/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.IncreasingRunWords
import research.RecurrentPrimeWords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-! # Exact factor count in the increasing-run example -/

namespace RokickiConstant.IncreasingRun

/-- A start has a first bit, a nonempty suffix of its run, and a complete next run.
The two possible orientations have different equality cases. -/
private structure Frame where
  c : Bool
  s : ℕ
  j : ℕ
  pos : 0 < s
  fit : if c then s ≤ j else s ≤ j + 1

private def Frame.start (f : Frame) : ℕ :=
  if f.c then f.j * (f.j + 1) - f.s else (f.j + 1) * (f.j + 1) - f.s

private def bit (c : Bool) : Fin 2 := if c then 1 else 0

private theorem exists_frame (n : ℕ) : ∃ f : Frame, f.start = n := by
  let j := n.sqrt
  have hlo : j * j ≤ n := Nat.sqrt_le n
  have hhi : n < (j + 1) * (j + 1) := Nat.lt_succ_sqrt n
  by_cases h : n < j * (j + 1)
  · refine ⟨⟨true, j * (j + 1) - n, j, by omega, ?_⟩, ?_⟩
    · simp only [ite_true]
      rw [Nat.mul_add, Nat.mul_one] at *
      omega
    · simp only [Frame.start, ite_true]
      omega
  · refine ⟨⟨false, (j + 1) * (j + 1) - n, j, by omega, ?_⟩, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul] at *
      omega
    · simp only [Frame.start, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The first two switch positions are s and s+j+1. -/
private theorem Frame.read (f : Frame) {u : ℕ} (hu : u ≤ f.s + f.j + 1) :
    digit (f.start + u) = if u < f.s then bit f.c else
      if u < f.s + f.j + 1 then bit (!f.c) else bit f.c := by
  obtain ⟨c, s, j, hs, hfit⟩ := f
  cases c <;> simp at hfit <;> simp only [Frame.start, Bool.false_eq_true, ↓reduceIte,
    bit, Bool.not_false, Bool.not_true] at *
  · split_ifs with h h'
    · rw [show (j + 1) * (j + 1) - s + u = j * (j + 1) + (j + 1 - s + u) by
            rw [Nat.add_mul, Nat.one_mul]; omega]
      exact digit_zero_run (by omega)
    · rw [show (j + 1) * (j + 1) - s + u = (j + 1) * (j + 1) + (u - s) by
            have h₀ : s ≤ (j + 1) * (j + 1) := by nlinarith
            omega]
      exact digit_one_run (by omega)
    · rw [show (j + 1) * (j + 1) - s + u = (j + 1) * (j + 1 + 1) + 0 by
            rw [show (j + 1) * (j + 1 + 1) = (j + 1) * (j + 1) + (j + 1) by
              rw [Nat.mul_add, Nat.mul_one]]
            have h₀ : s ≤ (j + 1) * (j + 1) := by nlinarith
            omega]
      exact digit_zero_run (by omega)
  · split_ifs with h h'
    · rw [show j * (j + 1) - s + u = j * j + (j - s + u) by
            rw [Nat.mul_add, Nat.mul_one]; omega]
      exact digit_one_run (by omega)
    · rw [show j * (j + 1) - s + u = j * (j + 1) + (u - s) by
            have h₀ : s ≤ j * (j + 1) := by nlinarith
            omega]
      exact digit_zero_run (by omega)
    · rw [show j * (j + 1) - s + u = (j + 1) * (j + 1) + 0 by
            rw [Nat.add_mul, Nat.one_mul]
            have h₀ : s ≤ j * (j + 1) := by nlinarith
            omega]
      exact digit_one_run (by omega)

private def Frame.key (M : ℕ) (f : Frame) : Bool × ℕ × ℕ :=
  (f.c, min f.s M, min (f.s + f.j + 1) M)

private theorem key_eq_of_factor_eq {M : ℕ} (hm : 0 < M) {f g : Frame}
    (h : BinarySeq.factor digit M f.start = BinarySeq.factor digit M g.start) :
    f.key M = g.key M := by
  have eq (u : ℕ) (hu : u < M) (hf : u ≤ f.s + f.j + 1) (hg : u ≤ g.s + g.j + 1) :
      (if u < f.s then bit f.c else if u < f.s + f.j + 1 then bit (!f.c) else bit f.c) =
      (if u < g.s then bit g.c else if u < g.s + g.j + 1 then bit (!g.c) else bit g.c) := by
    simpa only [← f.read hf, ← g.read hg] using
      (show digit (f.start + u) = digit (g.start + u) from congrFun h (⟨u, hu⟩ : Fin M))
  have fp := f.pos
  have gp := g.pos
  have c : f.c = g.c := by
    have hb := eq 0 hm (by omega) (by omega)
    simp only [fp, gp, ↓reduceIte] at hb
    cases h₁ : f.c <;> cases h₂ : g.c <;> simp_all [bit]
  have hne : bit g.c ≠ bit (!g.c) := by cases g.c <;> decide
  have s : min f.s M = min g.s M := by
    by_contra! hn
    have e := eq (min f.s g.s) (by omega) (by omega) (by omega)
    rw [c] at e
    split_ifs at e <;> omega
  have t : min (f.s + f.j + 1) M = min (g.s + g.j + 1) M := by
    by_contra! hn
    have e := eq (min (f.s + f.j + 1) (g.s + g.j + 1)) (by omega) (by omega) (by omega)
    rw [c] at e
    split_ifs at e <;> omega
  simp [Frame.key, c, s, t]

private theorem factor_eq_of_key_eq {M : ℕ} {f g : Frame} (h : f.key M = g.key M) :
    BinarySeq.factor digit M f.start = BinarySeq.factor digit M g.start := by
  simp only [Frame.key, Prod.mk.injEq] at h
  obtain ⟨cf, sf, tf⟩ := h
  by_cases ht : f.s + f.j + 1 < M
  · have hs : f.s = g.s := by omega
    have hj : f.j = g.j := by omega
    have he : f = g := by cases f; cases g; congr
    rw [he]
  · funext u
    have hu := u.isLt
    change digit (f.start + u.val) = digit (g.start + u.val)
    rw [f.read (by omega), g.read (by omega), cf]
    split_ifs <;> first | rfl | omega

/-- The three cases record zero, one, or at least two switches in a word of length L+1. -/
private abbrev Code (L : ℕ) := Bool ⊕ ((Bool × Fin L) ⊕ (Σ i : Fin L, Fin i.val))

private def frameOf (L : ℕ) : Code L → Frame
  | .inl c => ⟨c, L + 1, L + 1, by omega, by split <;> omega⟩
  | .inr (.inl (c, i)) => ⟨c, i.val + 1, L + 1, by omega, by have := i.isLt; split <;> omega⟩
  | .inr (.inr ⟨k, i⟩) =>
    if h : i.val + 1 ≤ k.val - i.val then
      ⟨false, i.val + 1, k.val - i.val - 1, by omega, by change i.val + 1 ≤ k.val - i.val - 1 + 1; omega⟩
    else
      ⟨true, k.val - i.val, i.val, by have := i.isLt; omega, by change k.val - i.val ≤ i.val; omega⟩

private def codeOf (L : ℕ) (f : Frame) : Code L :=
  if h : L + 1 ≤ f.s then .inl f.c
  else if h' : L + 1 ≤ f.s + f.j + 1 then
    .inr (.inl (f.c, ⟨f.s - 1, by have := f.pos; omega⟩))
  else .inr (.inr ⟨⟨f.s + f.j, by omega⟩,
    ⟨if f.c then f.j else f.s - 1, by change (if f.c then f.j else f.s - 1) < f.s + f.j; have := f.pos; split <;> omega⟩⟩)

private theorem codeOf_frameOf (L : ℕ) (d : Code L) : codeOf L (frameOf L d) = d := by
  rcases d with c | ⟨c, i⟩ | ⟨k, i⟩
  · simp [codeOf, frameOf]
  · have hi := i.isLt
    simp [codeOf, frameOf, show ¬ L + 1 ≤ i.val + 1 by omega, show L + 1 ≤ i.val + 1 + (L + 1) + 1 by omega]
  · have hi := i.isLt
    have hk := k.isLt
    by_cases h : i.val + 1 ≤ k.val - i.val
    · simp only [frameOf, dite_eq_left h]
      simp only [codeOf, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> try omega
      all_goals
        apply congrArg Sum.inr
        apply congrArg Sum.inr
        apply Sigma.ext (Fin.ext (by dsimp; omega))
        apply (Fin.heq_ext_iff (by dsimp; omega)).2
        dsimp
    · simp only [frameOf, dite_eq_right h]
      simp only [codeOf, ↓reduceIte]
      split_ifs <;> try omega
      all_goals
        apply congrArg Sum.inr
        apply congrArg Sum.inr
        apply Sigma.ext (Fin.ext (by dsimp; omega))
        apply (Fin.heq_ext_iff (by dsimp; omega)).2
        dsimp

private theorem codeOf_eq_of_key_eq {L : ℕ} {f g : Frame}
    (he : f.key (L + 1) = g.key (L + 1)) : codeOf L f = codeOf L g := by
  simp only [Frame.key, Prod.mk.injEq] at he
  obtain ⟨hc, hs, ht⟩ := he
  by_cases h₁ : L + 1 ≤ f.s
  · simp [codeOf, h₁, show L + 1 ≤ g.s by omega, hc]
  · have se : f.s = g.s := by omega
    by_cases h₂ : L + 1 ≤ f.s + f.j + 1
    · simp [codeOf, show ¬ L + 1 ≤ g.s by omega,
        show L + 1 ≤ g.s + g.j + 1 by omega, hc, se]
      omega
    · have je : f.j = g.j := by omega
      have e : f = g := by cases f; cases g; congr
      rw [e]

private theorem frameOf_codeOf_key (L : ℕ) (f : Frame) :
    (frameOf L (codeOf L f)).key (L + 1) = f.key (L + 1) := by
  have hp := f.pos
  have hf := f.fit
  by_cases h₁ : L + 1 ≤ f.s
  · simp only [codeOf, dite_eq_left h₁, frameOf, Frame.key, Prod.mk.injEq]
    exact ⟨True.intro, by omega, by omega⟩
  · by_cases h₂ : L + 1 ≤ f.s + f.j + 1
    · simp only [codeOf, dite_eq_right h₁, dite_eq_left h₂, frameOf, Frame.key, Prod.mk.injEq]
      exact ⟨True.intro, by omega, by omega⟩
    · cases h : f.c <;> simp [h] at hf
      · simp only [codeOf, dite_eq_right h₁, dite_eq_right h₂, h, Bool.false_eq_true, ↓reduceIte, frameOf]
        rw [dite_eq_left (by omega)]
        simp only [Frame.key, h, Prod.mk.injEq]
        exact ⟨True.intro, by omega, by omega⟩
      · simp only [codeOf, dite_eq_right h₁, dite_eq_right h₂, h, ↓reduceIte, frameOf]
        rw [dite_eq_right (by omega)]
        simp only [Frame.key, h, Prod.mk.injEq]
        exact ⟨True.intro, by omega, by omega⟩

private def wordOf (L : ℕ) (d : Code L) : Set.range (BinarySeq.factor digit (L + 1)) :=
  ⟨_, (frameOf L d).start, rfl⟩

private theorem wordOf_bijective (L : ℕ) : Function.Bijective (wordOf L) := by
  constructor
  · intro d e h
    have hk := key_eq_of_factor_eq (Nat.zero_lt_succ L) (congrArg Subtype.val h)
    simpa only [codeOf_frameOf] using codeOf_eq_of_key_eq hk
  · rintro ⟨_, n, rfl⟩
    obtain ⟨f, rfl⟩ := exists_frame n
    exact ⟨codeOf L f, Subtype.ext (factor_eq_of_key_eq (frameOf_codeOf_key L f))⟩

/-- All observed words, including the ones appearing precisely once, have triangular count. -/
theorem exactComplexity_proof : exactComplexity := by
  intro m
  cases m with
  | zero =>
    have hc : BinarySeq.complexity digit 0 = 1 := Nat.card_unique
    simp [hc]
  | succ L =>
    have he : BinarySeq.complexity digit (L + 1) = Fintype.card (Code L) := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (Equiv.ofBijective (wordOf L) (wordOf_bijective L))).symm
    rw [he]
    simp only [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_sigma, Fintype.card_fin]
    rw [show (∑ i : Fin L, i.val) = ∑ i ∈ Finset.range L, i from Fin.sum_univ_eq_sum_range (fun i ↦ i) L]
    have hh := Finset.sum_range_id_mul_two L
    cases L <;> simp_all
    nlinarith

/-- Seeing both switches fixes a complete internal run, hence the original starting index. -/
theorem start_eq_of_two_switches {L n m : ℕ}
    (h : BinarySeq.factor digit L n = BinarySeq.factor digit L m)
    (hw : ∃ i j k : Fin L, i < j ∧ j < k ∧ digit (n + i) ≠ digit (n + j) ∧
      digit (n + j) ≠ digit (n + k)) : n = m := by
  obtain ⟨f, rfl⟩ := exists_frame n
  obtain ⟨g, rfl⟩ := exists_frame m
  obtain ⟨i, j, k, hij, hjk, h₁, h₂⟩ := hw
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have ht : f.s + f.j + 1 < L := by
    by_contra! hn
    rw [f.read (by omega), f.read (by omega)] at h₁
    rw [f.read (by omega), f.read (by omega)] at h₂
    split_ifs at h₁ h₂ <;> omega
  have he := key_eq_of_factor_eq (by omega : 0 < L) h
  simp only [Frame.key, Prod.mk.injEq] at he
  obtain ⟨hc, hs, hj⟩ := he
  have se : f.s = g.s := by omega
  have je : f.j = g.j := by omega
  simp [Frame.start, hc, se, je]

/-- At positive lengths exactly twice the length many words occur arbitrarily late. -/
theorem card_recurrentFactors {L : ℕ} (hL : 0 < L) :
    Nat.card (BinarySeq.recurrentFactors digit L) = 2 * L := by
  classical
  apply le_antisymm
  · let word (p : Fin 2 × Fin L) (i : Fin L) : Fin 2 :=
      if i.val < p.2.val + 1 then p.1 else 1 - p.1
    have hs : BinarySeq.recurrentFactors digit L ⊆ Set.range word := by
      intro w hw
      obtain ⟨n, hn, he⟩ := Filter.frequently_atTop.1 hw (L * L)
      obtain ⟨c, b, hb⟩ := late_factor hn
      rw [← he]
      by_cases h : b.val = 0
      · refine ⟨⟨1 - c, ⟨L - 1, by omega⟩⟩, funext fun i ↦ ?_⟩
        have hi := i.isLt
        change word _ i = digit (n + i)
        rw [hb]
        change (if i.val < L - 1 + 1 then 1 - c else _) = if i.val < b.val then c else 1 - c
        split_ifs <;> first | rfl | omega
      · refine ⟨⟨c, ⟨b.val - 1, by have := b.isLt; omega⟩⟩, funext fun i ↦ ?_⟩
        change word _ i = digit (n + i)
        rw [hb]
        change (if i.val < b.val - 1 + 1 then c else 1 - c) = _
        rw [show b.val - 1 + 1 = b.val by omega]
    calc Nat.card (BinarySeq.recurrentFactors digit L) ≤ Nat.card (Set.range word) :=
           Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
         _ ≤ Nat.card (Fin 2 × Fin L) :=
           Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := word))
         _ = _ := by simp
  · apply BinarySeq.two_mul_le_card_recurrentFactors _ hL
    intro c l
    fin_cases c
    · exact ⟨l * (l + 1), fun i hi ↦ digit_zero_run hi.le⟩
    · exact ⟨l * l, fun i hi ↦ digit_one_run hi⟩

end RokickiConstant.IncreasingRun

#print axioms RokickiConstant.IncreasingRun.exactComplexity_proof

#print axioms RokickiConstant.IncreasingRun.card_recurrentFactors
#print axioms RokickiConstant.IncreasingRun.start_eq_of_two_switches
