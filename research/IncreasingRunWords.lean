/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.FactorComplexity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-! # Binary words in Lau's increasing-run example -/

namespace RokickiConstant.IncreasingRun

/-- Between consecutive squares the first `j` digits are ones and the next `j+1`
are zeros. Starting at zero this gives 0,1,00,11,000,111,… . -/
def digit (n : ℕ) : Fin 2 :=
  if n < n.sqrt * (n.sqrt + 1) then 1 else 0

/-- Exact full factor complexity, including words that occur only once. -/
def exactComplexity : Prop :=
  ∀ m, 2 * BinarySeq.complexity digit m = 2 + m * (m + 1)

/-- The two digits agree with the zero and one runs indexed by their lengths. -/
theorem digit_one_run {j i : ℕ} (hi : i < j) : digit (j * j + i) = 1 := by
  have hs : (j*j+i).sqrt = j := (Nat.eq_sqrt.mpr ⟨by omega, by nlinarith⟩).symm
  simp [digit, hs, Nat.mul_add, hi]

theorem digit_zero_run {j i : ℕ} (hi : i ≤ j) : digit (j * (j + 1) + i) = 0 := by
  have hs : (j*(j+1)+i).sqrt = j := (Nat.eq_sqrt.mpr ⟨by nlinarith, by nlinarith⟩).symm
  simp [digit, hs]

/-- A block starting beyond the first square of side `L` crosses at most one boundary. -/
theorem late_factor {L n : ℕ} (hn : L * L ≤ n) :
    ∃ (c : Fin 2) (b : Fin (L + 1)), ∀ t : Fin L,
      digit (n + t) = if t.val < b.val then c else 1 - c := by
  let j := n.sqrt
  have hj : L ≤ j := Nat.le_sqrt.mpr hn
  have hlow : j * j ≤ n := Nat.sqrt_le n
  have hhigh : n < (j + 1) * (j + 1) := Nat.lt_succ_sqrt n
  by_cases h : n < j * (j + 1)
  · refine ⟨1, ⟨min L (j * (j + 1) - n), by omega⟩, fun t ↦ ?_⟩
    have ht := t.isLt
    have hs : (n + t).sqrt = j := (Nat.eq_sqrt.mpr ⟨by omega, by nlinarith⟩).symm
    simp only [digit, hs, lt_min_iff, ht, true_and]
    split <;> split <;> first | rfl | omega
  · refine ⟨0, ⟨min L ((j + 1) * (j + 1) - n), by omega⟩, fun t ↦ ?_⟩
    have ht := t.isLt
    simp only [lt_min_iff, ht, true_and]
    split_ifs with hc
    · have hs : (n + t).sqrt = j := (Nat.eq_sqrt.mpr ⟨by omega, by omega⟩).symm
      simp [digit, hs, show ¬ n + t.val < j * (j + 1) by omega]
    · have hs : (n + t).sqrt = j + 1 :=
        (Nat.eq_sqrt.mpr ⟨by omega, by nlinarith⟩).symm
      simp [digit, hs, show n + t.val < (j + 1) * (j + 1 + 1) by nlinarith]

/-- The early starts and the two possible orientations of a late word give a quadratic bound. -/
theorem complexity_le (L : ℕ) : BinarySeq.complexity digit L ≤ L * L + 2 * (L + 1) := by
  classical
  let f : Fin (L * L) ⊕ (Fin 2 × Fin (L + 1)) → (Fin L → Fin 2) :=
    Sum.elim (fun n ↦ BinarySeq.factor digit L n)
      (fun p t ↦ if t.val < p.2.val then p.1 else 1 - p.1)
  have hs : Set.range (BinarySeq.factor digit L) ⊆ Set.range f := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < L * L
    · exact ⟨.inl ⟨n, hn⟩, rfl⟩
    · obtain ⟨c, b, hb⟩ := late_factor (Nat.le_of_not_gt hn)
      exact ⟨.inr (c,b), (funext hb).symm⟩
  calc BinarySeq.complexity digit L ≤ Nat.card (Set.range f) := Nat.card_le_card_of_injective
         (Set.inclusion hs) (Set.inclusion_injective hs)
       _ ≤ Nat.card (Fin (L * L) ⊕ (Fin 2 × Fin (L + 1))) :=
         Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))
       _ = _ := by simp

private def position (N a b : ℕ) : ℕ :=
  let j := 4 * N + a
  j * j + (j - (b + 1))

private theorem digit_position {N : ℕ} (a b : Fin N) {u : ℕ} (hu : u < 8 * N) :
    digit (position N a b + u) =
      if u < b.val + 1 then 1 else if u < b.val + 1 + (4 * N + a.val + 1) then 0 else 1 := by
  let j := 4 * N + a.val
  let i := b.val + 1
  have hi : i ≤ j := by have := b.isLt; dsimp [i, j]; omega
  change digit (j * j + (j - i) + u) = if u < i then 1 else if u < i + (j + 1) then 0 else 1
  split_ifs with h h'
  · rw [Nat.add_assoc]
    exact digit_one_run (by omega)
  · rw [show j * j + (j - i) + u = j * (j + 1) + (u - i) by rw [show j * (j + 1) = j * j + j by simp [Nat.mul_add]]; omega]
    exact digit_zero_run (by omega)
  · rw [show j * j + (j - i) + u = (j + 1) * (j + 1) + (u - i - (j + 1)) by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega]
    apply digit_one_run
    dsimp [j,i] at *
    omega

/-- Two visible switches encode independently chosen initial and middle run lengths. -/
theorem sq_le_complexity {N L : ℕ} (h : 8 * N ≤ L) :
    N * N ≤ BinarySeq.complexity digit L := by
  let f (p : Fin N × Fin N) : Set.range (BinarySeq.factor digit L) :=
    ⟨_, position N p.1 p.2, rfl⟩
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have eq (u : ℕ) (hu : u < 8 * N) := congrFun (congrArg Subtype.val he) (⟨u, by omega⟩ : Fin L)
    have heq (u : ℕ) (hu : u < 8 * N) :
        (if u < b.val + 1 then (1 : Fin 2) else if u < b.val + 1 + (4*N+a.val+1) then 0 else 1) =
        (if u < d.val + 1 then 1 else if u < d.val + 1 + (4*N+c.val+1) then 0 else 1) := by
      simpa only [← digit_position a b hu, ← digit_position c d hu] using (show digit (position N a b + u) = digit (position N c d + u) from eq u hu)
    have hb := b.isLt
    have hd := d.isLt
    have ha := a.isLt
    have hc := c.isLt
    have bd : b = d := by
      by_contra hne
      have hne' : b.val ≠ d.val := fun e ↦ hne (Fin.ext e)
      have e := heq (min b.val d.val + 1) (by omega)
      split_ifs at e <;> omega
    subst d
    have ac : a = c := by
      by_contra hne
      have hne' : a.val ≠ c.val := fun e ↦ hne (Fin.ext e)
      have e := heq (b.val + 1 + (4*N + min a.val c.val + 1)) (by omega)
      split_ifs at e <;> omega
    subst c
    rfl
  simpa [BinarySeq.complexity] using Nat.card_le_card_of_injective f hf

/-- The example has uniformly bounded doubling ratios for all lengths, including zero. -/
theorem complexity_double_le (L : ℕ) :
    BinarySeq.complexity digit (2 * L) ≤ 1000 * BinarySeq.complexity digit L := by
  have hu := complexity_le (2 * L)
  by_cases h : L < 8
  · have hpos : 1 ≤ BinarySeq.complexity digit L :=
      Nat.card_pos (α := Set.range (BinarySeq.factor digit L))
    have hs := Nat.mul_self_le_mul_self (show L ≤ 7 by omega)
    nlinarith
  · let N := L / 8
    have hn : 0 < N := by dsimp [N]; omega
    have hl : L ≤ 15 * N := by dsimp [N] at *; omega
    have hs := Nat.mul_self_le_mul_self hl
    have hlow := sq_le_complexity (N := N) (L := L) (by dsimp [N]; omega)
    nlinarith [Nat.mul_le_mul_left N (show 1 ≤ N by omega)]

end RokickiConstant.IncreasingRun

#print axioms RokickiConstant.IncreasingRun.complexity_double_le
