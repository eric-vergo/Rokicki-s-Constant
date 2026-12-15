/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthMachine

/-! # Soundness of the finite tests for a pair of coupled divisions -/

namespace RokickiConstant.CrossBase.Eighth

variable {neg : Bool} {x : Nat → Letter} {d : Nat → State} {t : Nat → Bool}

private def block {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | i, n + 1 => f i :: block f (i + 1) n

private theorem length_block {α : Type} (f : Nat → α) (i n : Nat) :
    (block f i n).length = n := by
  induction n generalizing i <;> simp_all [block]

private theorem take_block {α : Type} (f : Nat → α) (i n m : Nat) (h : n ≤ m) :
    (block f i m).take n = block f i n := by
  induction n generalizing i m with
  | zero => simp [block]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [block, block, List.take_succ_cons, ih _ _ (by omega)]

private theorem map_block (i n : Nat) :
    (block x i n).map Letter.r = block (fun j ↦ (x j).r) i n := by
  induction n generalizing i <;> simp_all [block]

private theorem parity_succ (i : Nat) : parity (i + 1) = !parity i := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

private theorem grow_block (h : Machine neg x d t) (i n : Nat) :
    grow neg none (block x i n) (parity i)
      (d (2 * i)) (t (2 * (i + n))) =
      (t (2 * i), block x (2 * i) (2 * n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨e₁, e₂, e₃⟩ := h.even i
    obtain ⟨o₁, o₂, o₃⟩ := h.odd i
    rw [block, grow, Nat.mul_succ, block, block, show i + (n + 1) = i + 1 + n by omega]
    rw [← e₁, ← o₁, ← parity_succ, ih, ← o₂, ← e₂, ← e₃, ← o₃,
      show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

private theorem grow_extra (h : Machine neg x d t) (i n : Nat) :
    grow neg (some (flip neg (x (i + n)).r)) (block x i n) (parity i)
      (d (2 * i)) (t (2 * (i + n))) =
      (t (2 * i), block x (2 * i) (2 * n + 1)) := by
  induction n generalizing i with
  | zero =>
    change (_, [emit (d (2 * i)) false _ (t (2 * i))]) = (_, [x (2 * i)])
    rw [Nat.add_zero, ← (h.even i).2.2]
  | succ n ih =>
    obtain ⟨e₁, e₂, e₃⟩ := h.even i
    obtain ⟨o₁, o₂, o₃⟩ := h.odd i
    rw [block, grow, Nat.mul_succ, block, block, show i + (n + 1) = i + 1 + n by omega]
    rw [← e₁, ← o₁, ← parity_succ, ih, ← o₂, ← e₂, ← e₃, ← o₃,
      show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

private theorem project_block (h : Machine neg x d t) (i n : Nat) :
    project neg (block x i n) (d (2 * i)).k =
      block (fun j ↦ (x j).r) (2 * i) (2 * n + 1) := by
  induction n generalizing i with
  | zero =>
    change [decide ((d (2 * i)).k ≤ 0)] = [(x (2 * i)).r]
    rw [(h.even i).2.2]
    rfl
  | succ n ih =>
    obtain ⟨e₁, _, e₃⟩ := h.even i
    obtain ⟨o₁, _, o₃⟩ := h.odd i
    have ek := congrArg State.k e₁
    have ok := congrArg State.k o₁
    simp only [advance] at ek ok
    rw [block, project, Nat.mul_succ, block, block]
    rw [← ek, ← ok, ih, e₃, o₃, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
    rfl

private theorem bits_mem (b : Bool) : b ∈ bits := by cases b <;> decide

private theorem letters_mem (a : Letter) : a ∈ letters := by
  exact List.mem_flatMap.mpr ⟨a.r, bits_mem _, List.mem_flatMap.mpr
    ⟨a.q, bits_mem _, List.mem_map.mpr ⟨a.p, bits_mem _, rfl⟩⟩⟩

private theorem small_mem (k : Nat) (hk : k < 3) : k ∈ [0, 1, 2] := by simp; omega

private theorem states_mem (h : Machine neg x d t) (i : Nat) : d i ∈ states :=
  List.mem_flatMap.mpr ⟨(d i).k, small_mem _ (h.range i).1,
    List.mem_map.mpr ⟨(d i).h, small_mem _ (h.range i).2, rfl⟩⟩

private theorem beq_self (w : List Letter) : (w == w) = true := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    change ((a == a) && (l == l)) = true
    rw [ih]
    rcases a with ⟨_|_,_|_,_|_⟩ <;> rfl

private theorem exists_marker {r : Nat → Bool} {i n : Nat} (hi : i % 2 = 0)
    (h : occurs (block r i n) = true) : ∃ j, j % 2 = 0 ∧ marker (block r j 11) = true := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [block, occurs] at h
    | n + 2 =>
      rw [block, block, occurs, Bool.or_eq_true] at h
      rcases h with h | h
      · by_cases hn : 9 ≤ n
        · refine ⟨i, hi, ?_⟩
          rw [take_block _ _ _ _ hn] at h
          exact h
        · simp [marker, length_block] at h
          omega
      · exact ih n (by omega) (by omega) h

private theorem search_sound (h : Machine neg x d t) {depth n : Nat}
    (hs : search neg (d 0) depth (block x 0 n) = true) :
    ∃ j, j % 2 = 0 ∧ marker (block (fun i ↦ (x i).r) j 11) = true := by
  induction depth generalizing n with
  | zero =>
    rw [search, map_block] at hs
    exact exists_marker (by decide : 0 % 2 = 0) hs
  | succ depth ih =>
    rw [search, Bool.or_eq_true, map_block] at hs
    rcases hs with hs | hs
    · exact exists_marker (by decide : 0 % 2 = 0) hs
    · have hz := List.all_eq_true.mp hs _ (bits_mem (t (2 * n)))
      have he := grow_block h 0 n
      simp only [Nat.zero_add, Nat.mul_zero, show parity 0 = false by rfl] at he
      simp only [he, length_block, take_block x 0 n (2 * n) (by omega), beq_self,
        Bool.not_true, Bool.false_or] at hz
      exact ih hz

private theorem no_window (h : Machine neg x d t) (hw : windows neg = true) (m : Nat) :
    marker (block (fun i ↦ (x i).r) (8 * m) 11) = false := by
  let i := 2 * m
  have h₀ : (x i).r = true → (x (i + 1)).r = true := by
    dsimp only [i]
    obtain ⟨he, _, ha⟩ := h.even m
    rw [ha, (h.odd m).2.2, he]
    simp [emit, advance, step]
    intro h₀
    cases flip neg (x m).q <;> simp [h₀]
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp hw _ (letters_mem (x i)))
    _ (letters_mem (x (i + 1)))
  rw [Bool.or_eq_true] at h₁
  rcases h₁ with h₁ | h₁
  · simp at h₁
    rw [h₀ h₁.1] at h₁
    exact (Bool.false_ne_true h₁.2.symm).elim
  have h₂ := List.all_eq_true.mp h₁ _ (bits_mem (flip neg (x (i + 2)).r))
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h₂ _ (states_mem h (2 * i)))
    _ (bits_mem (t (2 * (i + 2))))
  have hg := grow_extra h i 2
  rw [show parity i = false by simp [parity, i]] at hg
  change grow neg (some (flip neg (x (i + 2)).r)) [x i, x (i + 1)] false (d (2 * i)) _ =
    (_, block x (2 * i) 5) at hg
  have hk := List.all_eq_true.mp hh _ (small_mem _ (h.range (2 * (2 * i))).1)
  simp [hg, project_block h] at hk
  rw [show 8 * m = 2 * (2 * i) by dsimp [i]; omega]
  exact hk

private theorem shift_block {r : Nat → Bool} {L : Nat} (hp : ∀ i, r (i + 2 * L) = r i)
    (i n : Nat) : block r (i + 2 * L) n = block r i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [block, block, hp, show i + 2 * L + 1 = i + 1 + 2 * L by omega, ih]

/-- The finite origin and window tests forbid any period twice an odd number.
The added shift is chosen among zero, one, two or three periods. -/
theorem Machine.no_period (h : Machine neg x d t) {L : Nat}
    (hs : starts neg = true) (hw : windows neg = true)
    (hL : L % 2 = 1) (hp : ∀ i, (x (i + 2 * L)).r = (x i).r) : False := by
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hs _ (states_mem h 0)) _ (letters_mem (x 0))
  obtain ⟨i, hi, hx⟩ := search_sound h (n := 1) ha
  let r := fun j ↦ (x j).r
  have hb {j : Nat} (hj : j % 8 = 0) (hm : marker (block r j 11) = true) : False := by
    have hn := no_window h hw (j / 8)
    rw [show 8 * (j / 8) = j by omega] at hn
    exact Bool.false_ne_true (hn.symm.trans hm)
  have step' (j : Nat) : marker (block r (j + 2 * L) 11) = marker (block r j 11) :=
    congrArg marker (shift_block (r := r) hp j 11)
  have h₁ := (step' i).trans hx
  have h₂ := (step' _).trans h₁
  have h₃ := (step' _).trans h₂
  have hcases : i % 8 = 0 ∨ (i + 2 * L) % 8 = 0 ∨ (i + 2 * L + 2 * L) % 8 = 0 ∨
      (i + 2 * L + 2 * L + 2 * L) % 8 = 0 := by
    rcases (show L % 4 = 1 ∨ L % 4 = 3 by omega) with h' | h' <;>
      rcases (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 4 ∨ i % 8 = 6 by omega) with
        h'' | h'' | h'' | h'' <;>
      omega
  rcases hcases with h' | h' | h' | h'
  · exact hb h' hx
  · exact hb h' h₁
  · exact hb h' h₂
  · exact hb h' h₃

end RokickiConstant.CrossBase.Eighth

#print axioms RokickiConstant.CrossBase.Eighth.Machine.no_period
