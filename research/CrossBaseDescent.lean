/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseDescentTargets
import research.CrossBaseQuarterPeriod

/-! # Descent of any two paths of predecessors on the same phase -/

namespace RokickiConstant.CrossBase.CoprimeGrid

/-- An infinite path of predecessors, indexed from its target. -/
structure Path (P : ℕ) (s : ℤ) (c : ℝ) (x : ℕ → ℕ → ℕ) : Prop where
  digit : ∀ i j, x i j ≤ 1
  period : ∀ i, Function.Periodic (x i) P
  grid : ∀ i, GridAt P (binaryTail (x i) 0)
  unit : ∀ i, binaryTail (x i) 0 ∈ Set.Ico 0 1
  interior : ∀ i, binaryTail (x (i + 1)) 0 ∈ Set.Ioo 0 1
  edge : ∀ i, IntCongr (3 * binaryTail (x i) 0) (c + s * expansionTail 4 (x (i + 1)) 0)

variable {d : ℕ → ℕ} {D P : ℕ} {s : ℤ} {c : ℝ} {x y : ℕ → ℕ → ℕ}

theorem path_of_predecessors (hz : 0 ∈ State d D P)
    (hp : ∀ a ∈ State d D P, ∃ u ∈ State d D P, u ∈ Set.Ioo 0 1 ∧ Edge 4 P 3 s c u a) :
    ∃ x, Path P s c x ∧ ∀ j, x 0 j = 0 := by
  let S := {a : ℝ // a ∈ State d D P}
  have hnext (a : S) : ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Function.Periodic w P ∧
      binaryTail w 0 ∈ State d D P ∧ binaryTail w 0 ∈ Set.Ioo 0 1 ∧
      IntCongr (3 * a.val) (c + s * expansionTail 4 w 0) := by
    obtain ⟨_, ha, hi, w, hw, pw, rfl, he⟩ := hp _ a.property
    exact ⟨w, hw, pw, ha, hi, by simpa using he⟩
  choose w h using hnext
  let f : S → S := fun a ↦ ⟨_, (h a).2.2.1⟩
  let a : ℕ → S := Nat.rec (motive := fun _ ↦ S) ⟨0, hz⟩ fun _ z ↦ f z
  let v : ℕ → ℕ → ℕ := fun i ↦ Nat.casesOn i (fun _ ↦ 0) fun j ↦ w (a j)
  have hv (i : ℕ) : binaryTail (v i) 0 = (a i).val := by
    cases i with
    | zero =>
      change binaryTail (fun _ ↦ 0) 0 = 0
      simp [binaryTail]
    | succ i => rfl
  refine ⟨v, ⟨?_, ?_, ?_, ?_, fun i ↦ (h (a i)).2.2.2.1, ?_⟩, fun _ ↦ rfl⟩
  · rintro (_ | i)
    · exact fun _ ↦ Nat.zero_le _
    · exact (h (a i)).1
  · rintro (_ | i)
    · exact fun _ ↦ rfl
    · exact (h (a i)).2.1
  · intro i
    rw [hv]
    exact (a i).property.2.1
  · intro i
    rw [hv]
    exact (a i).property.1
  · intro i
    rw [hv]
    exact (h (a i)).2.2.2.2

/-- Any two paths on the same phase agree on progressively finer signed
digit constraints, regardless of their initial targets. -/
theorem Path.compress_pair (h : Path P s c x) (g : Path P s c y) (hs : s = 1 ∨ s = -1)
    (i L : ℕ) (hP : P = 2 ^ i * L) :
    Function.Periodic (fun j ↦ (x i j : ℤ) - y i j) L ∧
      GridAt L (binaryTail (x i) 0 - binaryTail (y i) 0) := by
  induction i generalizing L with
  | zero =>
    simp only [pow_zero, one_mul] at hP
    subst L
    obtain ⟨a, ha⟩ := h.grid 0
    obtain ⟨b, hb⟩ := g.grid 0
    refine ⟨fun j ↦ by dsimp only; rw [h.period, g.period], a - b, ?_⟩
    rw [mul_sub, ha, hb, Int.cast_sub]
  | succ i ih =>
    have hP' : P = 2 ^ i * (2 * L) := by rw [hP, pow_succ, mul_assoc]
    obtain ⟨a, ha⟩ := transfer hs (ih _ hP').2 (h.edge i) (g.edge i)
    rw [pow_mul] at ha
    norm_num at ha
    exact signedDifferencePeriod (h.digit _) (g.digit _) ha

/-- On reaching an odd period, every pair of paths coalesces. -/
theorem Path.merge (h : Path P s c x) (g : Path P s c y) (hs : s = 1 ∨ s = -1)
    (i L : ℕ) (hP : P = 2 ^ i * L) (hL : Odd L) :
    binaryTail (x i) 0 = binaryTail (y i) 0 := by
  have hg := (h.compress_pair g hs i L hP).2
  have he := sparse_difference_zero (h.digit _) (g.digit _) hL
    (transfer hs hg (h.edge i) (g.edge i))
  obtain ⟨a, ha⟩ := h.edge i
  obtain ⟨b, hb⟩ := g.edge i
  rw [he] at ha
  exact sub_eq_zero.mp (grid_eq_zero hL hg
    (by constructor <;> linarith [(h.unit i).1, (h.unit i).2, (g.unit i).1, (g.unit i).2])
    (n := a - b) (by push_cast; linarith))

/-- Any path at a positive period supplies a constant path at that phase. -/
theorem Path.fixed (h : Path P s c x) (hs : s = 1 ∨ s = -1) (hP : 0 < P) :
    ∃ v, Path P s c (fun _ ↦ v) := by
  obtain ⟨k, L, hL, he⟩ := Nat.exists_eq_two_pow_mul_odd hP.ne'
  have g : Path P s c (fun i ↦ x (i + 1)) :=
    ⟨fun i ↦ h.digit _, fun i ↦ h.period _, fun i ↦ h.grid _, fun i ↦ h.unit _,
      fun i ↦ h.interior _, fun i ↦ h.edge _⟩
  have hm : binaryTail (x k) 0 = binaryTail (x (k + 1)) 0 := h.merge g hs k L he hL
  exact ⟨x (k + 1), fun _ ↦ h.digit _, fun _ ↦ h.period _, fun _ ↦ h.grid _,
    fun _ ↦ h.unit _, fun _ ↦ h.interior _, fun _ ↦ by rw [← hm]; exact h.edge k⟩

set_option maxHeartbeats 400000 in
-- Specializing the signed grid and the two paths involves both real tail readings.
/-- An arbitrary grid relation supplies an entire path measured against
one fixed reading. Reaching that reading at the first step forces fifteenths. -/
theorem fixedDescent_proof : fixedDescent := by
  intro d P t s r hP hs hd h₀ h₁ hgrid hrel
  have hgrid' : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * P) - 1) * r = A := by
    rw [pow_mul]
    norm_num
    exact hgrid
  obtain ⟨D, hD, hdvd, c, hg, hc⟩ := fixed_phase (by omega : 0 < 2 * P) hgrid'
  have hz : 0 ∈ State d D P := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  obtain ⟨x, h, hx⟩ := path_of_predecessors hz (s := s) (c := c) (by
    intro a ha
    obtain ⟨a', ha', hi', he'⟩ := predecessor_in_grid hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
      (by decide : 2 ≤ 2) (by decide : 0 < 3) hP ((dvd_mul_left _ _).trans hdvd) hs
      (by norm_num; exact hrel) hg hc ha
    exact ⟨a', ha', hi', he'⟩)
  obtain ⟨v, g⟩ := h.fixed hs hP
  refine ⟨v, x, g.digit 0, g.period 0, g.interior 0, hx, ?_,
    fun i L hL ↦ (g.compress_pair h hs i L hL).1, h.merge g hs, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := g.edge 0
    obtain ⟨b, hb⟩ := h.edge i
    exact ⟨h.digit (i + 1), h.period (i + 1), h.interior i, a - b, by push_cast; linarith⟩
  · intro he
    have hy := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
      hP (h.digit 1) (g.digit 0) (h.period 1) (h.interior 0) he
    obtain ⟨a, ha⟩ := h.edge 0
    obtain ⟨b, hb⟩ := g.edge 0
    have hzero : binaryTail (x 0) 0 = 0 := by simp [binaryTail, hx]
    change expansionTail 4 (x 1) 0 = expansionTail 4 v 0 at hy
    rw [hzero, hy] at ha
    obtain ⟨z, hz'⟩ := (alternating_of_third (g.digit 0) (g.interior 0)
      (n := b - a) (by push_cast; linarith)).2
    refine lift_fifteenths hgrid' hdvd hc (a := -15 * a - s * z) ?_
    push_cast
    linear_combination -15 * ha - (s : ℝ) * hz'

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.Path.merge
#print axioms RokickiConstant.CrossBase.CoprimeGrid.Path.fixed
#print axioms RokickiConstant.CrossBase.CoprimeGrid.fixedDescent_proof
