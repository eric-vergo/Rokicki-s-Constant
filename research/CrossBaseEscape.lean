/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeRunTargets

/-! # Exact preservation of imbalance across a full orbit of three branches -/

open Finset

namespace RokickiConstant.CrossBase.Escape

private theorem sum_three (f : ℕ → ℤ) (P : ℕ) :
    (∑ i ∈ range (3 * P), f i) =
      ∑ i ∈ range P, (f i + f (i + P) + f (i + P + P)) := by
  rw [show 3 * P = P + P + P by omega, sum_range_add, sum_range_add]
  simp only [sum_add_distrib, show ∀ j, P + j = j + P from Nat.add_comm P,
    show ∀ j, P + P + j = j + P + P by intro; omega]

private theorem sum_pairs (f : ℕ → ℤ) (P : ℕ) :
    (∑ i ∈ range (2 * P), f i) = ∑ i ∈ range P, (f (2 * i) + f (2 * i + 1)) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

private theorem rotate {P : ℕ} {δ B K L u : ℕ → ℤ} (hi : Input P δ B)
    (hd : Division δ B K L u) (i : ℕ) :
    let E := ∑ j ∈ range P, δ j
    3 ∣ K (i + P) - K i - E ∧ 3 ∣ L (i + P) - L i - 2 * E := by
  have hstep (n : ℕ) : 3 ∣ K (n + 1) + B (n + 1) - (K n + B n + δ n) := by
    have := hd.even_step n
    have := hd.odd_step n
    omega
  have hK : 3 ∣ K (i + P) - K i - ∑ j ∈ range P, δ j := by
    induction i with
    | zero =>
      have h (n : ℕ) : 3 ∣ K n + B n - (K 0 + B 0) - ∑ j ∈ range n, δ j := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ]
          have := hstep n
          omega
      have hp := hi.borrow_period 0
      have hh := h P
      rw [zero_add] at hp ⊢
      omega
    | succ i ih =>
      have h := hstep i
      have h' := hstep (i + P)
      rw [hi.delta_period, hi.borrow_period, show i + P + 1 = i + 1 + P by omega,
        hi.borrow_period] at h'
      omega
  refine ⟨hK, ?_⟩
  have h := hd.even_step i
  have h' := hd.even_step (i + P)
  rw [hi.borrow_period] at h'
  omega

private theorem three_values {a b c d : ℤ} (ha : a ∈ Set.Icc (0 : ℤ) 2)
    (hb : b ∈ Set.Icc (0 : ℤ) 2) (hc : c ∈ Set.Icc (0 : ℤ) 2)
    (hd : ¬ 3 ∣ d) (h : 3 ∣ b - a - d) (h' : 3 ∣ c - b - d) :
    a + b + c = 3 ∧ ∀ e : ℤ, (e = 0 ∨ e = 1) →
      ((if a < 1 + e then 1 else 0) + (if b < 1 + e then 1 else 0) +
        (if c < 1 + e then 1 else 0) : ℤ) = 1 + e := by
  simp only [Set.mem_Icc] at ha hb hc
  have hab : a ≠ b := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  have hac : a ≠ c := by
    rintro rfl
    have hsum := dvd_add h h'
    rw [show b - a - d + (a - b - d) = -(2 * d) by ring] at hsum
    omega
  clear h h' hd
  constructor
  · omega
  intro e he
  split_ifs <;> omega

private theorem triple_sum {P : ℕ} {f : ℕ → ℤ} {d : ℤ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℤ) 2) (hd : ¬ 3 ∣ d)
    (hs : ∀ i, 3 ∣ f (i + P) - f i - d) :
    (∑ i ∈ range (3 * P), f i) = 3 * P ∧
      ∀ e : ℤ, (e = 0 ∨ e = 1) →
        (∑ i ∈ range (3 * P), (if f i < 1 + e then 1 else 0 : ℤ)) = (1 + e) * P := by
  have ht (i : ℕ) := three_values (hf i) (hf (i + P)) (hf (i + P + P)) hd (hs i) (hs (i + P))
  constructor
  · rw [sum_three]
    simp [fun i ↦ (ht i).1, mul_comm]
  · intro e he
    rw [sum_three]
    simp [fun i ↦ (ht i).2 e he, mul_comm]

private theorem periodic_of_rotate {P : ℕ} {f : ℕ → ℤ} {d : ℤ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℤ) 2) (hs : ∀ i, 3 ∣ f (i + P) - f i - d) :
    Function.Periodic f (3 * P) := by
  intro i
  have h := hs i
  have h' := hs (i + P)
  have h'' := hs (i + P + P)
  rw [show i + 3 * P = i + P + P + P by omega]
  have ha := hf i
  have hb := hf (i + P + P + P)
  simp only [Set.mem_Icc] at ha hb
  omega

private theorem sum_shift {f : ℕ → ℤ} {P : ℕ} (hf : Function.Periodic f P) :
    (∑ i ∈ range P, f (i + 1)) = ∑ i ∈ range P, f i := by
  have h := sum_range_succ' f P
  rw [sum_range_succ, show f P = f 0 by simpa using hf 0] at h
  omega

private theorem sum_repeat {f : ℕ → ℤ} {P : ℕ} (hf : Function.Periodic f P) :
    (∑ i ∈ range (3 * P), f i) = 3 * ∑ i ∈ range P, f i := by
  rw [sum_three]
  simp only [hf _, sum_add_distrib]
  ring

/-- Across the three rotations, signed imbalance plus the borrow correction gives the
expanded period, and either alternating phase gives exactly half negative tails. -/
theorem escapeCounts_proof : escapeCounts := by
  intro P δ B K L u hi hd
  have hK (i : ℕ) := (rotate hi hd i).1
  have hL (i : ℕ) := (rotate hi hd i).2
  have hE := hi.escape
  have hE' : ¬ 3 ∣ 2 * (∑ i ∈ range P, δ i) := by omega
  obtain ⟨hsK, htK⟩ := triple_sum hd.even_bound hE hK
  obtain ⟨hsL, htL⟩ := triple_sum hd.odd_bound hE' hL
  have hpK := periodic_of_rotate hd.even_bound hK
  have hpL := periodic_of_rotate hd.odd_bound hL
  have hpB : Function.Periodic B (3 * P) := by simpa using hi.borrow_period.nat_mul 3
  have hpδ : Function.Periodic δ (3 * P) := by simpa using hi.delta_period.nat_mul 3
  refine ⟨?_, ?_, ?_⟩
  · intro n
    let i := n / 2
    have h₁ := hd.even_step i
    have h₂ := hd.odd_step i
    have h₃ := hd.even_step (i + 3 * P)
    have h₄ := hd.odd_step (i + 3 * P)
    rw [hpK, hpB, hpL] at h₃
    rw [hpL, hpδ, hpB, show i + 3 * P + 1 = i + 1 + 3 * P by omega, hpB, hpK] at h₄
    rcases (show n = 2 * i ∨ n = 2 * i + 1 by dsimp [i]; omega) with h | h
    · rw [h, show 2 * i + 6 * P = 2 * (i + 3 * P) by omega]
      omega
    · rw [h, show 2 * i + 1 + 6 * P = 2 * (i + 3 * P) + 1 by omega]
      omega
  · have hpair (i : ℕ) :
        3 * (u (2 * i) + u (2 * i + 1)) =
          K i + L i + δ i + 2 * B i + (B i - B (i + 1)) + (K i - K (i + 1)) := by
      linarith [hd.even_step i, hd.odd_step i]
    have ht := sum_congr (s₁ := range (3 * P)) rfl (fun i _ ↦ hpair i)
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_shift hpK,
      sum_shift hpB, hsK, hsL, sum_repeat hi.borrow_period, sum_repeat hi.delta_period] at ht
    rw [show 6 * P = 2 * (3 * P) by omega, sum_pairs, sum_add_distrib]
    linarith
  · intro e he
    rw [sum_add_distrib, htK e he, show 2 - e = 1 + (1 - e) by omega,
      htL (1 - e) (by omega)]
    ring

private theorem branch_exists {P : ℕ} {δ B K L u : ℕ → ℤ} (hi : Input P δ B)
    (hd : Division δ B K L u) (n : ℕ) {k : ℤ} (hk : k ∈ Set.Icc (0 : ℤ) 2) :
    ∃ j < 3, K (n + j * P) = k := by
  have ha := hd.even_bound n
  have hb := hd.even_bound (n + P)
  have hc := hd.even_bound (n + P + P)
  have h₁ := (rotate hi hd n).1
  have h₂ := (rotate hi hd (n + P)).1
  have hs := (three_values ha hb hc hi.escape h₁ h₂).1
  have he := hi.escape
  have hab : K n ≠ K (n + P) := by intro heq; rw [heq] at h₁; omega
  have hbc : K (n + P) ≠ K (n + P + P) := by intro heq; rw [heq] at h₂; omega
  simp only [Set.mem_Icc] at ha hb hc hk
  have hor : K n = k ∨ K (n + P) = k ∨ K (n + P + P) = k := by
    clear h₁ h₂ he
    omega
  rcases hor with h | h | h
  · exact ⟨0, by decide, by simpa using h⟩
  · exact ⟨1, by decide, by simpa using h⟩
  · exact ⟨2, by decide, by rwa [show n + 2 * P = n + P + P by omega]⟩

private theorem matched_step {δ B K L u : ℕ → ℤ} (hd : Division δ B K L u)
    {n : ℕ} {b x y : ℤ} (hb : b = 0 ∨ b = 1)
    (hxy : x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 ∨ x = b ∧ y = b)
    (hδ : δ n = 0) (h₀ : B n = b) (h₁ : B (n + 1) = b)
    (hk : K n = 2 * x + y - b) :
    K (n + 1) = 2 * x + y - b ∧ u (2 * n) = x ∧ u (2 * n + 1) = y := by
  have hK := hd.even_bound (n + 1)
  have hL := hd.odd_bound n
  have h := hd.even_step n
  have h' := hd.odd_step n
  simp only [Set.mem_Icc] at hK hL
  omega

/-- Equal input digits with constant borrow give three repeated pairs,
one constant and the other two alternating in opposite phases. -/
theorem escapeRunTransport_proof : escapeRunTransport := by
  intro P δ B K L u hi hd n m b hb hδ hB x y hxy
  obtain ⟨j, hj, hk⟩ := branch_exists hi hd n (k := 2 * x + y - b)
    (by simp only [Set.mem_Icc]; omega)
  refine ⟨j, hj, ?_⟩
  have step (i : ℕ) (hi' : i < m) (h : K (n + j * P + i) = 2 * x + y - b) :
      K (n + j * P + i + 1) = 2 * x + y - b ∧
      u (2 * (n + j * P + i)) = x ∧ u (2 * (n + j * P + i) + 1) = y := by
    apply matched_step hd hb hxy _ _ _ h
    · rw [Nat.add_right_comm, show δ (n + i + j * P) = δ (n + i) by
        simpa using (hi.delta_period.nat_mul j) (n + i)]
      exact hδ i hi'
    · rw [Nat.add_right_comm, show B (n + i + j * P) = B (n + i) by
        simpa using (hi.borrow_period.nat_mul j) (n + i)]
      exact hB i hi'.le
    · rw [show n + j * P + i + 1 = n + (i + 1) + j * P by omega,
        show B (n + (i + 1) + j * P) = B (n + (i + 1)) by
          simpa using (hi.borrow_period.nat_mul j) (n + (i + 1))]
      exact hB (i + 1) hi'
  have hK (i : ℕ) (hi' : i ≤ m) : K (n + j * P + i) = 2 * x + y - b := by
    induction i with
    | zero => simpa using hk
    | succ i ih => exact (step i hi' (ih (by omega))).1
  exact fun i hi' ↦ (step i hi' (hK i hi'.le)).2

end RokickiConstant.CrossBase.Escape

#print axioms RokickiConstant.CrossBase.Escape.escapeCounts_proof
#print axioms RokickiConstant.CrossBase.Escape.escapeRunTransport_proof
