/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionDerivative

/-! # Algebraic independence from rapidly convergent dyadic truncations -/

open Filter Topology MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {ι : Type*} {x : ι → ℝ} {y : ℕ → ι → ℝ} {e : ℕ → ℕ}

theorem clear_grid (h : fastGrid x y e) (P : MvPolynomial ι ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∃ D : ℕ, ∀ n, ∃ z : ℤ,
      (b : ℝ) * 2 ^ (D * e n) * aeval (y n) P = z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_pos, 0, fun n ↦ ⟨a.num, ?_⟩⟩
    simp only [aeval_C, zero_mul, pow_zero, mul_one]
    change (a.den : ℝ) * (a : ℝ) = a.num
    rw [Rat.cast_def]
    have hp : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    field_simp
  | add p q hp hq =>
    obtain ⟨b, hb, D, hp⟩ := hp
    obtain ⟨c, hc, E, hq⟩ := hq
    refine ⟨b * c, by positivity, D + E, fun n ↦ ?_⟩
    obtain ⟨u, hu⟩ := hp n
    obtain ⟨v, hv⟩ := hq n
    refine ⟨u * c * 2 ^ (E * e n) + v * b * 2 ^ (D * e n), ?_⟩
    rw [map_add, add_mul, pow_add]
    push_cast
    rw [← hu, ← hv]
    ring
  | mul_X p i hp =>
    obtain ⟨b, hb, D, hp⟩ := hp
    refine ⟨b, hb, D + 1, fun n ↦ ?_⟩
    obtain ⟨u, hu⟩ := hp n
    obtain ⟨v, hv⟩ := h.1 n i
    refine ⟨u * v, ?_⟩
    rw [map_mul, aeval_X, add_mul, one_mul, pow_add, Int.cast_mul, ← hu, ← hv]
    ring

theorem fastGrid.limit (h : fastGrid x y e) (i : ι) :
    Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)) := by
  simpa using (h.2 i 0).add_const (x i)

theorem fast_eval (h : ∀ i (D : ℕ),
    Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * (y n i - x i)) atTop (𝓝 0))
    (D : ℕ) (P : MvPolynomial ι ℚ) :
    Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * (aeval (y n) P - aeval x P)) atTop (𝓝 0) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have ht := hp.add hq
    rw [add_zero] at ht
    exact ht.congr fun n ↦ by simp only [map_add]; ring
  | mul_X p i hp =>
    have hl : Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)) := by
      simpa using (h i 0).add_const (x i)
    have ht := (hp.mul hl).add ((h i D).mul_const (aeval x p))
    rw [zero_mul, zero_mul, add_zero] at ht
    exact ht.congr fun n ↦ by simp only [map_mul, aeval_X]; ring

theorem fastGrid.vanish (h : fastGrid x y e) (P : MvPolynomial ι ℚ) (hP : aeval x P = 0) :
    ∀ᶠ n in atTop, aeval (y n) P = 0 := by
  obtain ⟨b, hb, D, hd⟩ := clear_grid h P
  have ht := ((fast_eval h.2 D P).const_mul (b : ℝ)).abs
  rw [mul_zero, abs_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  obtain ⟨z, hz⟩ := hd n
  rw [hP, sub_zero, ← mul_assoc, hz] at hn
  have he : z = 0 := by
    by_contra hne
    exact hn.not_ge (by exact_mod_cast Int.one_le_abs hne)
  rw [he, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem independentGridLaw_proof : independentGridLaw := by
  intro ι x y e h hs
  apply algebraicIndependent_of_finite_type
  intro S hS
  have hg : fastGrid (fun i : S ↦ x i) (fun n (i : S) ↦ y n i) e :=
    ⟨fun n i ↦ h.1 n i, fun i ↦ h.2 i⟩
  refine independent_of_vanishing hg.limit (fun i ↦ ?_) hg.vanish
  exact (hs S hS i i.property).mono fun n hn ↦ ⟨hn.1, fun j hj ↦
    hn.2 j j.property (fun he ↦ hj (Subtype.ext he))⟩

end RokickiConstant.SparseDeletion
