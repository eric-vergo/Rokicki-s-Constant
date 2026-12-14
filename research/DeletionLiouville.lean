/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionLacunary
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Liouville differences and independent coordinates on a sparse support -/

open Filter Topology MvPolynomial
namespace RokickiConstant.SparseDeletion

private theorem grid_liouville {x : ℝ} {y : ℕ → ℝ} {e : ℕ → ℕ} (hx : Irrational x)
    (he : ∀ n, 0 < e n) (hg : ∀ n, ∃ z : ℤ, 2 ^ e n * y n = z)
    (ht : ∀ D : ℕ, Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * (y n - x)) atTop (𝓝 0)) :
    Liouville x := by
  intro D
  have hl := (ht D).abs
  rw [abs_zero] at hl
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨z, hz⟩ := hg n
  refine ⟨z, 2 ^ e n, one_lt_pow₀ (by decide) (he n).ne', ?_, ?_⟩
  · simpa using hx.ne_rat ((z : ℚ) / 2 ^ e n)
  · push_cast
    have ho : (z : ℝ) / 2 ^ e n = y n := (div_eq_iff (by positivity)).mpr
      (by rw [mul_comm, hz])
    rw [ho, abs_sub_comm, lt_div_iff₀ (by positivity), mul_comm, ← pow_mul, mul_comm (e n)]
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (D * e n))] at hn

theorem fastGrid.liouville {ι : Type} {x : ι → ℝ} {y : ℕ → ι → ℝ} {e : ℕ → ℕ}
    (h : fastGrid x y e) (he : ∀ n, 0 < e n) (hs : individualSteps y) :
    (∀ i, Liouville (x i)) ∧ ∀ i j, i ≠ j → Liouville (x i - x j) := by
  have ha := independentGridLaw_proof x y e h hs
  refine ⟨fun i ↦ grid_liouville (y := fun n ↦ y n i) (ha.transcendental i).irrational
    he (fun n ↦ h.1 n i) (h.2 i), ?_⟩
  intro i j hij
  have hi : Irrational (x i - x j) := by
    rintro ⟨q, hq⟩
    have hp : X i - X j - C q = (0 : MvPolynomial ι ℚ) := by
      apply ha.eq_zero_of_aeval_eq_zero
      rw [map_sub, map_sub, aeval_X, aeval_X, aeval_C, sub_eq_zero]
      exact hq.symm
    have hd := congrArg (pderiv i) hp
    rw [map_sub, map_sub, pderiv_X_self, pderiv_X_of_ne hij.symm, pderiv_C,
      sub_zero, sub_zero, map_zero] at hd
    exact one_ne_zero hd
  apply grid_liouville (y := fun n ↦ y n i - y n j) hi he
  · intro n
    obtain ⟨u, hu⟩ := h.1 n i
    obtain ⟨v, hv⟩ := h.1 n j
    exact ⟨u - v, by rw [mul_sub, hu, hv, Int.cast_sub]⟩
  · intro D
    have hl := (h.2 i D).sub (h.2 j D)
    rw [sub_zero] at hl
    exact hl.congr fun n ↦ by ring

theorem supported_grid {ι : Type} {t : ℕ → ℕ} {f : ι → ℕ → ℕ} (ht : rapid t)
    (hf : ∀ i j, f i j ≤ 1) (hs : ∀ i j, j ∉ Set.range t → f i j = 0)
    (hm : ∀ S : Set ι, S.Finite → ∀ i ∈ S, ∃ᶠ k in atTop,
      f i (t k) = 1 ∧ ∀ j ∈ S, j ≠ i → f j (t k) = 0) :
    let x := fun i ↦ binaryTail (f i) 0
    AlgebraicIndependent ℚ x ∧ (∀ i, Liouville (x i)) ∧
      ∀ i j, i ≠ j → Liouville (x i - x j) := by
  let y := fun k i ↦ trunc (f i) (t k)
  have hg : fastGrid (fun i ↦ binaryTail (f i) 0) y (fun k ↦ t k + 1) :=
    ⟨fun k i ↦ trunc_grid (hf i) _, fun i ↦ trunc_fast ht (hf i) (hs i)⟩
  have he : individualSteps y := by
    intro S hS i hiS
    rw [frequently_atTop]
    intro K
    obtain ⟨k, hk, hi, hj⟩ := frequently_atTop.mp (hm S hS i hiS) (K + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine ⟨n, by omega, sub_ne_zero.mp ?_, fun j hjS hji ↦ sub_eq_zero.mp ?_⟩
    · unfold y
      rw [trunc_step ht (hf i) (hs i), hi]
      positivity
    · unfold y
      rw [trunc_step ht (hf j) (hs j), hj j hjS hji, Nat.cast_zero, zero_div]
  exact ⟨independentGridLaw_proof _ _ _ hg he, hg.liouville (fun _ ↦ Nat.succ_pos _) he⟩

end RokickiConstant.SparseDeletion
