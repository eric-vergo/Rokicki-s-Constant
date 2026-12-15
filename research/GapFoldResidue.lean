/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapFoldPeak

/-! # Uniform bound on folded reference masses -/

open Finset
namespace RokickiConstant.GapCarry

theorem geometric_nonneg {x : ℝ} (hx : 200 ≤ x) (n : ℕ) : 0 ≤ geometricPair x n := by
  have hx' : 0 < x := by linarith
  have hr : 0 ≤ 1-2/x := sub_nonneg.mpr ((div_le_iff₀ hx').mpr (by linarith))
  have hr' : 1-2/x ≤ 1 := sub_le_self _ (by positivity)
  unfold geometricPair
  dsimp only
  split
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') (by positivity))
      (sub_nonneg.mpr (pow_le_pow_of_le_one hr hr' (by omega)))
  exact le_rfl

theorem geometric_fold {x : ℝ} (hx : 200 ≤ x) {L : ℕ} (hL : 2 ≤ L)
    (ha : (1-2/x)^(2^(L-2):ℕ) ≤ 1/16) (S : Finset ℕ)
    (hp : ∀ n ∈ S, 0 < geometricPair x n)
    (hm : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD 2^L]) :
    ∑ n ∈ S, geometricPair x n ≤ (29/50)/x := by
  have hx' : 0 < x := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [sum_empty]; positivity
  let n := S.min' hS
  have hn : n ∈ S := min'_mem _ _
  have hs : 6 ≤ n ∧ Even n := by
    by_contra hf
    simpa [geometricPair,hf] using hp n hn
  let D := 2^L
  let K := S.max' hS + 1
  let f (k : ℕ) := n + D*k
  have h₀ : 0 < D := by unfold D; positivity
  have hi : S ⊆ (range K).image f := by
    intro m h
    have hh : n ≤ m := min'_le _ _ h
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hh).mp (hm n hn m h)
    have hu : k ≤ D*k := Nat.le_mul_of_pos_left _ h₀
    have hv := le_max' S m h
    exact mem_image.mpr ⟨k,mem_range.mpr (by unfold K; unfold D at hu; omega),
      by unfold f D; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hi (fun m _ _ ↦ geometric_nonneg hx m)).trans ?_
  have hf : Function.Injective f := fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_left h₀ (Nat.add_left_cancel he)
  rw [sum_image hf.injOn]
  have hd : D = 4*2^(L-2) := by
    calc
      _ = 2^(2+(L-2)) := by unfold D; rw [Nat.add_sub_of_le hL]
      _ = _ := by rw [pow_add]; norm_num
  unfold f
  rw [hd]
  exact geometric_fold_range hx _ ha hs.1 hs.2 K

end RokickiConstant.GapCarry
