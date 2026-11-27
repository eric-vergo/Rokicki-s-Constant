/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSubsum

/-! # A rational subsum with a unique binary word -/

namespace RokickiConstant.CrossBase

/-- The rational offset has a unique realizing word. -/
def uniqueFortyThreeThirtieths : Prop :=
  ∃! d : ℕ → ℕ, (∀ n, d n ≤ 1) ∧ 3 * binaryTail d 0 - expansionTail 4 d 0 = 43 / 30

/-- Avoidance of all digit-overlap intervals in the four-adic grids. -/
def avoidsSubsumOverlap (x : ℝ) : Prop :=
  ∀ n : ℕ, ∀ z : ℤ, (4 : ℝ) ^ (n + 1) * x ∉ Set.Icc (z : ℝ) (z + 2 / 3)

private theorem signedTail_bounds {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (n : ℕ) (c : ℝ)
    (hc : 1 ≤ c) : c * binaryTail d n - expansionTail 4 d n ∈ Set.Icc 0 (c - 1 / 3) := by
  let ones : ℕ → ℕ := fun _ ↦ 1
  have h2 := (summable_binaryTail hd n).hasSum.mul_left c
  have h4 := (summable_expansionTail (by decide : 2 ≤ 4)
    (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)) n).hasSum
  have h := h2.sub h4
  have h2' := (summable_binaryTail (d := ones) (fun _ ↦ le_rfl) n).hasSum.mul_left c
  have h4' := (summable_expansionTail (d := ones) (by decide : 2 ≤ 4)
    (fun _ ↦ by decide : ∀ j, ones j < 4) n).hasSum
  have h' := h2'.sub h4'
  have hb : binaryTail ones n = 1 := (binaryTail_eq_one_iff (fun _ ↦ le_rfl)).mpr (fun _ ↦ rfl)
  have hs : expansionTail 4 ones n = 1 / 3 := by
    have hh := expansionTail_succ (d := ones) (by decide : 2 ≤ 4)
      (fun _ ↦ by decide : ∀ j, ones j < 4) n
    have hshift : expansionTail 4 ones (n + 1) = expansionTail 4 ones n := by
      apply tsum_congr
      intro j
      rfl
    rw [hshift] at hh
    norm_num [ones] at hh ⊢
    linarith
  have hcoef (j : ℕ) : 0 ≤ c / 2 ^ (j + 1) - 1 / 4 ^ (j + 1) := by
    have hp : (2 : ℝ) ^ (j + 1) ≤ 4 ^ (j + 1) := by gcongr; norm_num
    have hu : (1 : ℝ) / 4 ^ (j + 1) ≤ 1 / 2 ^ (j + 1) := by gcongr
    have hv : (1 : ℝ) / 2 ^ (j + 1) ≤ c / 2 ^ (j + 1) := by gcongr
    linarith
  constructor
  · apply h.nonneg
    intro j
    dsimp
    convert mul_nonneg (Nat.cast_nonneg (α := ℝ) (d (n + j))) (hcoef j) using 1
    ring
  · rw [show c - 1 / 3 = c * binaryTail ones n - expansionTail 4 ones n by rw [hb, hs, mul_one]]
    apply le_of_sub_nonneg
    apply (h'.sub h).nonneg
    intro j
    apply sub_nonneg.mpr
    dsimp [ones]
    have hh := mul_le_mul_of_nonneg_right
      (show (d (n + j) : ℝ) ≤ 1 by exact_mod_cast hd _) (hcoef j)
    convert hh using 1 <;> push_cast <;> ring

private noncomputable def scaledResidual (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  3 * 2 ^ n * binaryTail d n - expansionTail 4 d n

private theorem scaledResidual_succ {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (n : ℕ) :
    scaledResidual d (n + 1) = 4 * scaledResidual d n - (3 * 2 ^ (n + 1) - 1) * d n := by
  unfold scaledResidual
  rw [binaryTail_succ hd, expansionTail_succ (by decide : 2 ≤ 4)
    (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)), pow_succ]
  push_cast
  ring

private theorem scaledResidual_grid {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (n : ℕ) :
    ∃ a : ℤ, (4 : ℝ) ^ n * scaledResidual d 0 = a + scaledResidual d n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨4 * a + (3 * 2 ^ (n + 1) - 1) * d n, ?_⟩
    rw [scaledResidual_succ hd, pow_succ]
    push_cast
    linear_combination 4 * ha

private theorem no_opposite_heads {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (he : ∀ j, e j ≤ 1)
    {n : ℕ} (hR : scaledResidual d n = scaledResidual e n) (h0 : d n = 0) (h1 : e n = 1)
    (hx : avoidsSubsumOverlap (scaledResidual d 0)) : False := by
  let c : ℤ := 3 * 2 ^ (n + 1)
  have hc : (c : ℝ) = 3 * 2 ^ (n + 1) := by simp [c]
  have hc' : (1 : ℝ) ≤ c := by
    rw [hc]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n + 1)]
  have hD := (signedTail_bounds hd (n + 1) c hc').2
  have hE := (signedTail_bounds he (n + 1) c hc').1
  rw [hc] at hD hE
  change scaledResidual d (n + 1) ≤ _ at hD
  change 0 ≤ scaledResidual e (n + 1) at hE
  rw [scaledResidual_succ hd, h0] at hD
  rw [scaledResidual_succ he, h1, ← hR] at hE
  obtain ⟨a, ha⟩ := scaledResidual_grid hd n
  apply hx n (4 * a + c - 1)
  rw [pow_succ, mul_right_comm, ha]
  push_cast
  rw [hc]
  norm_num at hD hE
  constructor <;> linarith

/-- Away from every overlap, the represented value determines all the digits. -/
theorem eq_of_avoidsSubsumOverlap {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (he : ∀ j, e j ≤ 1)
    (hx : avoidsSubsumOverlap (3 * binaryTail d 0 - expansionTail 4 d 0))
    (h : 3 * binaryTail d 0 - expansionTail 4 d 0 =
      3 * binaryTail e 0 - expansionTail 4 e 0) : d = e := by
  have hR : scaledResidual d 0 = scaledResidual e 0 := by simpa [scaledResidual] using h
  have hxd : avoidsSubsumOverlap (scaledResidual d 0) := by simpa [scaledResidual] using hx
  have hxe := hR ▸ hxd
  have head (n : ℕ) (h' : scaledResidual d n = scaledResidual e n) : d n = e n := by
    by_contra hn
    have hh : (d n = 0 ∧ e n = 1) ∨ (e n = 0 ∧ d n = 1) := by have := hd n; have := he n; omega
    rcases hh with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact no_opposite_heads hd he h' h0 h1 hxd
    · exact no_opposite_heads he hd h'.symm h0 h1 hxe
  have hall (n : ℕ) : scaledResidual d n = scaledResidual e n := by
    induction n with
    | zero => exact hR
    | succ n ih => rw [scaledResidual_succ hd, scaledResidual_succ he, ih, head n ih]
  exact funext fun n ↦ head n (hall n)

/-- The four-adic multiples of 43/30 have fractional part 11/15 or 14/15. -/
theorem avoidsSubsumOverlap_fortyThreeThirtieths : avoidsSubsumOverlap (43 / 30) := by
  have h (n : ℕ) : ∃ a : ℤ, ((4 : ℝ) ^ (n + 1) * (43 / 30) = a + 11 / 15) ∨
      ((4 : ℝ) ^ (n + 1) * (43 / 30) = a + 14 / 15) := by
    induction n with
    | zero => exact ⟨5, .inl (by norm_num)⟩
    | succ n ih =>
      obtain ⟨a, ha | ha⟩ := ih
      · refine ⟨4 * a + 2, .inr ?_⟩
        rw [pow_succ _ (n + 1), mul_right_comm, ha]
        push_cast
        ring
      · refine ⟨4 * a + 3, .inl ?_⟩
        rw [pow_succ _ (n + 1), mul_right_comm, ha]
        push_cast
        ring
  intro n z hz
  obtain ⟨a, ha | ha⟩ := h n <;> rw [ha] at hz <;>
    have h₁ : (z : ℝ) ≤ a := by exact_mod_cast (show z ≤ a by
      by_contra! hh
      have hh' : (a : ℝ) + 1 ≤ z := by exact_mod_cast (show a + 1 ≤ z by omega)
      linarith [hz.1])
  all_goals linarith [hz.2]

/-- Exactly one unrestricted binary word gives the difference 43/30. -/
theorem uniqueFortyThreeThirtieths_proof : uniqueFortyThreeThirtieths := by
  obtain ⟨d, hd, heq⟩ := fullDifferenceInterval_proof (43 / 30) (by constructor <;> norm_num)
  refine ⟨d, ⟨hd, heq⟩, ?_⟩
  rintro e ⟨he, he'⟩
  exact eq_of_avoidsSubsumOverlap he hd (he' ▸ avoidsSubsumOverlap_fortyThreeThirtieths) (he'.trans heq.symm)

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.uniqueFortyThreeThirtieths_proof
