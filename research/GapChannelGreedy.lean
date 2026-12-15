/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelPlacement

/-! # Greedy filling at a single base -/

open Filter Topology Finset
namespace RokickiConstant.GapModel
namespace Channel

lemma fill {w : ℕ → ℝ} {D : ℕ → ℕ} (i : ℕ) (hw : ∀ n, 0 < w n)
    (ht : Tendsto w atTop (𝓝 0)) (hd : 0 < D i)
    (hr : ∀ n ≥ i, w n ≤ D (n+1)*w (n+1)) (y : ℝ) (hy : y ∈ Set.Icc 0 (w i)) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ D n) ∧ (∀ n < i, d n = 0) ∧
      Tendsto (fun n ↦ ∑ j ∈ range n, w j * d j) atTop (𝓝 y) := by
  let digit := fun n (x : ℝ) ↦ if n < i then 0 else ⌊x / w n⌋₊
  let r : ℕ → ℝ := Nat.rec y fun n x ↦ x - w n * digit n x
  let d := fun n ↦ digit n (r n)
  have he (n) : r (n+1) = r n - w n*d n := rfl
  have h₀ (n) (hn : n < i) : d n = 0 := ite_eq_left hn
  have h₁ (n) (hn : i ≤ n) : d n = ⌊r n / w n⌋₊ := ite_eq_right hn.not_gt
  have hp (n) : 0 ≤ r n := by
    induction n with
    | zero => exact hy.1
    | succ n ih =>
      rw [he]
      rcases lt_or_ge n i with h|h
      · simpa [h₀ n h] using ih
      rw [h₁ n h,sub_nonneg,mul_comm]
      exact (le_div_iff₀ (hw n)).mp (Nat.floor_le (div_nonneg ih (hw n).le))
  have hu (n) (hn : i ≤ n) : r (n+1) ≤ w n := by
    have := (div_lt_iff₀ (hw n)).mp (Nat.lt_floor_add_one (r n / w n))
    rw [he,h₁ n hn]
    linarith
  have hs (n) : (∑ j ∈ range n, w j*d j) = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih => rw [Finset.sum_range_succ,ih,he]; ring
  refine ⟨d,?_,h₀,?_⟩
  · intro n
    rcases lt_or_ge n i with h|h
    · rw [h₀ n h]; omega
    rw [h₁ n h]
    apply Nat.floor_le_of_le
    apply (div_le_iff₀ (hw n)).mpr
    rcases eq_or_lt_of_le h with h|h
    · subst n
      rw [show r i = y by
        have hsum : (∑ j ∈ range i, w j*d j) = 0 :=
          sum_eq_zero fun j hj ↦ by rw [h₀ j (mem_range.mp hj),Nat.cast_zero,mul_zero]
        linarith [hs i]]
      exact hy.2.trans (le_mul_of_one_le_left (hw i).le (by exact_mod_cast hd))
    cases n with
    | zero => omega
    | succ n => exact (hu n (by omega)).trans (hr n (by omega))
  have ht' : Tendsto r atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun j ↦ hp (j+1)) ((eventually_ge_atTop i).mono hu)
  simp_rw [hs]
  simpa using (tendsto_const_nhds (x := y)).sub ht'

namespace Frame

variable {M N : ℕ} (F : Frame M N)

noncomputable def weight (b j : ℕ) := (F.amp j:ℝ)/(b:ℝ)^(F.edge j+1)

lemma weight_pos {b : ℕ} (hb : 2 ≤ b) (j : ℕ) : 0 < F.weight b j := by
  have := F.amp_pos j
  unfold weight
  positivity

lemma weight_zero {b : ℕ} (hb : 2 ≤ b) : Tendsto (F.weight b) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((Box.prime_sum hb).tendsto_atTop_zero.comp F.rising.tendsto_atTop)
    (fun j ↦ (F.weight_pos hb j).le) ?_
  intro j
  have ha : F.amp j ≤ F.R.unit (F.edge j) := by
    have hs : F.stage j ≤ F.R.W.idx (F.edge j) := calc
      _ ≤ (F.stage j+1).factorial := (Nat.le_succ _).trans (Nat.self_le_factorial _)
      _ ≤ gate (F.stage j) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ _ := (F.level_ok (F.late j)).2
    exact Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ hs))
  have hh := (F.R.W.active _).cap_le (F.R.W.above_cut (F.above (F.late j)))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((ha.trans (F.cap _)).trans hh)) (by positivity)

lemma ratio {k j : ℕ} (hk : k ≤ F.stage j) :
    F.weight (k+2) j ≤ radix (F.stage (j+1))*F.weight (k+2) (j+1) := by
  have hr : (k+2)^width (F.stage j) ≤ radix (F.stage (j+1)) := by
    have hh := F.stage_mono (Nat.le_succ j)
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right (hk.trans hh) 2) _).trans
      (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_left (Nat.succ_le_succ hh) 2))
  unfold weight
  rw [F.ends,add_right_comm _ _ 1,pow_add _ (F.edge j+1) (width (F.stage j)),← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (by positivity)]
  have hs := Nat.mul_le_mul hr (F.amp_mono (Nat.le_succ j))
  rw [mul_left_comm, mul_comm ((F.amp j):ℝ), mul_comm (_ * (F.amp (j+1):ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)

end Frame
end Channel

end RokickiConstant.GapModel
