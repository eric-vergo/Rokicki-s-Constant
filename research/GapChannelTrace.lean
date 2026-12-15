/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelGreedy

/-! # Summing row effects at frame boundaries -/

open Filter Topology Finset
namespace RokickiConstant.GapModel
namespace Channel.Frame

variable {M N : ℕ} (F : Frame M N) (d e : Code)

noncomputable def effect (b j : ℕ) :=
  ∑ i ∈ range (width (F.stage j)),
    ((pulse (F.stage j) (fun k ↦ d k j) i : ℝ) -
      pulse (F.stage j) (fun k ↦ e k j) i) * (b:ℝ)⁻¹ ^ i

noncomputable def partialValue (b j : ℕ) :=
  ∑ i ∈ range (F.edge j), Box.entry b (F.seq d) i

lemma partial_diff (b n : ℕ) :
    F.partialValue d b n - F.partialValue e b n =
      ∑ j ∈ range n, F.weight b j * F.effect d e b j := by
  induction n with
  | zero =>
    rw [sum_range_zero,sub_eq_zero]
    apply sum_congr rfl
    intro i hi
    have h : ¬F.start ≤ i := not_le.mpr (mem_range.mp hi)
    simp only [Box.entry,seq,extra,ite_eq_right h]
  | succ n ih =>
    unfold partialValue at *
    rw [F.ends,Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_succ,
      add_sub_add_comm,ih]
    apply congrArg (_ + ·)
    rw [← sum_sub_distrib,effect,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [Box.entry,seq,F.extra_at d (mem_range.mp hi),F.extra_at e (mem_range.mp hi),
      weight,Nat.cast_add,Nat.cast_mul,add_right_comm (F.edge n) i 1,
      pow_add _ (F.edge n+1) i,inv_pow]
    ring

lemma sum_limit {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun n ↦ ∑ j ∈ range n, F.weight b j * F.effect d e b j) atTop
      (𝓝 (total (F.seq d) b - total (F.seq e) b)) := by
  simp_rw [← F.partial_diff]
  exact (((F.summable d hb).hasSum.tendsto_sum_nat).comp F.rising.tendsto_atTop).sub
    (((F.summable e hb).hasSum.tendsto_sum_nat).comp F.rising.tendsto_atTop)

lemma triangular {b : ℕ} (hb : 2 ≤ b) (h : ∀ k ≤ b, d k = e k) :
    total (F.seq d) b = total (F.seq e) b := by
  apply sub_eq_zero.mp
  have hz (j : ℕ) : F.effect d e b j = 0 :=
    lower_rows _ _ hb (fun k hk ↦ congrFun (h k hk) j)
  have ht := F.sum_limit d e hb
  simp only [hz,mul_zero,sum_const_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma update (k : ℕ) (u : ℕ → ℕ) (hu : ∀ j, u j ≤ radix (F.stage j))
    (hz : ∀ j, F.stage j < k → u j = 0) (j : ℕ) :
    F.effect (Function.update d (k+2) u) (Function.update d (k+2) 0) (k+2) j =
      response (k+2) k * u j := by
  unfold effect
  rw [one_row _ _ (fun i hi ↦ by rw [Function.update_of_ne hi,Function.update_of_ne hi])]
  split
  · simp [clip,min_eq_left (hu j)]
  · rename_i h
    simp [hz j (not_le.mp h)]

end Channel.Frame

end RokickiConstant.GapModel
