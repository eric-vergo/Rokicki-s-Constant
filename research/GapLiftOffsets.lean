/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapDenseLift

/-! # Agreement on arbitrary sparse sets of offsets -/

open Filter Finset Real
namespace RokickiConstant.GapModel

theorem offset_exceptions (x : ℕ → ℕ) {n : ℕ} {D : Finset ℕ} (h : ∀ d ∈ D, d ≤ n) :
    ((Ico n (2*n)).filter fun i ↦ ∃ d ∈ D, x (i+d) ≠ primes (i+d)).card ≤
      D.card * (edits x primes n + edits x primes (2*n)) := by
  let T m := (Ico m (2*m)).filter fun i ↦ x i ≠ primes i
  let U d := (Ico n (2*n)).filter fun i ↦ x (i+d) ≠ primes (i+d)
  have hu (d) (hd : d ∈ D) : (U d).card ≤ edits x primes n + edits x primes (2*n) := by
    refine le_trans ?_ (card_union_le (T n) (T (2*n)))
    refine card_le_card_of_injOn (fun i ↦ i+d) ?_ (fun i _ j _ e ↦ Nat.add_right_cancel e)
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    have := mem_Ico.mp hh
    have := h d hd
    rcases lt_or_ge (i+d) (2*n) with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),he⟩)
  refine le_trans (b := (D.biUnion U).card) (card_le_card ?_) ?_
  · intro i hi
    obtain ⟨h₁,d,h₂,h₃⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨d,h₂,mem_filter.mpr ⟨h₁,h₃⟩⟩
  exact (card_biUnion_le).trans (sum_le_card_nsmul _ _ _ hu)

theorem sparseOffsetsLaw_proof : sparseOffsetsLaw := by
  intro x c hc h D hd ht ε hε
  have hg : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  filter_upwards [h,hg.eventually h,hd,ht.eventually (gt_mem_nhds
    (show 0 < ε/(3*c) by positivity)),loglog_grows.eventually_gt_atTop 0,
    eventually_gt_atTop 1] with n hn hn' hh hr hl hp
  have hx := log_pos (show 1 < (n:ℝ) by exact_mod_cast hp)
  have hv := log_le_log hx (log_le_log (by positivity)
    (Nat.cast_le.mpr (show n ≤ 2*n by omega)))
  have ha := (mul_le_mul_of_nonneg_left hv
    (Nat.cast_nonneg (α := ℝ) (edits x primes (2*n)))).trans hn'
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  have hs : ((edits x primes n:ℝ) + edits x primes (2*n))*log (log n) ≤ 3*c*n := by
    linarith
  change ((D n).card : ℝ) / log (log n) < ε/(3*c) at hr
  have hr' := (div_lt_div_iff₀ hl (by positivity)).mp hr
  refine (Nat.cast_le.mpr (offset_exceptions x hh)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add]
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (D n).card),
    mul_le_mul_of_nonneg_right hr'.le (Nat.cast_nonneg (α := ℝ) n)]

end RokickiConstant.GapModel
