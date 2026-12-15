/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordPeriod
import research.GapWordSpread

/-! # Trimming heavy fibers of signature words -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem fiber_sum {α : Type} [DecidableEq α] (D : Finset ℕ) (Y : ℕ → α) :
    ∑ w ∈ D.image Y, ((D.filter fun i ↦ Y i = w).card:ℝ) = D.card := by
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun i hx ↦ mem_image_of_mem Y hx)]

private theorem trim_words {N h : ℕ} (D : Finset ℕ) (Y : ℕ → ℕ × (Fin (h+1) → ℕ))
    (hd : D.card ≤ N) (hn : 0 < N) {a : ℝ} (ha : 0 < a) :
    ∃ I ⊆ D, ((image (fun i ↦ (Y i).2) (D \ I)).card:ℝ) ≤ a ∧
      a * (∑ w ∈ I.image Y, ((I.filter fun i ↦ Y i = w).card:ℝ)^2) ≤ (N:ℝ)^2 := by
  let n w := ((D.filter fun i ↦ Y i = w).card:ℝ)
  let T := (D.image Y).filter fun w ↦ (N:ℝ) ≤ a * n w
  let I := D.filter fun i ↦ Y i ∉ T
  have hi : I ⊆ D := filter_subset _ _
  refine ⟨I,hi,?_,?_⟩
  · have he : image (fun i ↦ (Y i).2) (D \ I) ⊆ T.image Prod.snd := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hi
      exact mem_image_of_mem _ (by_contra fun h ↦ hy (mem_filter.mpr ⟨hx,h⟩))
    refine (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ) by positivity)
    calc
      (T.card:ℝ)*N = ∑ _ ∈ T, (N:ℝ) := by simp
      _ ≤ ∑ w ∈ T, a*n w := sum_le_sum fun _ hw ↦ (mem_filter.mp hw).2
      _ ≤ a*N := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ ha.le
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦
          Nat.cast_nonneg _)).trans ((fiber_sum D Y).le.trans (Nat.cast_le.mpr hd))
  · let m w := ((I.filter fun i ↦ Y i = w).card:ℝ)
    rw [mul_sum]
    refine le_trans (b := ∑ w ∈ I.image Y, (N:ℝ)*m w) (sum_le_sum ?_) ?_
    · intro w hw
      obtain ⟨i,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨hu,hv⟩ := mem_filter.mp hx
      have ht : a*n (Y i) ≤ N :=
        le_of_not_ge fun h ↦ hv (mem_filter.mpr ⟨mem_image_of_mem _ hu,h⟩)
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_le_card (filter_subset_filter _ hi))) ha.le).trans ht) (by positivity)
    · rw [← mul_sum,sq]
      exact mul_le_mul_of_nonneg_left ((fiber_sum I Y).le.trans
        (Nat.cast_le.mpr ((card_le_card hi).trans hd))) (Nat.cast_nonneg _)

theorem wordTrimLaw_proof : wordTrimLaw := by
  intro d h hd s hs ε he
  let t := (s+((h:ℝ)+1))/2
  have ht : s < t := by unfold t; linarith
  have hu : t < (h:ℝ)+1 := by unfold t; linarith
  have hv := wordSpreadLaw_proof d h hd t hu (ε/2) (by positivity)
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by positivity : 0 < ε/2)
  filter_upwards [hv, rankPeriod_subpower (sub_pos.mpr ht), rankDepth_bound,
    eventually_gt_atTop 1, eventually_ge_atTop (d*h), hb.eventually_ge_atTop (↑(d*h):ℝ)]
    with N hN hp hL hn hn' he'
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  let D := Ico N (2*N-d*h)
  have hD : D.card + d*h = N := by unfold D; rw [Nat.card_Ico]; omega
  obtain ⟨I,hi,hc,hm⟩ := trim_words (N := N) D (taggedWord N d h) (by omega) (by omega)
    (show 0 < log N^t by positivity)
  refine ⟨I,hi,?_,?_⟩
  · have hu : D ⊆ Ico N (2*N) := Ico_subset_Ico le_rfl (Nat.sub_le _ _)
    have hr := hN (rankDepth N) (by omega) (log_le_rankModulus hn)
      (D \ I) (sdiff_subset.trans hu) hc
    have hj : ((D \ I).card:ℝ) + I.card + ↑(d*h) = N := by
      exact_mod_cast (by rw [card_sdiff_add_card_eq_card hi,hD] :
        (D \ I).card + I.card + d*h = N)
    change (↑(d*h):ℝ) ≤ ε/2*N at he'
    linarith only [hr,he',hj]
  · have ha := mul_le_mul_of_nonneg_left hp (show 0 ≤ log N^s by positivity)
    rw [← rpow_add hx,add_sub_cancel] at ha
    exact (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hm

end RokickiConstant.GapCarry
