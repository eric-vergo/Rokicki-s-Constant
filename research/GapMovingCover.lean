/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCoverUniform

/-! # Uniform small-cover theorem for infinite prime tails -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem cover_losses {h k N : ℕ} {I : Finset ℕ} (hi : I ⊆ Ico N (2*N))
    (hn : h ≤ N) {ε : ℝ} (he : 0 < ε) (hh : 3*k/ε < (h:ℝ)) :
    ((I.filter fun i ↦ (I ∩ Ioc i (i+h)).card < k).card:ℝ) ≤ ε*N := by
  have hp := few_returns hi hn k
  have hp' : (((I.filter fun i ↦ (I ∩ Ioc i (i+h)).card < k).card:ℝ) * (h+1)) ≤
      3*N*k := by exact_mod_cast hp
  apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)+1 by positivity)
  have hx := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hh).le (Nat.cast_nonneg (α := ℝ) N)
  linarith only [hp',hx,show 0 ≤ ε*N by positivity]

theorem coverLaw_proof : coverLaw := by
  classical
  intro k _ ε hε
  let e := ε/4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨h,hh⟩ := exists_nat_gt (max (k:ℝ) (3*k/e))
  obtain ⟨hk,hh⟩ := max_lt_iff.mp hh
  have hk' : k ≤ h := by exact_mod_cast hk.le
  let A := powersetCard k (univ : Finset (Fin h))
  let η := e/(A.card+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hb⟩ := wide_packet_rare h he
  obtain ⟨R,hR,hu⟩ := uncontrolled_rare h hK he
  obtain ⟨c,hc,hv⟩ := cover_returns hk' hK hR hη
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,hu,hv,eventually_ge_atTop h] with N hb' hu' hv' hn r hr T ht
  let I := tailCoverVisits N T r
  have hi : I ⊆ Ico N (2*N) := visits_shell N T r
  let H := ⌊K*log N⌋₊
  let B := (Ico N (2*N)).filter fun i ↦ H < primeOffset i h
  let U := (Ico N (2*N)).filter fun i ↦ ¬controlled h H R i
  let F := I.filter fun i ↦ (I ∩ Ioc i (i+h)).card < k
  let D := I.filter fun i ↦ primeOffset i h ≤ H ∧ controlled h H R i ∧
    k ≤ (I ∩ Ioc i (i+h)).card
  have hd : (D.card:ℝ) ≤ A.card*(η*N) := by
    rw [← image_id (s := D)]
    refine image_cover_bound D A id (fun i J ↦ ∀ j ∈ J, i+(j.val+1) ∈ I)
      (fun i hx ↦ many_returns (mem_filter.mp hx).2.2.2) _ ?_
    intro J hj
    rw [image_id]
    refine hv' r hr T ht J hj _ ?_ ?_ ?_ ?_ <;> intro i hx <;>
      simp only [D,mem_filter] at hx
    · exact hx.1.1
    · exact hx.1.2.1
    · exact hx.1.2.2.1
    · exact hx.2
  have ha : (A.card:ℝ)*η ≤ e := by
    unfold η
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs : I ⊆ B ∪ U ∪ F ∪ D := by
    intro i hx
    simp only [B,U,F,D,mem_union,mem_filter,hx,hi hx,true_and]
    by_cases hw : H < primeOffset i h
    · exact Or.inl (Or.inl (Or.inl hw))
    by_cases hy : controlled h H R i
    · rcases lt_or_ge (I ∩ Ioc i (i+h)).card k with hf|hf
      · exact Or.inl (Or.inr hf)
      exact Or.inr ⟨not_lt.mp hw,hy,hf⟩
    exact Or.inl (Or.inl (Or.inr hy))
  have hi' : (I.card:ℝ) ≤ B.card + (U.card:ℝ) + F.card + D.card := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (add_le_add ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)) le_rfl))
  have hf : (F.card:ℝ) ≤ e*N := cover_losses hi hn he hh
  change (B.card:ℝ) ≤ _ at hb'
  change (U.card:ℝ) ≤ _ at hu'
  change (I.card:ℝ) ≤ _
  linarith only [hi',hb',hu',hf,hd,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) N),
    show ε*N = 4*(e*N) by unfold e; ring]

end RokickiConstant.GapCarry
