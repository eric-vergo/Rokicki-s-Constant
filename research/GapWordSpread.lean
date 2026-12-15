/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordUniform

/-! # Uniform spread of fixed signature words at every positive stride -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem wordSpreadLaw_proof : wordSpreadLaw := by
  classical
  intro d h hd s hs ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (s/((h:ℝ)+1-s))
  have hs' : s*((q+1:ℕ):ℝ) < ((q*(h+1):ℕ):ℝ) := by
    push_cast
    linarith only [(div_lt_iff₀ (sub_pos.mpr hs)).mp hq]
  let k := (d*h+1)*q
  let e := ε/4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨H,hh⟩ := exists_nat_gt (max ((q*(h+1):ℕ):ℝ) (3*k/e))
  obtain ⟨hk,hh⟩ := max_lt_iff.mp hh
  have hk' : q*(h+1) ≤ H := by exact_mod_cast hk.le
  let B := H+d*h
  let A := separatedReturns H d h q
  let η := e/(A.card+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hb⟩ := wide_packet_rare B he
  obtain ⟨R,hR,hu⟩ := uncontrolled_rare B hK he
  have hv := word_return_bound hd (hk'.trans (Nat.le_add_right H (d*h))) hs' hK hR hη
  filter_upwards [hb,hu,hv,eventually_ge_atTop H] with N hb' hu' hv' hn L hL hm I hi ht
  let M := ⌊K*log N⌋₊
  let W := (Ico N (2*N)).filter fun i ↦ M < primeOffset i B
  let U := (Ico N (2*N)).filter fun i ↦ ¬controlled B M R i
  let F := I.filter fun i ↦ (I ∩ Ioc i (i+H)).card < k
  let D := I.filter fun i ↦ primeOffset i B ≤ M ∧ controlled B M R i ∧
    k ≤ (I ∩ Ioc i (i+H)).card
  have hd' : (D.card:ℝ) ≤ A.card*(η*N) := by
    rw [← image_id (s := D)]
    refine image_cover_bound D A id (fun i J ↦ ∀ j ∈ J, i+(j.val+1) ∈ I)
      (fun i hx ↦ word_returns (mem_filter.mp hx).2.2.2) _ ?_
    intro J hj
    rw [image_id]
    refine hv' L hL hm _ ht J hj _ ?_ ?_ ?_ ?_ ?_ <;> intro i hx <;>
      simp only [D,mem_filter] at hx
    · exact hi hx.1.1
    · exact hx.1.2.1
    · exact hx.1.2.2.1
    · exact mem_image_of_mem _ hx.1.1
    · exact fun j hj ↦ mem_image_of_mem _ (hx.2 _ hj)
  have ha : (A.card:ℝ)*η ≤ e := by
    unfold η
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs : I ⊆ W ∪ U ∪ F ∪ D := by
    intro i hx
    simp only [W,U,F,D,mem_union,mem_filter,hx,hi hx,true_and]
    by_cases hw : M < primeOffset i B
    · exact Or.inl (Or.inl (Or.inl hw))
    by_cases hy : controlled B M R i
    · rcases lt_or_ge (I ∩ Ioc i (i+H)).card k with hf|hf
      · exact Or.inl (Or.inr hf)
      exact Or.inr ⟨not_lt.mp hw,hy,hf⟩
    exact Or.inl (Or.inl (Or.inr hy))
  have hi' : (I.card:ℝ) ≤ W.card + (U.card:ℝ) + F.card + D.card := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (add_le_add ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)) le_rfl))
  have hf : (F.card:ℝ) ≤ e*N := by
    have hp : (F.card:ℝ) * (H+1) ≤ 3*N*k := by exact_mod_cast few_returns hi hn k
    apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)+1 by positivity)
    have hx := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hh).le (Nat.cast_nonneg (α := ℝ) N)
    linarith only [hp,hx,show 0 ≤ e*N by positivity]
  change (W.card:ℝ) ≤ _ at hb'
  change (U.card:ℝ) ≤ _ at hu'
  change (I.card:ℝ) ≤ _
  linarith only [hi',hb',hu',hf,hd',mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) N),
    show ε*N = 4*(e*N) by unfold e; ring]

end RokickiConstant.GapCarry
