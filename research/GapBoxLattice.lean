/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxGrid

/-! # From finite product grids to exact coverage up to lattice translations -/

open Filter Topology
namespace RokickiConstant.GapModel
namespace Box.Plan
variable {B b c : ℕ} (P : Plan B)

lemma summable_pulse (hb : 2 ≤ b) (d : P.Digits) : Summable (P.pulse b d) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by unfold pulse; positivity) ?_ P.budget
  intro n
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (d n).isLt.le)
  · exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _

lemma continuous_value (hb : 2 ≤ b) : Continuous (P.value b) := by
  refine continuous_tsum (f := fun n d ↦ P.pulse b d n) ?_ P.budget ?_
  · intro n
    let f : Fin (B ^ P.len n) → ℝ := fun j ↦ ((P.amp n*j.val : ℕ):ℝ)/(b:ℝ)^P.edge (n+1)
    exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply n)
  · intro n d
    rw [Real.norm_of_nonneg (by unfold pulse; positivity)]
    exact div_le_div₀ (by positivity) (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (d n).isLt.le))
      (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _)

private lemma round_limit {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (h : Tendsto s atTop (𝓝 0))
    (x : ℝ) : Tendsto (fun n ↦ s n * ⌊x / s n⌋) atTop (𝓝 x) := by
  have hl := tendsto_const_nhds (x := x) (f := atTop (α := ℕ)) |>.sub h
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have hh := (div_lt_iff₀ (hs n)).mp (Int.lt_floor_add_one (x/s n))
    linarith
  · intro n
    dsimp
    rw [mul_comm]
    exact (le_div_iff₀ (hs n)).mp (Int.floor_le _)

private lemma approximate (hB : 0 < B) (hb : 2 ≤ b) (x : ℝ) :
    ∃ q : ℕ → ℤ, Tendsto (fun n ↦ P.mesh b (n+1) * q n) atTop (𝓝 x) := by
  have hp (n : ℕ) : 0 < P.mesh b (n+1) := by
    have := P.pos n
    rw [mesh,Nat.add_sub_cancel]
    positivity
  have hm : Tendsto (fun n ↦ P.mesh b (n+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      P.budget.tendsto_atTop_zero (fun n ↦ (hp n).le)
    intro n
    dsimp only
    rw [mesh,Nat.add_sub_cancel]
    exact div_le_div₀ (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by positivity)))
      (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _)
  exact ⟨_,round_limit hp hm x⟩

noncomputable def translated (b c : ℕ) (r : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.range fun d : P.Digits ↦
    (P.value b d + r.1/(b:ℝ)^P.edge 0, P.value c d + r.2/(c:ℝ)^P.edge 0)

lemma closed_translate (hb : 2 ≤ b) (hc : 2 ≤ c) (r : ℤ × ℤ) :
    IsClosed (P.translated b c r) :=
  (isCompact_range (((P.continuous_value hb).add continuous_const).prodMk
    ((P.continuous_value hc).add continuous_const))).isClosed

private lemma closed_union (hb : 2 ≤ b) (hc : 2 ≤ c) :
    IsClosed (⋃ r, P.translated b c r) := by
  let L := Set.range ((↑) : ℤ → ℝ)
  let S := {t : (ℝ × ℝ) × P.Digits |
    (t.1.1 - P.value b t.2)*(b:ℝ)^P.edge 0 ∈ L ∧
    (t.1.2 - P.value c t.2)*(c:ℝ)^P.edge 0 ∈ L}
  have hS : IsClosed S :=
    (Real.isClosed_range_intCast.preimage
      ((continuous_fst.fst.sub ((P.continuous_value hb).comp continuous_snd)).mul
        continuous_const)).inter
    (Real.isClosed_range_intCast.preimage
      ((continuous_fst.snd.sub ((P.continuous_value hc).comp continuous_snd)).mul
        continuous_const))
  suffices (⋃ r, P.translated b c r) = Prod.fst '' S by
    rw [this]
    exact isClosedMap_fst_of_compactSpace _ hS
  ext ⟨x,y⟩
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨u,v⟩,d,h⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    refine ⟨((x,y),d),⟨⟨u,?_⟩,⟨v,?_⟩⟩,rfl⟩ <;> dsimp at * <;>
      first | rw [← h₁,add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
            | rw [← h₂,add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
  · rintro ⟨⟨⟨x,y⟩,d⟩,⟨⟨u,hu⟩,⟨v,hv⟩⟩,he⟩
    rw [← he]
    refine ⟨(u,v),d,?_⟩
    dsimp at hu hv ⊢
    rw [hu,hv,mul_div_cancel_right₀ _ (by positivity),mul_div_cancel_right₀ _ (by positivity)]
    simp

lemma full_union (P : Plan (b*c)) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : b.Coprime c) :
    (⋃ r, P.translated b c r) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨x,y⟩ ↦ ?_
  obtain ⟨u,hu⟩ := P.approximate (by positivity) hb x
  obtain ⟨v,hv⟩ := P.approximate (by positivity) hc y
  refine (P.closed_union hb hc).mem_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall ?_)
  intro n
  obtain ⟨d,r,s,_,hr,hs⟩ := P.grid hb hc h (n+1) (u n) (v n)
  exact Set.mem_iUnion.mpr ⟨(r,s),d,Prod.ext hr.symm hs.symm⟩

end Box.Plan

end RokickiConstant.GapModel
