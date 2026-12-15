/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeGrid

/-! # From finite product grids to exact coverage up to lattice translations -/

open Filter Topology
namespace RokickiConstant.GapModel
namespace Box.Lattice.Scheme
variable {a z b c : ℕ} {A : Bases a z} (P : Scheme A)

lemma summable_pulse (hb : 2 ≤ b) (d : P.Digits) : Summable (P.pulse b d) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by unfold pulse; positivity) ?_ P.budget
  intro n
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (d n).isLt.le)
  · exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _

lemma continuous_value (hb : 2 ≤ b) : Continuous (P.value b) := by
  refine continuous_tsum (f := fun n d ↦ P.pulse b d n) ?_ P.budget ?_
  · intro n
    let f : Fin (P.size n) → ℝ := fun j ↦ ((P.amp n*j.val : ℕ):ℝ)/(b:ℝ)^P.edge (n+1)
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

private lemma pitch_le (n : ℕ) : A.pitch (P.len n) ≤ P.size n := by
  have hl : 0 < P.len n := Nat.sub_pos_of_lt (P.mono n.lt_succ_self)
  have hg : A.g ≤ a := Nat.le_of_dvd (by have := A.lo; omega) ⟨_,A.left⟩
  have hd := (Nat.sub_le A.v A.u).trans (Nat.le_self_pow hl.ne' _)
  rw [Bases.pitch,mul_comm]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hg _) hd).trans
    (Nat.le_mul_of_pos_right _ (pow_pos A.gp _))

private lemma approximate (hb : 2 ≤ b) (x : ℝ) :
    ∃ q : ℕ → ℤ, Tendsto (fun n ↦ P.mesh b (n+1) * ↑((A.pitch (P.len n):ℤ)*q n)) atTop (𝓝 x) := by
  let s := fun n ↦ P.mesh b (n+1) * A.pitch (P.len n)
  have hp (n : ℕ) : 0 < s n := by
    have := P.pos n
    have := A.pitch_pos (P.len n)
    simp only [s,mesh,Nat.add_sub_cancel]
    positivity
  have hm : Tendsto s atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      P.budget.tendsto_atTop_zero (fun n ↦ (hp n).le)
    intro n
    dsimp only [s]
    rw [mesh,Nat.add_sub_cancel,div_mul_eq_mul_div,← Nat.cast_mul]
    exact div_le_div₀ (by positivity) (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (P.pitch_le n)))
      (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _)
  refine ⟨fun n ↦ ⌊x / s n⌋,?_⟩
  simpa only [s, Int.cast_mul, Int.cast_natCast,mul_assoc] using round_limit hp hm x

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

lemma full_union {A : Bases b c} (P : Scheme A) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (⋃ r, P.translated b c r) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨x,y⟩ ↦ ?_
  obtain ⟨u,hu⟩ := P.approximate hb x
  obtain ⟨v,hv⟩ := P.approximate hc y
  refine (P.closed_union hb hc).mem_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall ?_)
  intro n
  obtain ⟨d,r,s,_,hr,hs⟩ := P.grid (n+1)
    ((A.pitch (P.len n):ℤ)*u n) ((A.pitch (P.len n):ℤ)*v n)
    (by simp only [prior,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
        exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))
  exact Set.mem_iUnion.mpr ⟨(r,s),d,Prod.ext hr.symm hs.symm⟩

theorem rectangle {A : Bases b c} (P : Scheme A) :
    ∃ l r s t : ℝ, l < r ∧ s < t ∧
      ∀ y ∈ Set.Icc l r, ∀ z ∈ Set.Icc s t, ∃ d : P.Digits,
        P.value b d = y ∧ P.value c d = z := by
  have hb := A.lo
  have hc := A.hi
  obtain ⟨r,⟨x,y⟩,hp⟩ := nonempty_interior_of_iUnion_of_closed
    (P.closed_translate hb hc) (P.full_union hb hc)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let u := r.1 / (b:ℝ)^P.edge 0
  let v := r.2 / (c:ℝ)^P.edge 0
  refine ⟨x-u,x-u+ε/2,y-v,y-v+ε/2,by linarith,by linarith,?_⟩
  intro z hz t ht
  have hm : (z+u,t+v) ∈ P.translated b c r := by
    apply hε
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,abs_lt]
    constructor <;> constructor <;> linarith [hz.1,hz.2,ht.1,ht.2]
  obtain ⟨d,hd⟩ := hm
  obtain ⟨hx,hy⟩ := Prod.mk.inj hd
  exact ⟨d,add_right_cancel hx,add_right_cancel hy⟩

end Box.Lattice.Scheme

end RokickiConstant.GapModel
