/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordFiber
import research.GapProductCost

/-! # Block information via recovery of all internal prime offsets -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

theorem loglog_atTop : Tendsto (fun N : ℕ ↦ log (log N)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem internal_cost (h : ℕ) {b : ℝ} (hb : b < h) (hp : 0 < h) :
    ∀ᶠ N : ℕ in atTop, ∃ I ⊆ Ico N (2*N), (∀ i ∈ I, i+h < 2*N) ∧
      b * (N*log (log N)) < sampleCost I (tailWord (h+1)) := by
  let ε := ((h:ℝ)-max b 0)/(2*h)
  have hh : 0 < (h:ℝ) := by exact_mod_cast hp
  have he : 0 < ε := div_pos (sub_pos.mpr (max_lt_iff.mpr ⟨hb,hh⟩)) (by positivity)
  have he' : 0 < 1-ε := by
    apply sub_pos.mpr
    unfold ε
    exact (div_lt_one (by positivity)).mpr (by linarith [le_max_right b (0:ℝ)])
  have he'' : b < (1-ε)*h := by
    have hx : ε*(h:ℝ) = ((h:ℝ)-max b 0)/2 := by unfold ε; field_simp
    linarith [le_max_left b (0:ℝ)]
  obtain ⟨C,hC,ht⟩ := word_fiber_bound h he
  let a := log ((1-ε)/C)
  have hy := (tendsto_const_nhds (x := a)).div_atTop loglog_atTop
  have hz := (hy.add_const (h:ℝ)).const_mul (1-ε)
  rw [zero_add] at hz
  filter_upwards [ht,hz.eventually (lt_mem_nhds (max_lt_iff.mpr ⟨he'',mul_pos he' hh⟩)),
    loglog_atTop.eventually_gt_atTop 0,eventually_gt_atTop 1] with N ht' hy' hl hn
  obtain ⟨I,hi,hi',hm,hf⟩ := ht'
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  let Y := tailWord (h+1)
  have hb' (i) (hi₀ : i ∈ I) :
      a + (h : ℝ)*log (log N) ≤ log ((I.card:ℝ)/(I.filter fun j ↦ Y j = Y i).card) := by
    unfold a
    rw [← log_pow,← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    have hq : 0 < ((I.filter fun j ↦ Y j = Y i).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi₀,rfl⟩⟩)
    rw [le_div_iff₀ hq]
    refine le_trans ?_ hm
    have h₀ := mul_le_mul_of_nonneg_left (hf i hi₀) (div_nonneg he'.le hC.le)
    convert h₀ using 1
    · unfold Y
      ring
    · field_simp
  refine ⟨I,hi,hi',?_⟩
  have hh' := mul_lt_mul_of_pos_right hy' (show 0 < log (log N) from hl)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hl.ne'] at hh'
  have hr : 0 < a + (h:ℝ)*log (log N) :=
    pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hl.le) hh') he'.le
  have hs := sum_le_sum hb'
  rw [sum_const,nsmul_eq_mul] at hs
  refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_right hm hr.le).trans hs)
  have h₀ := mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le) hh')
    (show 0 < (N:ℝ) by positivity)
  linarith

theorem word_entropy_lower {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : b < k) :
    ∀ᶠ N : ℕ in atTop, b < sampleCost (Ico N (2*N)) (tailWord k) / (N*log (log N)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/((k:ℝ)-b)))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hm
  have hm₀ : 1 < m := by exact_mod_cast hm
  let h := m*k-1
  have h₁ : 1 < m*k := hm₀.trans_le (Nat.le_mul_of_pos_right m hk)
  have he : h+1 = m*k := by unfold h; omega
  have ha : (m:ℝ)*b < h := by
    have hh : (h:ℝ)+1 = m*(k:ℝ) := by exact_mod_cast he
    linarith only [hh,(div_lt_iff₀ (sub_pos.mpr hb)).mp hm']
  filter_upwards [internal_cost h ha (by omega),loglog_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with N hi hl hn
  obtain ⟨I,hI,hp,hc⟩ := hi
  rw [he] at hc
  let g (r : Fin m) (i : ℕ) := i+r.val*k
  have hu (r) : Set.MapsTo (g r) I (Ico N (2*N)) := by
    intro i hx
    have hd := hp i hx
    have := (mem_Ico.mp (hI hx)).1
    have hh := Nat.mul_lt_mul_of_pos_right r.isLt hk
    unfold g
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hv (r) : Set.InjOn (g r) I := fun _ _ _ _ eq ↦ Nat.add_right_cancel eq
  have hz := productCostLaw_proof m I (Ico N (2*N)) (tailWord (m*k)) (tailWord k) g hu hv
  have he' : sampleCost I (tailWord (m*k)) ≤ (m:ℝ)*sampleCost (Ico N (2*N)) (tailWord k) := by
    apply hz
    intro i _ j _ he
    funext u
    let r : Fin m := ⟨u.val/k,(Nat.div_lt_iff_lt_mul hk).mpr u.isLt⟩
    let v : Fin k := ⟨u.val%k,Nat.mod_lt _ hk⟩
    have h₀ : r.val*k+v.val = u.val := by
      rw [add_comm]
      exact Nat.mod_add_div' u.val k
    have heq := congrFun (he r) v
    unfold tailWord g at heq
    rw [add_assoc,add_assoc,h₀] at heq
    exact heq
  rw [lt_div_iff₀ (by positivity : 0 < N*log (log N))]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m:ℝ) by positivity)
  rw [← mul_assoc]
  exact hc.trans_le he'

end RokickiConstant.GapCarry
