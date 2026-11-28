/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SectionDisplacementTargets
import research.ThresholdWindowTargets
import research.ReplacementSectionThresholds

/-! # From prime counts in short intervals to the secondary section threshold -/

open Filter Set Real
open scoped Topology
namespace RokickiConstant.ErdosResidueTargets

theorem tendsto_dyadicCount : Tendsto dyadicCount atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).eventually_ge_atTop
    (p b)] with k hk
  simpa [dyadicCount,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] using
    Nat.count_monotone Nat.Prime hk

/-- The proof only needs the prime-window law one fixed positive width at a time. -/
theorem thresholdDisplacementLaw_of_window (hwin : primeWindowLaw) : thresholdDisplacementLaw := by
  intro x c hx hb hdisp
  let w := dyadicCount
  let m := threshold x
  let d (j : ℕ) := x j-p j
  have hd (j : ℕ) : (d j:ℝ) = (x j:ℝ)-p j := Nat.cast_sub (hb j).1
  have hdlim : Tendsto (fun j ↦ (d j:ℝ)/j) atTop (𝓝 c) := by simpa only [hd] using hdisp
  have hc : 0≤c := le_of_tendsto_of_tendsto' tendsto_const_nhds hdlim (fun j ↦ by positivity)
  have hr : Tendsto (fun k ↦ (m k:ℝ)/w k) atTop (𝓝 1) := tendsto_threshold_div_count hx hb
  have hw : Tendsto (fun k ↦ (w k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_dyadicCount
  have hm : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hr.pos_mul_atTop one_pos hw).congr' ?_
    filter_upwards [tendsto_dyadicCount.eventually_ge_atTop 1] with k hk
    exact div_mul_cancel₀ _ (by exact_mod_cast (show w k≠0 by change dyadicCount k≠0; omega))
  have hr' : Tendsto (fun k ↦ ((m k-1:ℕ):ℝ)/w k) atTop (𝓝 1) := by
    have H := hr.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hw)
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [hm.eventually_ge_atTop 1] with k hk
    simp [Nat.cast_sub hk,sub_div]
  have transfer (i : ℕ → ℕ) (hi : Tendsto i atTop atTop)
      (h : Tendsto (fun k ↦ (i k:ℝ)/w k) atTop (𝓝 1)) :
      Tendsto (fun k ↦ (d (i k):ℝ)/w k) atTop (𝓝 c) := by
    have H := (hdlim.comp hi).mul h
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [hi.eventually_ge_atTop 1] with k hk
    change (d (i k):ℝ)/i k*(i k/w k)=_
    field_simp
  have hmD := transfer m hm hr
  have hmD' := transfer _ ((tendsto_sub_atTop_nat 1).comp hm) hr'
  let scale (k : ℕ) := ((k:ℝ)*log 2)^2 / 2^k
  have hscale (k : ℕ) : 0 ≤ scale k := by dsimp [scale]; positivity
  change Tendsto (fun k ↦ ((w k:ℝ)-m k)*((k:ℝ)*log 2)^2/2^k) atTop (𝓝 c)
  simp_rw [mul_div_assoc]
  apply tendsto_order.mpr
  constructor
  · intro b hbc
    by_cases hb₀ : b<0
    · exact Eventually.of_forall fun k ↦ hb₀.trans_le (mul_nonneg
        (sub_nonneg.mpr (by exact_mod_cast threshold_le_count (fun j ↦ (hb j).1) k)) (hscale k))
    obtain ⟨a,hba,hac⟩ := exists_between hbc
    have ha : 0<a := by linarith
    have hW := (hwin a ha).eventually_const_lt hba
    filter_upwards [hW,hmD'.eventually_const_lt hac,hm.eventually_ge_atTop 1,
      tendsto_dyadicCount.eventually_ge_atTop 1] with k hW hD hm₁ hw₁
    let i := m k-1
    have hwpos : 0<(w k:ℝ) := by exact_mod_cast hw₁
    have hi : i < m k := by dsimp [i]; omega
    have hxlt := (threshold_spec hx k).2.1 i hi
    have hd' : ⌊a*w k⌋₊ ≤ d i := Nat.floor_le_of_le ((lt_div_iff₀ hwpos).mp hD).le
    have hp' : p i < windowStart a k := by
      change p i < 2^k-⌊a*w k⌋₊
      have hh : x i = p i+d i := by dsimp [d]; have := (hb i).1; omega
      rw [hh] at hxlt
      omega
    have hcount : m k ≤ Nat.count Nat.Prime (windowStart a k) := by
      have h := Nat.count_monotone Nat.Prime (show p i+1 ≤ windowStart a k by omega)
      rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime] at h
      omega
    apply hW.trans_le
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hcount) _) (hscale k)
  · intro b hcb
    obtain ⟨a,hca,hab⟩ := exists_between hcb
    have ha : 0<a := hc.trans_lt hca
    filter_upwards [(hwin a ha).eventually_lt_const hab,hmD.eventually_lt_const hca,
      tendsto_dyadicCount.eventually_ge_atTop 1] with k hW hD hw₁
    have hwpos : 0<(w k:ℝ) := by exact_mod_cast hw₁
    have hf : d (m k) ≤ ⌊a*w k⌋₊ := (Nat.le_floor_iff (mul_nonneg ha.le hwpos.le)).mpr
      (by linarith [(div_lt_iff₀ hwpos).mp hD])
    have ht := (threshold_spec hx k).1
    have hp : windowStart a k ≤ p (m k) := by
      change 2^k-⌊a*w k⌋₊ ≤ p (m k)
      have hh : x (m k) = p (m k)+d (m k) := by dsimp [d]; have := (hb (m k)).1; omega
      change 2^k ≤ x (m k) at ht
      rw [hh] at ht
      omega
    have hcount := Nat.le_nth_of_count_le hp
    apply lt_of_le_of_lt _ hW
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hcount) _) (hscale k)

end RokickiConstant.ErdosResidueTargets
