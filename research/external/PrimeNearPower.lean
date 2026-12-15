/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerWindow
import research.external.PrimeSwitchDigits

/-! # Unconditional bounds on approximating numerators for the original value -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower
open Stammer Template Switch

private theorem shell_transfer {n L D J t : ℕ} {C c d : ℝ}
    (he : |excess n n| ≤ C*n*exp (-c*sqrt (log n)))
    (hj : ∃ j : ℕ, 2*n ≤ j ∧ j+5 ≤ 3*n ∧ rokickiDigit j ≠ rokickiDigit (j+1))
    (hL : 3*n ≤ L) (hn : near D J L) (u : ℤ) (ht : t ≤ n) (hu : |u/(2:ℝ)^t| ≤ 1)
    (hs : exp (d*sqrt (log n)) ≤ (changes (rokickiConstant - u/(2:ℝ)^t) n (2*n-1) : ℝ))
    (a k : ℤ) (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ))
    (hk : |u/(2:ℝ)^t - k/(D:ℝ)| ≤ 1/(D:ℝ)) : complexity C c d n J (a-k) := by
  let y := rokickiConstant - u/(2:ℝ)^t
  let z := ((a-k:ℤ):ℝ)/(2:ℝ)^J
  obtain ⟨j,hj₁,hj₂,hj⟩ := hj
  have hy : fractionalBit y j ≠ fractionalBit y (j+1) := by
    unfold y
    rw [dyadic_bit u (by omega),dyadic_bit u (by omega)]
    exact_mod_cast hj
  have hr (i : ℕ) (hi : i ∈ Ico n (2*n)) :
      fractionalBit z i = fractionalBit y i ∧
      digit (a-k) J i = if a-k < 0 then 1 - rokickiDigit i else rokickiDigit i := by
    rw [mem_Ico] at hi
    exact recover (by omega) (by omega) hn.2.1 hy (round_close hn hu ha hk)
      (dyadic_bit u (by omega))
  have hg := fun i hi ↦ (hr i hi).2
  refine ⟨hg,(transfer_excess hg).trans_le he,?_⟩
  intro s σ hσ hb
  have hh : changes y n (2*n-1) ≤ changes z n (2*n-1) := by
    refine card_le_card ?_
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    rw [mem_Ico] at hi
    rw [(hr i (mem_Ico.mpr (by omega))).1,(hr (i+1) (mem_Ico.mpr (by omega))).1]
    exact hb
  have hu' := hh.trans (change_cost hσ hb (by have := hn.2.1; omega))
  exact hs.trans ((Nat.cast_le.mpr hu').trans_eq (by rw [Nat.cast_mul,Nat.cast_ofNat]))

theorem nearPowerLaw_proof : nearPowerLaw := by
  obtain ⟨C,c,hC,hc,he⟩ := shell_excess
  obtain ⟨d,hd,hs⟩ := dyadicLaw_proof
  have ht : Tendsto (fun L : ℕ ↦ L/3) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (3*n)] with L hL
    omega
  refine ⟨C,c,d,hC,hc,hd,?_⟩
  filter_upwards [ht.eventually he,ht.eventually later_change,ht.eventually hs]
    with L he' hj hs' J D hn
  have h (u : ℤ) (t : ℕ) (ht : t ≤ L/3) (hu : |u/(2:ℝ)^t| ≤ 1) :=
    shell_transfer he' hj (by omega) hn u ht hu (hs' u t ht)
  have hD : (0:ℝ) < D := Nat.cast_pos.mpr hn.1
  have h₀ (a : ℤ) (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)) :
      complexity C c d (L/3) J a := by
    simpa using h 0 0 (by omega) (by norm_num) a 0 ha (by
      simp only [Int.cast_zero,zero_div,sub_zero,abs_zero]
      positivity)
  refine ⟨h₀,h₀ _ ?_,h⟩
  rw [le_div_iff₀ hD]
  suffices |(rokickiConstant - ⌊(D:ℝ)*rokickiConstant⌋/(D:ℝ))*D| ≤ 1 by
    simpa only [abs_mul,abs_of_pos hD] using this
  rw [sub_mul,div_mul_cancel₀ _ hD.ne',mul_comm]
  exact abs_le.mpr ⟨by linarith only [Int.floor_le ((D:ℝ)*rokickiConstant)],
    by linarith only [Int.lt_floor_add_one ((D:ℝ)*rokickiConstant)]⟩

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.nearPowerLaw_proof
