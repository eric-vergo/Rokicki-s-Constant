/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridWindow
import research.GapGridSparse

/-! # Sparse raises constrain the original prime sum without a cluster premise -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

theorem quiet_irrational {x : ℕ → ℕ} {u : ℝ} (hx : flexible x u)
    (hr : raised x) (hw : quiet x) : Irrational (u-primeSeries) := by
  rintro ⟨r,he⟩
  obtain ⟨j,hj⟩ := (flexible_uniform hx).exists
  obtain ⟨hd,hs,C,hc,hg⟩ := aligned_level j
  obtain ⟨_,ht,hcon,A,ha,hnear⟩ := hj
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hcon.and (hr.1.and hnear))
  obtain ⟨B,hB,hgrid⟩ := late_grid hd hs hc hg m
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (r.den*A*B) (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hgrid L 0)
  obtain ⟨n,hn,h⟩ := hw L (N+m+1)
  obtain ⟨q,hq,h₀,hp,_,_,hl⟩ := hN n (by omega)
  have hq' : q ∣ 2^n := h₀.trans (pow_dvd_pow 2 (Nat.sub_le ..))
  have hprefix := prefix_congr h₀ hp (fun i hi ↦ (hm i hi).1)
  have hb := finiteQuietLaw_proof x u ht r he.symm A ha n L q (by omega) hq' hprefix
    (fun i hi ↦ (hm i (by omega)).2) hr.2 h
  rw [Nat.cast_add] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  exact (mul_lt_mul_of_pos_left hL (Nat.cast_pos.mpr hq)).not_ge (hh.trans_eq (by ring))

theorem quietLaw_proof : quietLaw := by
  refine ⟨fun _ _ ↦ quiet_irrational,?_⟩
  rintro ⟨x,r,hx,hr,hz⟩ ⟨s,hs⟩
  exact quiet_irrational hx hr (quiet_of_thin hz) ⟨r-s,by rw [Rat.cast_sub,hs]⟩

theorem rate_criterion (x : ℕ → ℕ) (r : ℚ) (C : ℝ)
    (hx : flexible x r) (hr : raised x)
    (h : ∀ᶠ n : ℕ in atTop, (edits x primes n:ℝ)*log (log n) ≤ C*n) :
    Irrational primeSeries :=
  quietLaw_proof.2 ⟨x,r,hx,hr,thin_of_rate h⟩

end MovingMod

end RokickiConstant.GapModel
