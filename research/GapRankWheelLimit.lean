/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWheel
import research.GapRankWheelScale
import research.GapRankFixedTargets

/-! # The consecutive support has vanishing exponential base in units of log N -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg

private theorem rank_modulus_bound {N : ℕ} (hn : 1 < N) :
    (2:ℝ)^rankDepth N ≤ (4/log 2)*log N := by
  let k := Nat.log 2 N
  have hk : 0 < k := Nat.log_pos_iff.mpr ⟨hn,by decide⟩
  have ha : (2:ℝ)^Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 hk.ne'
  have hb : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hc := log_le_log (by positivity) hb
  rw [log_pow] at hc
  change (2:ℝ)^(Nat.log 2 k+1+1) ≤ _
  rw [pow_succ,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num))]
  linarith only [hc,mul_le_mul_of_nonneg_right ha (log_pos (by norm_num : (1:ℝ)<2)).le]

private theorem choice_bound {P h H : ℕ} {c K x : ℝ} (hp : 0 < P) (hh : 0 < h)
    (hc : 0 < c) (hk : 0 < K) (hx : P ≤ x)
    (hu : (P.totient:ℝ) ≤ c/(4*exp 1*(K+1))*P)
    (hv : (H:ℝ) ≤ K*h*x) :
    ((P.totient*(H/P+1)).choose h:ℝ) ≤ (c*x/4)^h := by
  have hx' := (Nat.cast_pos.mpr hp).trans_le hx
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  refine (choose_power _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  push_cast
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((H/P:ℕ):ℝ)+1))
    (by positivity : 0 ≤ exp 1/h)).trans ?_
  have ha : (P:ℝ) * ((H/P:ℕ)+1:ℝ) ≤ (K+1)*h*x := by
    have hb : (P:ℝ)*((H/P:ℕ):ℝ) ≤ H := by exact_mod_cast Nat.mul_div_le H P
    linarith only [hb,hv,hx,mul_le_mul_of_nonneg_right hh' hx'.le]
  rw [mul_assoc (c/_)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ c/(4*exp 1*(K+1)))) (by positivity : 0 ≤ exp 1/h)).trans_eq
      (by field_simp)

private theorem wheel_loss {N h H M : ℕ} {ε : ℝ} (he : 0 < ε) (hh : 0 < h)
    (hn : 1 < N) (ha : (h:ℝ) ≤ ε/2*N)
    (hb : (allPrime (3*N):ℝ) ≤ 6*N*log N)
    (hc : 12/ε*h*log N ≤ (H:ℝ)+1)
    (hd : (N-M)*(H+1) ≤ h*(H+1)+h*allPrime (3*N)) :
    (1-ε)*N ≤ (M:ℝ) := by
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hu : (N:ℝ)*((H:ℝ)+1) ≤ M*((H:ℝ)+1) + h*((H:ℝ)+1) + h*(allPrime (3*N):ℝ) := by
    rw [Nat.sub_mul] at hd
    exact_mod_cast (show N*(H+1) ≤ M*(H+1) + h*(H+1)+h*allPrime (3*N) by omega)
  have hw : (h:ℝ)*(allPrime (3*N):ℝ) ≤ ε/2*N*((H:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg h)).trans (le_trans (le_of_eq (by
      field_simp; ring)) (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ε/2*N)))
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)+1 by positivity)
  linarith only [hu,hw,mul_le_mul_of_nonneg_right ha (show 0 ≤ (H:ℝ)+1 by positivity)]

theorem wheelWordUniform_proof : wheelWordUniform := by
  intro ε c he hc
  let K := 12/ε
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨P,hp,hu⟩ := small_wheel (by positivity : 0 < c/(4*exp 1*(K+1)))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨P*(4/log 2),by positivity,?_⟩
  filter_upwards [rankDepth_bound,prime_at_triple,eventually_gt_atTop P,hl.eventually_ge_atTop P]
    with N hL hb hn hx h h₀ hh ha
  change (P:ℝ) ≤ log N at hx
  have hN : 1 < N := by omega
  let H := ⌊K*h*log N⌋₊
  have hy := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  obtain ⟨I,hi,hi',hd,hs⟩ := wheelWordLaw_proof N (rankDepth N) h P H (by omega) hh hp hn
  refine ⟨I,hi,hi',wheel_loss he h₀ hN ha hb (Nat.lt_floor_add_one _).le hd,?_⟩
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  have hw := mul_le_mul_of_nonneg_left (rank_modulus_bound hN) (Nat.cast_nonneg P)
  rw [← mul_assoc] at hw
  exact mul_le_mul hw (choice_bound hp h₀ hc hk hx hu (Nat.floor_le (by positivity)))
    (by positivity) (by positivity)

theorem wheelWordLimit_proof : wheelWordLimit := by
  intro ε c he hc
  obtain ⟨C,hC,hu⟩ := wheelWordUniform_proof ε c he hc
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hu,hl.eventually_gt_atTop 1,hl.eventually_ge_atTop C]
    with N hN hx hz h hh ha hh'
  change 1 < log N at hx
  have h₀ : 0 < h := Nat.pos_of_ne_zero fun heq ↦ by
    rw [heq,pow_zero] at hh'
    exact not_lt.mpr hh' hx
  obtain ⟨I,hi,hi',hd,hs⟩ := hN h h₀ hh ha
  refine ⟨I,hi,hi',hd,hs.trans ?_⟩
  have hy := zero_lt_one.trans hx
  have hw : C*log N ≤ (4:ℝ)^h := by
    rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
    exact mul_le_mul ((show C ≤ log N from hz).trans hh') hh' hy.le (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (c*log N/4)^h)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

end RokickiConstant.GapCarry
