/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothPacking

/-! # The uniform double logarithm bound for a fixed saving exponent -/

open Finset Real
namespace RokickiConstant.MixedPower

private theorem packing_threshold {B D η : ℝ} {s M : ℕ} (hb : 2 ≤ B)
    (hη : 0 < η) (hm : (s:ℝ) + 2 ≤ M * η) (hd : B^M ≤ D) :
    1/D^η ≤ 1/(2*B^(s+1)) := by
  have hB : 1 < B := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ B * B^(s+1) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = B^(s+2) := (pow_succ' B (s+1)).symm
    _ ≤ B^((M:ℝ)*η) := by
      rw [← rpow_natCast B (s+2)]
      exact rpow_le_rpow_of_exponent_le hB.le (by push_cast; linarith)
    _ ≤ D^η := by
      rw [rpow_natCast_mul (by positivity)]
      exact rpow_le_rpow (by positivity) hd hη.le

private theorem shell_exists {M : ℕ} (hm : 0 < M) {r : ℝ} (hr : 1 < r)
    (hr' : (M:ℝ)*r = M+1) {d : ℝ} (hd : exp M ≤ d) :
    ∃ i : ℕ, exp (r^i)^M ≤ d ∧ d < exp (r^i)^(M+1) ∧ (i:ℝ) ≤ log (log d) / log r := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hd' := (exp_pos _).trans_le hd
  have hlog := (le_log_iff_exp_le hd').mpr hd
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near
    (show 1 ≤ log d / M from (one_le_div (by positivity)).mpr hlog) hr
  have hlo := (le_div_iff₀ (by positivity)).mp hi
  have hhi := (div_lt_iff₀ (by positivity)).mp hj
  refine ⟨i, (log_le_log_iff (by positivity) hd').mp ?_,
    (log_lt_log_iff hd' (by positivity)).mp ?_, (le_div_iff₀ (log_pos hr)).mpr ?_⟩
  · rw [log_pow, log_exp, mul_comm]
    exact hlo
  · rw [log_pow, log_exp, Nat.cast_add, Nat.cast_one, ← hr']
    rw [pow_succ] at hhi
    linarith only [hhi]
  · rw [← log_pow]
    exact log_le_log (by positivity) ((le_mul_of_one_le_right (by positivity) hm').trans hlo)

theorem smoothCountLaw_proof : smoothCountLaw := by
  classical
  intro S hS η hη
  obtain ⟨M,hM⟩ := exists_nat_gt (((S.card:ℝ) + 2) / η)
  have hm : 0 < M := by exact_mod_cast (show (0:ℝ) < M from lt_trans (by positivity) hM)
  have hm' : (0:ℝ) < M := by positivity
  let r : ℝ := (M+1) / (M:ℝ)
  have hr : 1 < r := (one_lt_div hm').mpr (by linarith)
  have hr' : (M:ℝ) * r = M+1 := by unfold r; field_simp
  have hlog := log_pos hr
  have h₃ : 0 < log (log 3) :=
    log_pos ((lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).mpr (by linarith [exp_one_lt_d9]))
  obtain ⟨N,hN⟩ := exists_nat_gt (exp M)
  let K := N*N + (2*M+1)^S.card
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K * (2/log (log 3) + 1/log r), by positivity, ?_⟩
  intro x X hX F hF
  have hx : log (log 3) ≤ log (log X) :=
    log_le_log (log_pos (by norm_num)) (log_le_log (by norm_num) hX)
  let L := log (log X) / log r
  have hL : 0 ≤ L := div_nonneg (h₃.le.trans hx) hlog.le
  have hs : ∀ d : ℕ, ∃ j : ℕ, (j = 0 ∧ (d:ℝ) < exp M) ∨
      ∃ i : ℕ, j = i+1 ∧ exp (r^i)^M ≤ d ∧ (d:ℝ) < exp (r^i)^(M+1) ∧
        (i:ℝ) ≤ log (log d) / log r := by
    intro d
    rcases lt_or_ge (d:ℝ) (exp M) with hd|hd
    · exact ⟨0, Or.inl ⟨rfl,hd⟩⟩
    obtain ⟨i,hi⟩ := shell_exists hm hr hr' hd
    exact ⟨i+1, Or.inr ⟨i,rfl,hi⟩⟩
  choose j hj using hs
  have hcard : F.card ≤ K * (⌊L⌋₊ + 2) := by
    rw [← card_range (⌊L⌋₊ + 2)]
    apply card_le_mul_card_image_of_maps_to (f := fun w : ℕ × ℕ ↦ j w.2)
    · intro w hw
      rw [mem_range]
      rcases hj w.2 with ⟨hz,_⟩|⟨i,hi,hd,_,hb⟩
      · omega
      have h₀ : 1 < (w.2:ℝ) :=
        (one_lt_pow₀ (one_lt_exp_iff.mpr (by positivity : 0 < r^i)) hm.ne').trans_le hd
      have hle : i ≤ ⌊L⌋₊ := Nat.le_floor (hb.trans (div_le_div_of_nonneg_right
        (log_le_log (log_pos h₀) (log_le_log (by linarith) (hF w hw).2.1)) hlog.le))
      omega
    · rintro (_|i) _
      · apply le_trans _ (Nat.le_add_right (N*N) _)
        rw [← card_range N, ← card_product]
        apply card_le_card
        intro w hw
        obtain ⟨hw,hj₀⟩ := mem_filter.mp hw
        have hd : w.2 < N := by
          rcases hj w.2 with ⟨_,hd⟩|⟨i,hi,_⟩
          · exact_mod_cast hd.trans hN
          omega
        exact mem_product.mpr ⟨mem_range.mpr ((hF w hw).1.2.1.trans_lt hd), mem_range.mpr hd⟩
      · apply le_trans _ (Nat.le_add_left ((2*M+1)^S.card) _)
        have hb : 2 ≤ exp (r^i) :=
          (by linarith [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1).trans
            (exp_le_exp.mpr (one_le_pow₀ hr.le))
        apply smoothPackingLaw_proof S hS x (exp (r^i)) (by linarith) M
        intro w hw
        obtain ⟨hw,hj₀⟩ := mem_filter.mp hw
        rcases hj w.2 with ⟨hz,_⟩|⟨l,hl,hd,hd',_⟩
        · omega
        have : l = i := by omega
        subst l
        exact ⟨(hF w hw).1, hd, hd', (hF w hw).2.2.trans
          (packing_threshold hb hη ((div_lt_iff₀ hη).mp hM).le hd)⟩
  have hc : (F.card:ℝ) ≤ (K:ℝ) * ((⌊L⌋₊:ℝ)+2) := by exact_mod_cast hcard
  refine hc.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul, div_mul_eq_mul_div, one_div, inv_mul_eq_div]
  have : 2 ≤ 2 * log (log X) / log (log 3) := (le_div_iff₀ h₃).mpr (by linarith)
  linarith [show (⌊L⌋₊:ℝ) ≤ log (log X)/log r from Nat.floor_le hL]

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.smoothCountLaw_proof
