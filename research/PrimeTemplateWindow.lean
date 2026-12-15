/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets
import research.PrimeLagEvenTransfer

/-! # Charging arbitrary bounded errors to prime windows -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Band

noncomputable def mass (n H : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  ∑ i ∈ window n H x, g i

theorem mass_sum (n H : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ range (oddPrime (2*n) + H), mass n H g x =
      H * ∑ i ∈ Ico n (2*n), g i := by
  have he (x : ℕ) : mass n H g x =
      ∑ i ∈ Ico n (2*n), if i ∈ window n H x then g i else 0 := by
    rw [← sum_filter]
    have hu : (Ico n (2*n)).filter (fun i ↦ i ∈ window n H x) = window n H x := by
      ext i
      simp only [window,mem_filter,and_self_left]
    rw [hu,mass]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i hi ↦ pulse_sum n H i hi _

variable {n P : ℕ} {m : ℝ} {f : ℕ → ℝ}

private theorem window_lead (hb : budget n P m f) (H x : ℕ) :
    |shellLead n H x| ≤ ((4*P:ℕ):ℝ) + mass n H (fun i ↦ f i + |m|) x := by
  rw [lead_eq,mass]
  by_cases he : (window n H x).Nonempty
  · obtain ⟨a,b,ha,hab,hb',he⟩ := window_interval he
    have h := hb.2.2 a b ha hab hb'
    rw [sum_sub_distrib] at h
    rw [he,sum_add_distrib]
    have h₁ := abs_sum_le_sum_abs (fun _ ↦ m) (Ico a b)
    have h₂ := abs_sub_le (∑ i ∈ Ico a b, raceSign i) (∑ _i ∈ Ico a b, m) 0
    rw [sub_zero,sub_zero] at h₂
    push_cast
    linarith only [h,h₁,h₂]
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem weighted_projection (hb : budget n P m f) (H : ℕ) (T : ℕ → ℝ) :
    projection n H T ≤ ((oddPrime (2*n):ℝ) + H) * ((4*P:ℕ):ℝ)^2 +
      2 * ∑ x ∈ range (oddPrime (2*n) + H), mass n H (fun i ↦ f i + |m|) x * |T x| := by
  rw [show ((oddPrime (2*n):ℝ) + H) * ((4*P:ℕ):ℝ)^2 =
      ∑ _x ∈ range (oddPrime (2*n) + H), ((4*P:ℕ):ℝ)^2 by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add],mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have h := (le_abs_self (shellLead n H x * T x)).trans ((abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_right (window_lead hb H x) (abs_nonneg _)))
  have hv := sq_nonneg (((4*P:ℕ):ℝ) - |T x|)
  rw [sub_sq,sq_abs] at hv
  linarith only [h,hv]

private theorem clip {r : ℕ} (hr : 1 ≤ r) {L F W : ℝ} (hl : 0 < L) (hf : 0 ≤ F)
    (hw : F ≤ 3*W) (x : ℝ) : F * |x| ≤ L * F + 3 * (W * x^(2*r)) / L^(2*r-1) := by
  have hw' : 0 ≤ W := by linarith
  have hs : |x|^(2*r) = x^(2*r) := by rw [pow_mul,sq_abs,pow_mul]
  rw [← hs]
  rcases le_total |x| L with hx|hx
  · exact (mul_comm F _).le.trans ((mul_le_mul_of_nonneg_right hx hf).trans
      (le_add_of_nonneg_right (by positivity)))
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ 3*W * |x| * |x|^(2*r-1) := by gcongr
    _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*r)];ring

theorem clip_sum (hb : budget n P m f) {r : ℕ} (hr : 1 ≤ r)
    {L : ℝ} (hl : 0 < L) (H : ℕ) (T : ℕ → ℝ) :
    ∑ x ∈ range (oddPrime (2*n) + H), mass n H (fun i ↦ f i + |m|) x * |T x| ≤
      L * (H * ∑ i ∈ Ico n (2*n), (f i + |m|)) +
        3 * weightedEven r n H T / L^(2*r-1) := by
  rw [← mass_sum,weightedEven,mul_sum,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ clip hr hl ?_ ?_ _
  · exact sum_nonneg fun i _ ↦ add_nonneg (hb.2.1 i).1 (abs_nonneg _)
  · refine (sum_le_card_nsmul _ _ 3 (fun i _ ↦ ?_)).trans_eq ?_
    · linarith only [(hb.2.1 i).2,hb.1]
    rw [nsmul_eq_mul,mul_comm]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.clip_sum
