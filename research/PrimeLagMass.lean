/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPartial

/-! # Harmonic bounds for the visible divisors and bounded means of gcd factors -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

theorem sum_injection {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (i : α → β)
    (hi : ∀ a ∈ s, i a ∈ t) (hj : Set.InjOn i s)
    (hg : ∀ b ∈ t, 0 ≤ g b) (hf : ∀ a ∈ s, f a ≤ g (i a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  have h : s.image i ⊆ t := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact hi a ha
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h fun b hb _ ↦ hg b hb)
  rw [sum_image hj]
  exact sum_le_sum hf

private theorem multiple_sum (X k j d : ℕ) (hd : 0 < d) :
    ∑ n ∈ Ioc 0 X, tripleLoss n^k * (if d ∣ n then (d:ℝ)^j else 0) / (n:ℝ)^(j+1) ≤
      tripleLoss d^k / d * ∑ e ∈ Ioc 0 X, tripleLoss e^k / (e:ℝ)^(j+1) := by
  simp only [mul_ite,mul_zero,ite_div,zero_div,← sum_filter]
  rw [mul_sum]
  refine sum_injection (fun n ↦ n/d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    have h₀ := (mem_Ioc.mp hn).1
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₀ h) hd,
      (Nat.div_le_self ..).trans (mem_Ioc.mp hn).2⟩
  · intro n hn m hm he
    exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
  · intro n _
    have := loss_nonneg d
    have := loss_nonneg n
    positivity
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨e,rfl⟩ := h
    have he := Nat.pos_of_mul_pos_left (mem_Ioc.mp hn).1
    rw [Nat.mul_div_cancel_left _ hd]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (loss_nonneg _) (loss_mul hd he) k) (by positivity)) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,mul_pow,mul_pow,pow_succ (d:ℝ)]
    field_simp

theorem selected_mass (X k j : ℕ) (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    ∑ n ∈ Ioc 0 X, tripleLoss n^k *
      (∑ d ∈ s, if d ∣ n then (d:ℝ)^j else 0) / (n:ℝ)^(j+1) ≤
      (∑ d ∈ s, tripleLoss d^k / d) * ∑ e ∈ Ioc 0 X, tripleLoss e^k / (e:ℝ)^(j+1) := by
  rw [sum_mul]
  simp_rw [mul_sum,sum_div]
  rw [sum_comm]
  exact sum_le_sum fun d hd ↦ by simpa only [mul_sum] using multiple_sum X k j d (hs d hd)

theorem visible_mass_eq (H n : ℕ) (hn : 0 < n) :
    visible H n = ∑ d ∈ Ioc 0 H, if d ∣ n then (d:ℝ)^1 else 0 := by
  unfold visible
  rw [← sum_filter,← sum_filter]
  simp only [pow_one]
  congr 1
  ext d
  simp only [mem_filter,Nat.mem_divisors,mem_Ioc,hn.ne',ne_eq,not_false_eq_true,and_true]
  exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,h.2⟩,h.1⟩,fun h ↦ ⟨h.2,h.1.2⟩⟩

theorem visibleMassLaw_proof : visibleMassLaw := by
  intro k
  obtain ⟨C,hc,h⟩ := loss_harmonic k
  obtain ⟨D,hd,h'⟩ := loss_square k
  refine ⟨C*D,by positivity,fun H X ↦ ?_⟩
  refine le_trans ?_ ((selected_mass X k 1 (Ioc 0 H) (fun _ hi ↦ (mem_Ioc.mp hi).1)).trans ?_)
  · exact le_of_eq (sum_congr rfl fun n hn ↦ by rw [visible_mass_eq H n (mem_Ioc.mp hn).1])
  · rw [mul_right_comm C]
    refine mul_le_mul (h H) (h' X 1 one_pos) ?_ ?_
    · exact sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg (loss_nonneg _) _) (by positivity)
    exact (sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg (loss_nonneg _) _) (by positivity)).trans (h H)

theorem loss_dvd {d a : ℕ} (ha : 0 < a) (hd : d ∣ a) : tripleLoss d ≤ tripleLoss a := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  exact fun i hi ↦ Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans hd,ha.ne'⟩

theorem loss_divisor_bound (k : ℕ) {a : ℕ} (ha : 0 < a) :
    ∑ d ∈ a.divisors, tripleLoss d^k / d ≤ tripleLoss a^(k+1) := by
  rw [pow_succ]
  nth_rw 2 [tripleLoss]
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  rw [← div_eq_mul_one_div]
  have hp := Nat.pos_of_mem_divisors hd
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (loss_nonneg _) (loss_dvd ha
    (Nat.dvd_of_mem_divisors hd)) k) (Nat.cast_nonneg d)).trans
    (div_le_div_of_nonneg_left (pow_nonneg (loss_nonneg _) _) (by positivity)
      ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hp : 1 ≤ (d:ℝ))
        (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (rpow_one _)))

theorem gcdMassLaw_proof : gcdMassLaw := by
  intro k j hj
  obtain ⟨C,hc,h⟩ := loss_square k
  refine ⟨C,hc,fun X a ha ↦ ?_⟩
  refine le_trans ?_ ((selected_mass X k j a.divisors
    (fun _ hd ↦ Nat.pos_of_mem_divisors hd)).trans ?_)
  · refine sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (loss_nonneg _) _)) (by positivity)
    refine le_trans ?_ (single_le_sum (a := n.gcd a) (fun _ _ ↦ by positivity)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,ha.ne'⟩))
    rw [if_pos (Nat.gcd_dvd_left ..)]
  rw [mul_comm C]
  exact mul_le_mul (loss_divisor_bound k ha) (h X j hj)
    (sum_nonneg fun _ _ ↦ div_nonneg (pow_nonneg (loss_nonneg _) _) (by positivity))
    (pow_nonneg (loss_nonneg _) _)

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.visibleMassLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.gcdMassLaw_proof
