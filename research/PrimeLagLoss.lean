/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPowerTargets
import Mathlib.Analysis.PSeries

/-! # Fixed moments of the divisor loss by multiplication of divisor sums -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

theorem loss_nonneg (d : ℕ) : 0 ≤ tripleLoss d := by
  unfold tripleLoss
  positivity

theorem loss_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripleLoss (a*b) ≤ tripleLoss a * tripleLoss b := by
  let S := a.divisors ×ˢ b.divisors
  let f (n : ℕ) := 1 / (n:ℝ)^(3/4:ℝ)
  let g (z : ℕ × ℕ) := z.1*z.2
  have hs : (a*b).divisors ⊆ S.image g := by
    intro n hn
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hn).1
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv,hb.ne'⟩⟩,rfl⟩
  have hf (n) : 0 ≤ f n := by unfold f; positivity
  calc
    _ ≤ ∑ n ∈ S.image g, f n := sum_le_sum_of_subset_of_nonneg hs (fun n _ _ ↦ hf n)
    _ ≤ ∑ z ∈ S, f (g z) := sum_image_le_of_nonneg (fun n _ ↦ hf n)
    _ = _ := by
      rw [sum_product, tripleLoss, tripleLoss, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [f,g,Real.mul_rpow,mul_comm]

private theorem factor_sum (H : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Ioc 0 H, ∑ d ∈ n.divisors, f n d =
      ∑ d ∈ Ioc 0 H, ∑ e ∈ Ioc 0 (H/d), f (d*e) d := by
  symm
  rw [sum_sigma' (σ := fun _ ↦ ℕ),sum_sigma' (σ := fun _ ↦ ℕ)]
  refine sum_bij (fun z _ ↦ ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨d,e⟩ h
    simp only [mem_sigma,mem_Ioc] at h ⊢
    have hp := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨hp,(Nat.le_div_iff_mul_le h.1.1).mp h.2.2 |>.trans' (Nat.mul_comm _ _).le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
  · rintro ⟨d,e⟩ h ⟨u,v⟩ _ he
    have hd := (mem_Ioc.mp (mem_sigma.mp h).1).1
    obtain rfl : d = u := congrArg (fun z ↦ z.2) he
    have hmul : d*e = d*v := congrArg Sigma.fst he
    rw [Nat.eq_of_mul_eq_mul_left hd hmul]
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    obtain ⟨hp,hb⟩ := mem_Ioc.mp hn
    have hdiv := (Nat.mem_divisors.mp hd).1
    have h₀ := Nat.pos_of_mem_divisors hd
    have hd' := Nat.le_of_dvd hp hdiv
    refine ⟨⟨d,n/d⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h₀,hd'.trans hb⟩,
      mem_Ioc.mpr ⟨Nat.div_pos hd' h₀,Nat.div_le_div_right hb⟩⟩,?_⟩
    simp only [Nat.mul_div_cancel' hdiv]

private noncomputable def weighted (k d : ℕ) := tripleLoss d ^ k / (d:ℝ)^(7/4:ℝ)

private theorem weighted_nonneg (k d : ℕ) : 0 ≤ weighted k d :=
  div_nonneg (pow_nonneg (loss_nonneg d) _) (by positivity)

private theorem weighted_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∑ d ∈ Ioc 0 H, weighted k d ≤ C := by
  induction k with
  | zero =>
    have hs : Summable (weighted 0) := by
      unfold weighted
      simp only [pow_zero]
      exact Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine ⟨(∑' d, weighted 0 d)+1,add_pos_of_nonneg_of_pos (tsum_nonneg (weighted_nonneg 0)) one_pos,?_⟩
    exact fun H ↦ (hs.sum_le_tsum _ (fun _ _ ↦ weighted_nonneg ..)).trans
      (le_add_of_nonneg_right zero_le_one)
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨C*C,by positivity,fun H ↦ ?_⟩
    have he (n) : weighted (k+1) n = ∑ d ∈ n.divisors, weighted k n / (d:ℝ)^(3/4:ℝ) := by
      rw [weighted,pow_succ]
      simp only [weighted,tripleLoss]
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun d _ ↦ by ring
    simp_rw [he]
    rw [factor_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h H) hC.le)
    rw [sum_mul]
    refine sum_le_sum fun d hd ↦ ?_
    have hp := (mem_Ioc.mp hd).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (H/d)) (weighted_nonneg k d))
    rw [mul_sum]
    refine sum_le_sum fun e he' ↦ ?_
    have h₁ : (1:ℝ) ≤ (d:ℝ)^(3/4:ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
    refine (div_le_self (weighted_nonneg k _) h₁).trans ?_
    unfold weighted
    rw [div_mul_div_comm,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),← mul_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (loss_nonneg _) (loss_mul hp (mem_Ioc.mp he').1) _) (by positivity)

theorem lossMoments_proof : lossMoments := by
  intro k
  induction k with
  | zero => exact ⟨1,one_pos,fun H ↦ by simp⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,hw⟩ := weighted_bound k
    refine ⟨D*C,by positivity,fun H ↦ ?_⟩
    have he (n) : tripleLoss n^(k+1) =
        ∑ d ∈ n.divisors, tripleLoss n ^ k / (d:ℝ)^(3/4:ℝ) := by
      rw [pow_succ]
      simp only [tripleLoss,mul_sum,mul_one_div]
    simp_rw [he]
    rw [factor_sum,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw H) (by positivity : 0 ≤ C * H))
    rw [sum_mul]
    refine sum_le_sum fun d hd ↦ ?_
    have hp := (mem_Ioc.mp hd).1
    have h₀ := loss_nonneg d
    let w := tripleLoss d ^ k / (d:ℝ)^(3/4:ℝ)
    have hw' : 0 ≤ w := by unfold w; positivity
    calc
      _ ≤ w * ∑ e ∈ Ioc 0 (H/d), tripleLoss e ^ k := by
        rw [mul_sum]
        refine sum_le_sum fun e he' ↦ ?_
        unfold w
        rw [div_mul_eq_mul_div,← mul_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (loss_nonneg _) (loss_mul hp (mem_Ioc.mp he').1) _) (by positivity)
      _ ≤ w * (C * ((H:ℝ)/d)) := by
        refine mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)) hw'
        exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self H d)
      _ = _ := by
        unfold w weighted
        rw [show (7/4:ℝ)=3/4+1 by norm_num,Real.rpow_add (by positivity : 0 < (d:ℝ)),Real.rpow_one]
        ring

end RokickiConstant.PrimeTupleSelberg
#print axioms RokickiConstant.PrimeTupleSelberg.lossMoments_proof
