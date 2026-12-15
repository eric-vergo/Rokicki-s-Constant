/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagFactors

/-! # Multiplication laws for both sides of the reduced-residue identity -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

private theorem density_blocks {m n r s : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hc : (m*n).Coprime (r*s)) (a b h : ℕ) :
    jointDensity a b h (m*r) (n*s) = jointDensity a b h m n * jointDensity a b h r s := by
  have hd : (m.gcd n).Coprime (r.gcd s) :=
    (hc.of_dvd_left ((Nat.gcd_dvd_left ..).trans (dvd_mul_right _ _))).of_dvd_right
      ((Nat.gcd_dvd_left ..).trans (dvd_mul_right _ _))
  simp only [jointDensity,Nat.coprime_mul_iff_left,gcd_blocks hc,divides_both hd,
    lcm_blocks hm hr hc,Nat.totient_mul (lcm_coprime hc),Nat.cast_mul,one_div,mul_inv]
  split_ifs <;> first | tauto | simp_all

private noncomputable def summand (a b h d e : ℕ) :=
  ((μ d:ℝ) * d) * ((μ e:ℝ) * e) * jointDensity a b h d e

private theorem summand_blocks {m n r s : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hc : (m*n).Coprime (r*s)) (a b h : ℕ) :
    summand a b h (m*r) (n*s) = summand a b h m n * summand a b h r s := by
  unfold summand
  rw [density_blocks hm hr hc]
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hc
  rw [isMultiplicative_moebius.2 hc.1.1,isMultiplicative_moebius.2 hc.2.2]
  push_cast
  ring

theorem product_blocks {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hc : (m*n).Coprime (r*s)) (a b h : ℕ) :
    unitProduct a b h (m*r) (n*s) = unitProduct a b h m n * unitProduct a b h r s := by
  have hmr : m.Coprime r := (hc.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..)
  have hns : n.Coprime s := (hc.of_dvd_left (dvd_mul_left ..)).of_dvd_right (dvd_mul_left ..)
  unfold unitProduct
  rw [Nat.totient_mul hmr,Nat.totient_mul hns,Nat.cast_mul,Nat.cast_mul,
    div_mul_div_comm,div_mul_div_comm]
  congr 2
  rw [sum_divisors_blocks hm hr hmr,sum_mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  refine sum_congr rfl fun u hu ↦ ?_
  rw [sum_divisors_blocks hn hs hns,sum_mul_sum]
  refine sum_congr rfl fun e he ↦ sum_congr rfl fun v hv ↦ ?_
  have h₁ := Nat.mul_dvd_mul (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
  have h₂ := Nat.mul_dvd_mul (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1
  exact summand_blocks (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hu)
    ((hc.of_dvd_left h₁).of_dvd_right h₂) a b h

noncomputable def expanded (a b h r s : ℕ) :=
  ∑ t ∈ (r.gcd s).divisors, unitTerm a b h t (r/t) (s/t)

theorem expanded_blocks {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hc : (m*n).Coprime (r*s)) (a b h : ℕ) :
    expanded a b h (m*r) (n*s) = expanded a b h m n * expanded a b h r s := by
  have hd : (m.gcd n).Coprime (r.gcd s) :=
    (hc.of_dvd_left ((Nat.gcd_dvd_left ..).trans (dvd_mul_right _ _))).of_dvd_right
      ((Nat.gcd_dvd_left ..).trans (dvd_mul_right _ _))
  unfold expanded
  rw [gcd_blocks hc,sum_divisors_blocks (Nat.gcd_pos_of_pos_left _ hm)
    (Nat.gcd_pos_of_pos_left _ hr) hd,sum_mul_sum]
  refine sum_congr rfl fun d hd' ↦ sum_congr rfl fun e he' ↦ ?_
  obtain ⟨hdm,hdn⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd').1
  obtain ⟨her,hes⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp he').1
  have hdp := Nat.pos_of_mem_divisors hd'
  have hep := Nat.pos_of_mem_divisors he'
  have hde := (hd.of_dvd_left (Nat.mem_divisors.mp hd').1).of_dvd_right (Nat.mem_divisors.mp he').1
  have hc' := (hc.of_dvd_left (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hdm)
    (Nat.div_dvd_of_dvd hdn))).of_dvd_right (Nat.mul_dvd_mul
    (Nat.div_dvd_of_dvd her) (Nat.div_dvd_of_dvd hes))
  have hm' := Nat.div_pos (Nat.le_of_dvd hm hdm) hdp
  have hr' := Nat.div_pos (Nat.le_of_dvd hr her) hep
  have hn' := Nat.div_pos (Nat.le_of_dvd hn hdn) hdp
  have hs' := Nat.div_pos (Nat.le_of_dvd hs hes) hep
  rw [Nat.mul_div_mul_comm hdm her,Nat.mul_div_mul_comm hdn hes]
  unfold unitTerm
  rw [ramanujan_blocks hdp hep hde,Nat.totient_mul hde,lcm_blocks hm' hr' hc',
    isMultiplicative_moebius.2 (lcm_coprime hc'),Nat.totient_mul (lcm_coprime hc')]
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hc'
  rw [atom_blocks hm' hr' hc'.1.1,atom_blocks hn' hs' hc'.2.2]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,mul_pow]
  ring

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.product_blocks
#print axioms RokickiConstant.MarkedMoments.Lag.expanded_blocks
