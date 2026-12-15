/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagShared

/-! # Factoring the two shifted divisor expansions over coprime blocks -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

theorem sum_divisors_blocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (f : ℕ → ℝ) :
    ∑ d ∈ (m*n).divisors, f d = ∑ u ∈ m.divisors, ∑ v ∈ n.divisors, f (u*v) := by
  symm
  rw [← sum_product']
  refine sum_nbij (fun (u,v) ↦ u*v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hu).1
      (Nat.mem_divisors.mp hv).1,(Nat.mul_pos hm hn).ne'⟩
  · rintro ⟨u,v⟩ h ⟨r,s⟩ h' he
    simp only [mem_coe,mem_product,Nat.mem_divisors] at h h'
    change u*v = r*s at he
    have hu : u = r := Nat.dvd_antisymm
      (((hc.of_dvd_left h.1.1).of_dvd_right h'.2.1).dvd_of_dvd_mul_right
        (he ▸ dvd_mul_right u v))
      (((hc.of_dvd_left h'.1.1).of_dvd_right h.2.1).dvd_of_dvd_mul_right
        (he.symm ▸ dvd_mul_right r s))
    subst r
    have hp := Nat.pos_of_dvd_of_pos h.1.1 hm
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp he)
  · intro d hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv,hn.ne'⟩⟩,he.symm⟩

theorem gcd_blocks {m n r s : ℕ} (hc : (m*n).Coprime (r*s)) :
    (m*r).gcd (n*s) = m.gcd n * r.gcd s := by
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hc
  rw [hc.2.2.gcd_mul,hc.1.2.symm.gcd_mul_right_cancel,hc.2.1.gcd_mul_left_cancel]

theorem lcm_blocks {m n r s : ℕ} (hm : 0 < m) (hr : 0 < r) (hc : (m*n).Coprime (r*s)) :
    (m*r).lcm (n*s) = m.lcm n * r.lcm s := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (n*s) (Nat.mul_pos hm hr))
  rw [Nat.gcd_mul_lcm,gcd_blocks hc,mul_mul_mul_comm (m.gcd n),Nat.gcd_mul_lcm,
    Nat.gcd_mul_lcm,mul_mul_mul_comm]

private theorem lcm_dvd_mul (m n : ℕ) : m.lcm n ∣ m*n :=
  Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

theorem lcm_coprime {m n r s : ℕ} (hc : (m*n).Coprime (r*s)) :
    (m.lcm n).Coprime (r.lcm s) :=
  (hc.of_dvd_left (lcm_dvd_mul ..)).of_dvd_right (lcm_dvd_mul ..)

theorem divides_both {d e : ℕ} (hc : d.Coprime e) (h : ℕ) :
    d*e ∣ h ↔ d ∣ h ∧ e ∣ h :=
  ⟨fun ht ↦ ⟨dvd_of_mul_right_dvd ht,dvd_of_mul_left_dvd ht⟩,
    fun ht ↦ hc.mul_dvd_of_dvd_of_dvd ht.1 ht.2⟩

theorem ramanujan_blocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (a : ℕ) :
    ramanujan (m*n) a = ramanujan m a * ramanujan n a := by
  rw [ramanujan,ramanujan,ramanujan,sum_divisors_blocks hm hn hc,sum_mul]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  have h₁ := (Nat.mem_divisors.mp hd).1
  have h₂ := (Nat.mem_divisors.mp he).1
  have hu := hc.of_dvd_left (Nat.div_dvd_of_dvd h₁)
  simp only [divides_both ((hc.of_dvd_left h₁).of_dvd_right h₂),Nat.mul_div_mul_comm h₁ h₂,
    isMultiplicative_moebius.2 (hu.of_dvd_right (Nat.div_dvd_of_dvd h₂))]
  push_cast
  split_ifs <;> first | tauto | ring

theorem atom_blocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (a : ℕ) :
    atom (m*n) a = atom m a * atom n a := by
  unfold atom
  rw [isMultiplicative_moebius.2 hc,Nat.totient_mul hc,ramanujan_blocks hm hn hc]
  push_cast
  rw [← div_mul_div_comm]
  ring

end RokickiConstant.MarkedMoments.Lag
