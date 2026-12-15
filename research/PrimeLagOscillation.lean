/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTurn
import research.PrimeLagAtom

/-! # The off-diagonal test has only two visible divisor costs -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

theorem squarefree_dvd {d m : ℕ} (hm : Squarefree m) (hd : d ∣ m) : Squarefree d :=
  fun x hx ↦ hm x (hx.trans hd)

theorem abs_mu {d : ℕ} (hd : Squarefree d) : |(μ d:ℝ)| = 1 := by
  rw [moebius_apply_of_squarefree hd]
  simp

private theorem coefficient {d m : ℕ} (hm : Squarefree m) (hd : d ∣ m) :
    |(d:ℝ)*μ (m/d)| = d := by
  rw [abs_mul,abs_mu (squarefree_dvd hm (Nat.div_dvd_of_dvd hd)),mul_one,
    abs_of_nonneg (Nat.cast_nonneg _)]

private theorem visible_expansion {h H : ℕ} (hp : 0 < h) (hb : h ≤ H) (m : ℕ) :
    ramanujan m h =
      ∑ d ∈ m.divisors.filter (· ≤ H), if d ∣ h then (d:ℝ) * μ (m/d) else 0 := by
  symm
  refine sum_subset (filter_subset _ _) fun d hd h ↦ ?_
  exact if_neg fun h' ↦ h (mem_filter.mpr ⟨hd,(Nat.le_of_dvd hp h').trans hb⟩)

theorem visible_nonneg (H n : ℕ) : 0 ≤ visible H n := sum_nonneg fun _ _ ↦ by positivity

theorem visible_eq (H n : ℕ) : visible H n = ∑ d ∈ n.divisors.filter (· ≤ H), (d:ℝ) := by
  rw [visible,sum_filter]

theorem ramanujan_turn {a H t v : ℕ} (ht : Squarefree t) (hv : Squarefree v)
    (ha : 0 < a) (hh : a ≤ H) :
    |∑ b ∈ (Ioc 0 H).erase a, turnRe b * ramanujan t (Nat.dist a b) * ramanujan v b| ≤
      5 * visible H t * visible H v := by
  let S := (Ioc 0 H).erase a
  let f (k j b : ℕ) := if j ∣ b ∧ k ∣ Nat.dist a b then turnRe b else 0
  have he (b) (hb : b ∈ S) :
      turnRe b * ramanujan t (Nat.dist a b) * ramanujan v b =
        ∑ k ∈ t.divisors.filter (· ≤ H), ∑ j ∈ v.divisors.filter (· ≤ H),
          ((k:ℝ)*μ (t/k)) * ((j:ℝ)*μ (v/j)) * f k j b := by
    obtain ⟨hn,hb⟩ := mem_erase.mp hb
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hb
    have hd : 0 < Nat.dist a b := Nat.pos_of_ne_zero fun hz ↦ hn (Nat.eq_of_dist_eq_zero hz).symm
    have hs : Nat.dist a b ≤ H := by unfold Nat.dist; omega
    rw [visible_expansion hd hs,visible_expansion hp hu]
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul_sum]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
    unfold f
    split_ifs <;> first | tauto | ring
  rw [sum_congr rfl he,sum_comm,visible_eq,visible_eq]
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk ↦ ?_)
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj ↦ ?_)
  have hk' := Nat.dvd_of_mem_divisors (mem_filter.mp hk).1
  have hj' := Nat.dvd_of_mem_divisors (mem_filter.mp hj).1
  rw [← mul_sum,abs_mul,abs_mul,coefficient ht hk',coefficient hv hj']
  exact (mul_le_mul_of_nonneg_left (progressionTurnLaw_proof a H j k
    (squarefree_dvd hv hj') (squarefree_dvd ht hk')) (by positivity)).trans_eq (by ring)

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.ramanujan_turn
