/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTuple

/-! # From selected prime sets to divisibility coefficients -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {B : Finset ℕ} {y r : ℕ}

theorem local_atom {p : ℕ} (hp : p.Prime) (i : ℕ) : localTerm p i = atom p i := by
  have hd : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [atom,moebius_apply_prime hp,ramanujan_prime hp,Nat.totient_prime hp,
    Nat.cast_sub hp.one_le,Nat.cast_one,localTerm]
  push_cast
  split <;> field_simp
  ring

theorem product_atom (hb : ∀ p ∈ B, Nat.Prime p) (i : ℕ) :
    ∏ p ∈ B, localTerm p i = atom (period B) i := by
  induction B using Finset.induction_on with
  | empty => simp [period]
  | @insert p B hp ih =>
    have hu := hb p (mem_insert_self ..)
    have hv (q) (hq : q ∈ B) := hb q (mem_insert_of_mem hq)
    have hc : p.Coprime (period B) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes hu (hv q hq)).mpr (fun he ↦ hp (he.symm ▸ hq))
    rw [prod_insert hp,show period (insert p B) = p * period B from prod_insert hp,
      atom_blocks hu.pos (period_squarefree hv).ne_zero.bot_lt hc,ih hv,local_atom hu]

theorem support_mem (hy : 1 ≤ y) (hr : r ∈ support y) : r ∈ moduli y := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
  have hsub := selected_sub hs
  have hh := period_squarefree (fun _ hp ↦ all_prime _ (hsub hp))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.ne_zero.bot_lt,
    ((supportLaw_proof y 20 hy).1 s hs).2⟩,hh⟩,prod_dvd_prod_of_subset _ _ _ hsub⟩

theorem test_atoms (y i : ℕ) : test y 20 i = ∑ r ∈ support y, atom r i := by
  rw [test_expand,support,sum_image part_unique]
  exact sum_congr rfl fun _ hs ↦ product_atom (fun _ hp ↦ all_prime _ (selected_sub hs hp)) i

theorem collect_divisors (hy : 1 ≤ y) (i : ℕ) :
    test y 20 i = ∑ d ∈ moduli y, divWeight y d * (if d ∣ i then 1 else 0) := by
  rw [test_atoms]
  simp only [divWeight,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := moduli y)]
  refine sum_congr rfl fun r hr ↦ ?_
  have h := support_mem hy hr
  have h₁ := member_mod h
  rw [← sum_filter]
  have he : (moduli y).filter (· ∣ r) = r.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2,h₁.1.ne'⟩,fun hd ↦ ⟨mem_filter.mpr
      ⟨sf_down (mem_filter.mp h).1 hd.1,hd.1.trans h₁.2.2.2⟩,hd.1⟩⟩
  rw [he,atom,ramanujan,mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [beta_eq h₁.2.2.1 (Nat.dvd_of_mem_divisors hd)]
  split <;> simp

end RokickiConstant.MarkedMoments.Lag.Band
