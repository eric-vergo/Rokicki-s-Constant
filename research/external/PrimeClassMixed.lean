/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassAtom

/-! # Off-diagonal projection for periodic signs -/

open Finset Real
namespace RokickiConstant.PrimeClass

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem periodic_value {w : ℕ → ℝ} (hw : Function.Periodic w q)
    {p a : ℕ} (he : p ≡ a [MOD q]) : w p = w a := by
  have hu (k : ℕ) : w k = w (k % q) := by
    have h := hw.nat_mul (k/q) (k%q)
    rwa [Nat.cast_id,Nat.mul_comm (k/q),Nat.mod_add_div] at h
  exact (hu p).trans ((congrArg w he).trans (hu a).symm)

private theorem split_classes (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Ico n (2*n), f k =
      ∑ a ∈ range q, ∑ k ∈ Ico n (2*n), if coprimePrime q k % q = a then f k else 0 := by
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ by simp [Nat.mod_lt _ (NeZero.pos q)]

theorem mixedLaw_proof (q : ℕ) [NeZero q] : mixedLaw q := by
  intro ℓ n i j hp hq hi hj hij hin L E he hE w hw hu
  rw [split_classes (q := q)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpop : ∑ a ∈ range q, pop q n a = (n:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,show 2*n-n=n by omega,
      pop] using (split_classes (q := q) n (fun _ ↦ 1)).symm
  have rhs : 2*n/(ℓ:ℝ)^2 + 2*(q:ℝ)*E =
      ∑ a ∈ range q, (2*pop q n a/(ℓ:ℝ)^2 + 2*E) := by
    rw [sum_add_distrib,← sum_div,← mul_sum,hpop,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [rhs]
  refine sum_le_sum fun a ha ↦ ?_
  let b := a + i*q - i + j
  refine le_trans ?_ (atom_sum hp hq hi hj hij hin he hE a (mem_range.mp ha))
  let F := fun k ↦ atom ℓ (coprimePrime q k - i + j)
  refine le_trans (b := |w a * w b * (∑ k ∈ Ico n (2*n),
    if coprimePrime q k % q = a then F k else 0)|) ?_ ?_
  · rw [mul_sum]
    refine le_of_eq (congrArg abs (sum_congr rfl fun k hk ↦ ?_))
    by_cases h : coprimePrime q k % q = a
    · have hm : coprimePrime q k ≡ a [MOD q] := h.trans (Nat.mod_eq_of_lt (mem_range.mp ha)).symm
      have hm' : coprimePrime q k ≡ a+i*q [MOD q] := hm.trans (by simp [Nat.ModEq])
      have ht := (hin.trans (mem_Ico.mp hk).1).trans
        ((height_lower q k).trans (Nat.sub_le _ _))
      have ht' := Nat.le_mul_of_pos_right i (NeZero.pos q)
      have hb : coprimePrime q k - i + j ≡ b [MOD q] :=
        (Nat.ModEq.sub' (by omega) hm' Nat.ModEq.rfl).add_right j
      rw [if_pos h,if_pos h,periodic_value hw hm,periodic_value hw hb]
    · simp [h]
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hu _) (abs_nonneg _) (hu _))

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.mixedLaw_proof
