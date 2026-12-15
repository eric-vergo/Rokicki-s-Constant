/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeCoding

/-! # Rounding up to admissible lengths at bounded multiplicative cost -/

namespace RokickiConstant.GapModel
namespace Box.Lattice.Bases
variable {b c : ℕ} (A : Bases b c)

def factor := (b*c)^(A.g.factorial+1)

lemma factor_ge : b*c ≤ A.factor := Nat.le_self_pow (Nat.succ_ne_zero _) _

noncomputable def span (i : ℕ) :=
  ((width (b*c) i - 1)/A.g.factorial + 1)*A.g.factorial + 1

lemma admissible (i : ℕ) : A.valid (A.span i) := ⟨_,rfl⟩

lemma span_le (i : ℕ) :
    width (b*c) i ≤ A.span i ∧ A.span i ≤ width (b*c) i + A.g.factorial := by
  have ht := width_pos (b*c) i
  have h := Nat.div_add_mod (width (b*c) i - 1) A.g.factorial
  have hm := Nat.mod_lt (width (b*c) i - 1) (Nat.factorial_pos A.g)
  unfold span
  rw [Nat.mul_comm _ A.g.factorial, Nat.mul_add, Nat.mul_one]
  omega

lemma span_mono : Monotone A.span := by
  intro i j h
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (Nat.div_le_div_right (Nat.sub_le_sub_right (width_mono _ h) _))))

lemma span_pos (i : ℕ) : 0 < A.span i := Nat.succ_pos _

noncomputable def target (i : ℕ) := i + A.span i - 1

lemma target_ge (i : ℕ) : i ≤ A.target i := by
  have := A.span_pos i
  unfold target
  omega

lemma target_mono : StrictMono A.target := by
  intro i j hij
  have := A.span_mono hij.le
  have := A.span_pos i
  unfold target
  omega

lemma span_pow (i : ℕ) :
    (b*c)^A.span i ≤ A.factor * 2^criticalWidth i := by
  refine (Nat.pow_le_pow_right (by have := A.big; omega : 0 < b*c) (A.span_le i).2).trans ?_
  rw [pow_add,factor,pow_succ,mul_assoc,mul_comm ((b*c)^width (b*c) i)]
  exact Nat.mul_le_mul_left _ (width_pow _ _)

lemma period_le {h L K : ℕ} (hh : h ≤ K) (hl : L ≤ K) :
    A.period h L ≤ (b*c)^K := by
  have hb : 0 < b := by have := A.lo; omega
  have hv : 0 < A.v := Nat.zero_lt_of_lt A.uv
  have he : (b*c)^K = b^K*A.v^K*A.g^K := by
    calc
      _ = (b*(A.g*A.v))^K := congrArg (fun t ↦ (b*t)^K) A.right
      _ = _ := by rw [mul_pow,mul_pow]; ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb hl)
    (Nat.pow_le_pow_right hv hl)) (Nat.pow_le_pow_right A.gp hh)

end Box.Lattice.Bases

end RokickiConstant.GapModel
