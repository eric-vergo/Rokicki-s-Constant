/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWindow
import research.PrimeWordLoopWalkTargets

/-! # Walking and rotating at overlapping binary words -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ}

theorem step_eq {x y : ℕ} (e : word z (j+1) x = word z (j+1) y) :
    word z j (x+1) = word z j (y+1) := by
  funext t
  apply Fin.ext
  simpa only [word,valDigit, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using
    congrArg Fin.val (congrFun e t.succ)

namespace Walk

theorem value_cycle (A : Walk z I j) : Function.Periodic A.value A.len :=
  fun n ↦ congrArg (weight z) (A.cycle n)

theorem end_state (A : Walk z I j) : A.state A.len = A.state 0 := by
  unfold state
  rw [show A.atStep A.len = A.atStep 0 by simpa using A.cycle 0]

theorem next {A C : Walk z I j} {a b : ℕ}
    (e : word z (j+1) (A.atStep a) = word z (j+1) (C.atStep b)) :
    A.state (a+1) = C.state (b+1) :=
  (A.link _).symm.trans ((step_eq e).trans (C.link _))

theorem read (A : Walk z I j) (n r : ℕ) (hr : r < j) :
    valDigit z (A.atStep (n+r)) = valDigit z (A.atStep n + r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [show n+r.succ = n+1+r by omega, ih (n+1) (by omega)]
    simpa only [word,valDigit,Nat.add_assoc,Nat.add_comm 1,Nat.succ_eq_add_one] using
      congrArg Fin.val (congrFun (A.link n).symm ⟨r,by omega⟩)

theorem value_eq {A C : Walk z I j} {a b : ℕ} (e : A.state a = C.state b)
    {r : ℕ} (hr : r < j) : A.value (a+r) = C.value (b+r) := by
  have he : valDigit z (A.atStep a + r) = valDigit z (C.atStep b + r) :=
    congrArg Fin.val (congrFun e ⟨r,hr⟩)
  unfold value weight
  rw [A.read a r hr,C.read b r hr,he]

theorem sharp_compare {A C : Walk z I j} (hp : 0 < A.total) (hq : C.total < 0)
    {a b s : ℕ} (he : ∀ r, r+s+1 < A.len+C.len → A.value (a+r) = C.value (b+r)) :
    2*(A.len+C.len) ≤ (s+1)^2 := by
  refine sharpWindowLaw_proof (fun i ↦ A.value (a+i)) (fun i ↦ C.value (b+i)) _ _ _
    (fun n ↦ by simpa only [Nat.add_assoc] using A.value_cycle (a+n))
    (fun n ↦ by simpa only [Nat.add_assoc] using C.value_cycle (b+n)) ?_ ?_ ?_ ?_ he
  · rwa [sum_shift A.value_cycle a]
  · rwa [sum_shift C.value_cycle b]
  · intro i; unfold value weight; split <;> decide
  · intro i; unfold value weight; split <;> decide

theorem compare {A C : Walk z I j} (hp : 0 < A.total) (hq : C.total < 0)
    {a b s : ℕ} (he : ∀ r, r+s+1 < A.len+C.len → A.value (a+r) = C.value (b+r)) :
    A.len+C.len ≤ 2*s^2 := by
  exact of_shifted (sharp_compare hp hq he)

end Walk

end RokickiConstant.MarkedMoments.Lag.Words.Loops
