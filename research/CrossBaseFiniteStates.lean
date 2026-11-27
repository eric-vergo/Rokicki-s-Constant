/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Return of a realized state from a finite set of predecessors -/

open Function

namespace RokickiConstant.CrossBase

/-- A state with a finite set of possible predecessors returns to itself if every state
in that set (including the starting state) has a predecessor there. The ambient dynamics
are deterministic and may be defined on an infinite space. -/
theorem mem_periodicPts_of_finite_predecessors {α : Type*} {f : α → α} {s : Set α}
    (hs : s.Finite) (hprev : ∀ x ∈ s, ∃ y ∈ s, f y = x) {x : α} (hx : x ∈ s) :
    x ∈ periodicPts f := by
  classical
  let _ : Finite s := hs.to_subtype
  let g (a : s) : s := ⟨(hprev a a.property).choose, (hprev a a.property).choose_spec.1⟩
  have hg (a : s) : f (g a) = a := (hprev a a.property).choose_spec.2
  have hinj : Injective g := by
    intro a b hab
    exact Subtype.ext ((hg a).symm.trans ((congrArg (fun z : s ↦ f z) hab).trans (hg b)))
  have hcancel (n : ℕ) (a : s) : (f^[n]) ((g^[n]) a) = a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply' g, iterate_succ_apply f, hg, ih]
  let a : s := ⟨x, hx⟩
  obtain ⟨n, hn, he⟩ := hinj.mem_periodicPts a
  refine ⟨n, hn, ?_⟩
  change g^[n] a = a at he
  change f^[n] (a : α) = a
  simpa only [he] using hcancel n a

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.mem_periodicPts_of_finite_predecessors
