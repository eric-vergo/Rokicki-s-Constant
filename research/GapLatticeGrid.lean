/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticePeel

/-! # Product coding with a variable digit alphabet -/

open Finset
namespace RokickiConstant.GapModel
namespace Box.Lattice

def prior (e : ℕ → ℕ) (j : ℕ) := if j = 0 then 1 else e j - e (j-1)

structure Scheme {a z : ℕ} (A : Bases a z) where
  edge : ℕ → ℕ
  mono : StrictMono edge
  amp : ℕ → ℕ
  pos : ∀ j, 0 < amp j
  chain : ∀ j, amp j ∣ amp (j+1)
  valid : ∀ j, A.valid (edge (j+1)-edge j)
  budget : Summable fun j ↦
    ((amp j * A.period (prior edge j) (edge (j+1)-edge j) : ℕ):ℝ) / 2^edge (j+1)

namespace Scheme

variable {a z b c : ℕ} {A : Bases a z} (P : Scheme A)

def len (j : ℕ) := P.edge (j+1) - P.edge j

abbrev size (j : ℕ) := A.period (prior P.edge j) (P.len j)

abbrev Digits := ∀ j, Fin (P.size j)

noncomputable def pulse (b : ℕ) (d : P.Digits) (j : ℕ) : ℝ :=
  ((P.amp j * (d j).val : ℕ):ℝ) / (b:ℝ)^P.edge (j+1)

noncomputable def value (b : ℕ) (d : P.Digits) : ℝ := ∑' j, P.pulse b d j


/-- Common step size at a boundary, using the preceding digit modulus. -/
noncomputable def mesh (b n : ℕ) : ℝ := P.amp (n-1) / (b:ℝ)^P.edge n

private lemma step (hb : 2 ≤ b) (k : ℕ) {n : ℕ} {d : Fin (P.size n)} {u p : ℤ}
    (ha : P.amp n = P.amp (n-1) * k) (hu : u = d.val + (b:ℤ)^P.len n * p) :
    P.mesh b (n+1)*u = P.mesh b n * ((k:ℤ)*p : ℤ) +
      ((P.amp n*d.val : ℕ):ℝ)/(b:ℝ)^P.edge (n+1) := by
  have he : (b:ℝ)^P.edge (n+1) = (b:ℝ)^P.edge n * (b:ℝ)^P.len n := by
    rw [← pow_add, len, Nat.add_sub_of_le (P.mono n.lt_succ_self).le]
  rw [mesh,mesh,Nat.add_sub_cancel,hu,ha,he]
  push_cast
  field_simp
  ring

private lemma extend_value {b n : ℕ} (f : P.Digits) (d : Fin (P.size n))
    (hf : ∀ j ≥ n, (f j).val = 0) :
    P.value b (Function.update f n d) = P.value b f +
      ((P.amp n*d.val : ℕ):ℝ)/(b:ℝ)^P.edge (n+1) := by
  have he (g : P.Digits) (hg : ∀ j ≥ n+1, (g j).val = 0) :
      P.value b g = ∑ j ∈ range (n+1), P.pulse b g j := by
    apply tsum_eq_sum
    intro j hj
    simp [pulse,hg j (not_lt.mp (mt mem_range.mpr hj))]
  have hu (j) (hj : n+1 ≤ j) : (Function.update f n d j).val = 0 := by
    rw [Function.update_of_ne (by omega)]
    exact hf j (by omega)
  rw [he _ hu,he f (fun j hj ↦ hf j (by omega)),Finset.sum_range_succ,Finset.sum_range_succ]
  have hh : ∑ j ∈ range n, P.pulse b (Function.update f n d) j =
      ∑ j ∈ range n, P.pulse b f j := by
    apply sum_congr rfl
    intro j hj
    simp [pulse,(mem_range.mp hj).ne]
  rw [hh]
  simp [pulse,hf n le_rfl]

lemma grid {A : Bases b c} (P : Scheme A)
    (n : ℕ) (u v : ℤ) (h : (A.pitch (prior P.edge n):ℤ) ∣ v-u) :
    ∃ (d : P.Digits) (r s : ℤ), (∀ j ≥ n, (d j).val = 0) ∧
      P.mesh b n * u = P.value b d + r / (b:ℝ)^P.edge 0 ∧
      P.mesh c n * v = P.value c d + s / (c:ℝ)^P.edge 0 := by
  induction n generalizing u v with
  | zero =>
    let d : P.Digits := fun _ ↦ ⟨0,A.period_pos _ _⟩
    refine ⟨d,P.amp 0*u,P.amp 0*v,fun _ _ ↦ rfl,?_⟩
    simp [d,mesh,value,pulse,div_mul_eq_mul_div]
  | succ n ih =>
    rw [prior,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel] at h
    obtain ⟨d,p,q,hp,hq,hpq⟩ := peelLaw_proof A (prior P.edge n) (P.len n) (P.valid n) u v h
    have hd : P.amp (n-1) ∣ P.amp n := by
      cases n with
      | zero => exact dvd_refl _
      | succ n => exact P.chain n
    obtain ⟨k,hk⟩ := hd
    obtain ⟨f,r,s,hf,hr,hs⟩ := ih (k*p) (k*q) (by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hpq _)
    refine ⟨Function.update f n d,r,s,?_,?_,?_⟩
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      exact hf j (by omega)
    · rw [P.step A.lo k hk hp,hr,P.extend_value f d hf]
      ring
    · rw [P.step A.hi k hk hq,hs,P.extend_value f d hf]
      ring

end Scheme
end Box.Lattice

end RokickiConstant.GapModel
