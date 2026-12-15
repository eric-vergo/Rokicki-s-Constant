/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxTargets

/-! # Backward coding of a finite product grid -/

open Finset
namespace RokickiConstant.GapModel
namespace Box

private lemma quotient {m d : ℕ} (hm : m ≠ 0) (u : ℤ)
    (h : d ≡ (u % (m:ℤ)).toNat [MOD m]) : ∃ q : ℤ, u = d + m*q := by
  have h' := Int.natCast_modEq_iff.mpr h
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm))] at h'
  have he : u % (m:ℤ) ≡ u [ZMOD (m:ℤ)] := Int.emod_emod _ _
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (h'.trans he)
  exact ⟨q,by omega⟩

lemma peel {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (h : b.Coprime c)
    (L : ℕ) (u v : ℤ) :
    ∃ (d : Fin ((b*c)^L)) (p q : ℤ), u = d.val + (b:ℤ)^L*p ∧ v = d.val + (c:ℤ)^L*q := by
  have hb' : b ^ L ≠ 0 := by positivity
  have hc' : c ^ L ≠ 0 := by positivity
  let r := (u % ((b^L:ℕ):ℤ)).toNat
  let s := (v % ((c^L:ℕ):ℤ)).toNat
  let d := Nat.chineseRemainder (h.pow L L) r s
  obtain ⟨p,hp⟩ := quotient hb' u d.property.1
  obtain ⟨q,hq⟩ := quotient hc' v d.property.2
  have hd : d.val < (b*c)^L := by
    rw [mul_pow]
    exact Nat.chineseRemainder_lt_mul _ _ _ hb' hc'
  exact ⟨⟨d,hd⟩,p,q,by simpa only [Nat.cast_pow] using hp,
    by simpa only [Nat.cast_pow] using hq⟩

namespace Plan
variable {B b c : ℕ} (P : Plan B)

/-- Common step size at a boundary, using the preceding digit modulus. -/
noncomputable def mesh (b n : ℕ) : ℝ := P.amp (n-1) / (b:ℝ)^P.edge n

private lemma step (hb : 2 ≤ b) (k : ℕ) {n : ℕ} {d : Fin (B ^ P.len n)} {u p : ℤ}
    (ha : P.amp n = P.amp (n-1) * k) (hu : u = d.val + (b:ℤ)^P.len n * p) :
    P.mesh b (n+1)*u = P.mesh b n * ((k:ℤ)*p : ℤ) +
      ((P.amp n*d.val : ℕ):ℝ)/(b:ℝ)^P.edge (n+1) := by
  have he : (b:ℝ)^P.edge (n+1) = (b:ℝ)^P.edge n * (b:ℝ)^P.len n := by
    rw [← pow_add, len, Nat.add_sub_of_le (P.mono n.lt_succ_self).le]
  rw [mesh,mesh,Nat.add_sub_cancel,hu,ha,he]
  push_cast
  field_simp
  ring

private lemma extend_value {b n : ℕ} (f : P.Digits) (d : Fin (B^P.len n))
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

lemma grid (P : Plan (b*c)) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : b.Coprime c)
    (n : ℕ) (u v : ℤ) :
    ∃ (d : P.Digits) (r s : ℤ), (∀ j ≥ n, (d j).val = 0) ∧
      P.mesh b n * u = P.value b d + r / (b:ℝ)^P.edge 0 ∧
      P.mesh c n * v = P.value c d + s / (c:ℝ)^P.edge 0 := by
  induction n generalizing u v with
  | zero =>
    let d : P.Digits := fun _ ↦ ⟨0,by positivity⟩
    refine ⟨d,P.amp 0*u,P.amp 0*v,fun _ _ ↦ rfl,?_⟩
    simp [d,mesh,value,pulse,div_mul_eq_mul_div]
  | succ n ih =>
    obtain ⟨d,p,q,hp,hq⟩ := peel hb hc h (P.len n) u v
    have hd : P.amp (n-1) ∣ P.amp n := by
      cases n with
      | zero => exact dvd_refl _
      | succ n => exact P.chain n
    obtain ⟨k,hk⟩ := hd
    obtain ⟨f,r,s,hf,hr,hs⟩ := ih (k*p) (k*q)
    refine ⟨Function.update f n d,r,s,?_,?_,?_⟩
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      exact hf j (by omega)
    · rw [P.step hb k hk hp,hr,P.extend_value f d hf]
      ring
    · rw [P.step hc k hk hq,hs,P.extend_value f d hf]
      ring

end Plan
end Box

end RokickiConstant.GapModel
