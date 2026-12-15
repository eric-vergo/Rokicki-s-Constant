/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagUnitBlocks

/-! # Reduced residues for every squarefree pair of moduli -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

private theorem first_prime (a b h : ℕ) {p : ℕ} (hp : p.Prime) :
    unitProduct a b h p 1 = expanded a b h p 1 := by
  have hn : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp [unitProduct,expanded,unitTerm,prime_divisors hp,hp.ne_one.symm,jointDensity,atom,
    ramanujan_prime hp,moebius_apply_prime hp,hp.coprime_iff_not_dvd,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  by_cases ha : p ∣ a <;> simp [ha] <;> field_simp
  ring

private theorem second_prime (a b h : ℕ) {p : ℕ} (hp : p.Prime) :
    unitProduct a b h 1 p = expanded a b h 1 p := by
  have hn : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp [unitProduct,expanded,unitTerm,prime_divisors hp,hp.ne_one.symm,jointDensity,atom,
    ramanujan_prime hp,moebius_apply_prime hp,hp.coprime_iff_not_dvd,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  by_cases hb : p ∣ b <;> simp [hb] <;> field_simp
  ring

private theorem local_eq {a b h : ℕ} (hc : compatible a b h) {p u v : ℕ} (hp : p.Prime)
    (hu : u = 1 ∨ u = p) (hv : v = 1 ∨ v = p) :
    unitProduct a b h u v = expanded a b h u v := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · simp [unitProduct,expanded,unitTerm,jointDensity]
  · exact second_prime _ _ _ hp
  · exact first_prime _ _ _ hp
  · rw [sharedPrimeLaw_proof _ _ _ hc _ hp]
    simp [expanded,prime_divisors hp,hp.ne_one.symm,Nat.div_self hp.pos,add_comm]

private theorem split_prime {p r : ℕ} (hp : p.Prime) (hr : Squarefree r) :
    ∃ u m, r = u*m ∧ (u = 1 ∨ u = p) ∧ p.Coprime m ∧ Squarefree m := by
  by_cases h : p ∣ r
  · obtain ⟨m,rfl⟩ := h
    exact ⟨p,m,rfl,Or.inr rfl,Nat.coprime_of_squarefree_mul hr,
      fun x hx ↦ hr x (hx.trans (dvd_mul_left ..))⟩
  · exact ⟨1,r,(one_mul _).symm,Or.inl rfl,hp.coprime_iff_not_dvd.mpr h,hr⟩

private theorem product_eq {a b h : ℕ} (hc : compatible a b h) (r s : ℕ)
    (hr : Squarefree r) (hs : Squarefree s) :
    unitProduct a b h r s = expanded a b h r s := by
  by_cases h₀ : r*s = 1
  · have hr' := Nat.eq_one_of_dvd_one (show r ∣ 1 by rw [← h₀]; exact dvd_mul_right ..)
    have hs' := Nat.eq_one_of_dvd_one (show s ∣ 1 by rw [← h₀]; exact dvd_mul_left ..)
    subst r s
    simp [unitProduct,expanded,unitTerm,jointDensity]
  let p := (r*s).minFac
  have hp : p.Prime := Nat.minFac_prime h₀
  have hd : p ∣ r*s := Nat.minFac_dvd _
  obtain ⟨u,m,h₁,hu,hm,hm'⟩ := split_prime hp hr
  obtain ⟨v,n,h₂,hv,hn,hn'⟩ := split_prime hp hs
  have hcop : p.Coprime (m*n) := Nat.coprime_mul_iff_right.mpr ⟨hm,hn⟩
  have hblock : (u*v).Coprime (m*n) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨hu.elim (fun h ↦ h.symm ▸ Nat.coprime_one_left _) (fun h ↦ h.symm ▸ hcop),
      hv.elim (fun h ↦ h.symm ▸ Nat.coprime_one_left _) (fun h ↦ h.symm ▸ hcop)⟩
  have hu' : 0 < u := hu.elim (by intro; omega) (by intro hv; rw [hv]; exact hp.pos)
  have hv' : 0 < v := hv.elim (by intro; omega) (by intro hv; rw [hv]; exact hp.pos)
  have hm₀ := Nat.pos_of_ne_zero hm'.ne_zero
  have hn₀ := Nat.pos_of_ne_zero hn'.ne_zero
  have hlt : m*n < r*s := by
    have he : r*s = (u*v)*(m*n) := by rw [h₁,h₂,mul_mul_mul_comm]
    rw [he] at hd ⊢
    have h₃ := Nat.le_of_dvd (Nat.mul_pos hu' hv') (hcop.dvd_of_dvd_mul_right hd)
    exact lt_mul_of_one_lt_left (Nat.mul_pos hm₀ hn₀) (hp.one_lt.trans_le h₃)
  rw [h₁,h₂,product_blocks hu' hv' hm₀ hn₀ hblock,expanded_blocks hu' hv' hm₀ hn₀ hblock,
    local_eq hc hp hu hv,product_eq hc m n hm' hn']
termination_by r*s

theorem unitProductLaw_proof : unitProductLaw :=
  fun _ _ _ hc _ _ hr hs ↦ product_eq hc _ _ hr hs

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.unitProductLaw_proof
