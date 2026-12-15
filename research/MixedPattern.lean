/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedClusterTargets

/-! # A common period divides every double area -/

open Finset
namespace RokickiConstant.MixedPower

private theorem triple_power {q d a b c e f g : ℕ}
    (hu : 2^a * 3^d ≡ 3^b [MOD q]) (hv : 2^c * 3^d ≡ 3^e [MOD q])
    (hw : 2^f * 3^d ≡ 3^g [MOD q]) :
    2^(a*e+c*g+f*b) * (3^d)^(e+g+b) ≡ 3^(b*e+e*g+g*b) [MOD q] := by
  have h := ((hu.pow e).mul (hv.pow g)).mul (hw.pow b)
  simp only [mul_pow,← pow_mul] at h
  convert h using 1 <;> simp only [pow_add, pow_mul]
  ring

private theorem common_order {k q : ℕ} (hq : 0 < q) (h₂ : q.Coprime 2)
    (hp : ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] → k < P^7) :
    ∃ P : ℕ, k < P^7 ∧ ∀ a b : ℕ, 2^a ≡ 2^b [MOD q] → a ≡ b [MOD P] := by
  have hf : IsOfFinOrder (2 : ZMod q) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.totient,Nat.totient_pos.mpr hq,?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient h₂.symm)
  refine ⟨_,hp _ hf.orderOf_pos ?_,fun a b h ↦ hf.pow_eq_pow_iff_modEq.mp ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  · simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem aligned_pattern {k q d : ℕ} (hq : 0 < q) (h₂ : q.Coprime 2)
    (hp : ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] → k < P^7) (hd : q.Coprime (3^d))
    {F : Finset (ℕ × ℕ)} (hh : ∀ w ∈ F, w.1 ≤ k ∧ w.2 ≤ k)
    (hal : ∀ w ∈ F, 2^w.1 * 3^d ≡ 3^w.2 [MOD q]) : mixedPattern k F := by
  obtain ⟨P,hP,hmod⟩ := common_order hq h₂ hp
  have hr : ∀ u ∈ F, ∀ v ∈ F, u.2 = v.2 → u.1 ≡ v.1 [MOD P] := by
    intro u hu v hv he
    apply hmod
    exact Nat.ModEq.cancel_right_of_coprime hd.gcd_eq_one
      ((hal u hu).trans (by rw [he]; exact (hal v hv).symm))
  refine ⟨P,hP,hr,?_,?_⟩
  · intro u hu v hv w hw
    apply hmod
    have h₁ := triple_power (hal u hu) (hal v hv) (hal w hw)
    have h₂ := triple_power (hal u hu) (hal w hw) (hal v hv)
    rw [show w.2 + v.2 + u.2 = v.2 + w.2 + u.2 by omega,
      show u.2*w.2+w.2*v.2+v.2*u.2 = u.2*v.2+v.2*w.2+w.2*u.2 by ring,
      show u.1*w.2+w.1*v.2+v.1*u.2 = u.1*w.2+v.1*u.2+w.1*v.2 by ring] at h₂
    exact Nat.ModEq.cancel_right_of_coprime (hd.pow_right _).gcd_eq_one (h₁.trans h₂.symm)
  · rw [← card_range (k+1), ← card_range (k/P+1), ← card_product]
    apply card_le_card_of_injOn (fun w : ℕ × ℕ ↦ (w.2,w.1/P))
    · intro w hw
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hh w hw).2),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hh w hw).1))⟩
    · intro u hu v hv he
      obtain ⟨hrow,hdiv⟩ := Prod.mk.inj he
      have hres : u.1 % P = v.1 % P := hr u hu v hv hrow
      refine Prod.ext ?_ hrow
      calc
        _ = u.1 % P + P * (u.1 / P) := (Nat.mod_add_div _ _).symm
        _ = v.1 % P + P * (v.1 / P) := by rw [hdiv,hres]
        _ = _ := Nat.mod_add_div _ _

end RokickiConstant.MixedPower
