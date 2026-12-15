/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedEdgeRatio
import research.MixedDisplacementTargets

/-! # Units and the lattice of all observed edge vectors -/

namespace RokickiConstant.MixedPower

private theorem lower_ternary {k n : ℕ} {u v : ℕ × ℕ}
    (h : mixedEdge k n u v) (hle : u.2 ≤ v.2) :
    mixedEdge k n (u.1,0) (v.1,v.2-u.2) := by
  obtain ⟨m,hu,hv⟩ := h
  refine ⟨m+u.2,⟨hu.1,Nat.zero_le _,hu.2.2⟩,hv.1,(Nat.sub_le _ _).trans hv.2.1,?_⟩
  change shiftHit (n+v.1) (m+u.2+(v.2-u.2)) _
  rw [add_assoc,Nat.add_sub_of_le hle]
  exact hv.2.2

theorem edge_coprime_three {k n q : ℕ} (hs : edgeSystem k n q)
    {u v : ℕ × ℕ} (h : mixedEdge k n u v) (hne : u.2 ≠ v.2) : q.Coprime 3 := by
  suffices ∀ a b : ℕ × ℕ, mixedEdge k n a b → a.2 < b.2 → q.Coprime 3 by
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact this u v h hh
    · exact this v u (edge_symm h) hh
  intro a b hab hlt
  have hc : 2^a.1 * 3^(b.2-a.2) ≡ 2^b.1 [MOD q] := by
    simpa using hs _ _ (lower_ternary hab hlt.le)
  rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
  intro hd
  have ht := (hc.dvd_iff hd).mp (dvd_mul_of_dvd_right
    (dvd_pow_self _ (Nat.sub_pos_of_lt hlt).ne') _)
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ht)

private theorem unit_base {k n q : ℕ} (hs : edgeSystem k n q) :
    ∃ R : ℕ, q.Coprime R ∧ ∀ u v : ℕ × ℕ, mixedEdge k n u v →
      2^u.1 * R^v.2 ≡ 2^v.1 * R^u.2 [MOD q] := by
  by_cases hc : q.Coprime 3
  · exact ⟨3,hc,hs⟩
  refine ⟨1,by simp,fun u v h ↦ ?_⟩
  have he := not_ne_iff.mp (mt (edge_coprime_three hs h) hc)
  simpa [he] using hs _ _ (lower_ternary h he.le)

theorem edge_lattice {k n q : ℕ} (hq : 0 < q) (h₂ : q.Coprime 2)
    (hp : ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] → k < P^7) (hs : edgeSystem k n q) :
    let P := orderOf (2 : ZMod q)
    k < P^7 ∧
      (∀ u v w t : ℕ × ℕ, mixedEdge k n u v → mixedEdge k n w t →
        (P:ℤ) ∣ ((u.1:ℤ)-v.1)*((w.2:ℤ)-t.2) - ((w.1:ℤ)-t.1)*((u.2:ℤ)-v.2)) ∧
      ∀ d e : ℕ × ℕ, observedDisplacement k n d → observedDisplacement k n e →
        d.2 = e.2 → d.1 ≡ e.1 [MOD P] := by
  intro P
  have hf : IsOfFinOrder (2 : ZMod q) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.totient,Nat.totient_pos.mpr hq,?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient h₂.symm)
  have hmod (a b : ℕ) (h : 2^a ≡ 2^b [MOD q]) : a ≡ b [MOD P] :=
    hf.pow_eq_pow_iff_modEq.mp (by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h)
  obtain ⟨R,hR,hall⟩ := unit_base hs
  refine ⟨hp _ hf.orderOf_pos ?_,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [P]
  · intro u v w t huv hwt
    have h₁ := hall u v huv
    have h₂ := hall w t hwt
    have hh := (((h₁.pow w.2).mul (h₁.symm.pow t.2)).mul (h₂.pow v.2)).mul (h₂.symm.pow u.2)
    have hc : 2^(u.1*w.2+v.1*t.2+w.1*v.2+t.1*u.2) ≡
        2^(v.1*w.2+u.1*t.2+t.1*v.2+w.1*u.2) [MOD q] := by
      apply Nat.ModEq.cancel_right_of_coprime
        (hR.pow_right (v.2*w.2+u.2*t.2+t.2*v.2+w.2*u.2)).gcd_eq_one
      simp only [mul_pow,← pow_mul] at hh
      convert hh using 1 <;> simp only [pow_add] <;> ring
    have hd := Nat.modEq_iff_dvd.mp (hmod _ _ hc).symm
    push_cast at hd
    convert hd using 1
    ring
  · rintro d e ⟨u,v,h,h₁,h₂⟩ ⟨w,t,g,g₁,g₂⟩ he
    have hh := (hall _ _ h).mul (hall _ _ g).symm
    rw [mul_mul_mul_comm, mul_mul_mul_comm (2^v.1), ← pow_add, ← pow_add,
      ← pow_add, ← pow_add,show v.2+w.2 = u.2+t.2 by omega] at hh
    have hd := hmod _ _ (Nat.ModEq.cancel_right_of_coprime (hR.pow_right _).gcd_eq_one hh)
    rw [Nat.modEq_iff_dvd] at hd ⊢
    convert hd using 1
    omega

end RokickiConstant.MixedPower
