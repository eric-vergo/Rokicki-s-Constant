/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedEdgeSystem
import research.MixedLayerTargets

/-! # Distance between two different displacements modulo one denominator -/

namespace RokickiConstant.MixedPower

private theorem nonzero_pow {a b c d : ℕ} (ha : a = 0 ∨ c = 0)
    (hne : a ≠ c ∨ b ≠ d) : 2^a*3^b ≠ 2^c*3^d := by
  intro he
  have h₀ (i j : ℕ) : 2 ∣ 2^i*3^j ↔ i ≠ 0 := by
    refine ⟨fun h hi ↦ ?_,fun hi ↦ dvd_mul_of_dvd_left (dvd_pow_self _ hi) _⟩
    rw [hi,pow_zero,one_mul] at h
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have hh := h₀ a b
  rw [he,h₀] at hh
  have hac : a = c := by omega
  rw [hac] at he
  have hbd := (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective
    (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  exact hne.elim (· hac) (· hbd)

private theorem modulus_lt {q a b c d R : ℕ}
    (h₂ : q.Coprime 2) (h₃ : q.Coprime (3^min b d))
    (he : 2^a*3^b ≡ 2^c*3^d [MOD q]) (hne : a ≠ c ∨ b ≠ d)
    (ha : a ≤ c+R) (hc : c ≤ a+R) (hb : b ≤ d+R) (hd : d ≤ b+R) :
    q < 6^R := by
  let i := min a c
  let j := min b d
  have norm (x y : ℕ) (hx : i ≤ x) (hy : j ≤ y) :
      2^(x-i)*3^(y-j)*(2^i*3^j) = 2^x*3^y := by
    rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy]
  have h : 2^(a-i)*3^(b-j) ≡ 2^(c-i)*3^(d-j) [MOD q] := by
    apply Nat.ModEq.cancel_right_of_coprime ((h₂.pow_right i).mul_right h₃).gcd_eq_one
    rw [norm a b (min_le_left ..) (min_le_left ..),norm c d (min_le_right ..) (min_le_right ..)]
    exact he
  have hn : 2^(a-i)*3^(b-j) ≠ 2^(c-i)*3^(d-j) :=
    nonzero_pow (by unfold i; omega) (by unfold i j; omega)
  have hbound (x y : ℕ) (hx : x ≤ R) (hy : y ≤ R) :
      0 < 2^x*3^y ∧ 2^x*3^y ≤ 6^R := by
    refine ⟨by positivity,?_⟩
    rw [show 6 = 2*3 by decide,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hx) (Nat.pow_le_pow_right (by decide) hy)
  have h₁ := hbound (a-i) (b-j) (by unfold i; omega) (by unfold j; omega)
  have h₂ := hbound (c-i) (d-j) (by unfold i; omega) (by unfold j; omega)
  have hdvd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp h))
  exact (Nat.le_of_dvd (by omega) hdvd).trans_lt (by omega)

private theorem horizontal_power {k n q : ℕ} (hs : edgeSystem k n q)
    {u v : ℕ × ℕ} (h : mixedEdge k n u v) (he : u.2 = v.2) :
    2^u.1 ≡ 2^v.1 [MOD q] := by
  obtain ⟨m,hu,hv⟩ := h
  have hh : mixedEdge k n (u.1,0) (v.1,0) := by
    refine ⟨m+u.2,⟨hu.1,Nat.zero_le _,hu.2.2⟩,hv.1,Nat.zero_le _,?_⟩
    rw [he]
    exact hv.2.2
  simpa using hs _ _ hh

theorem vector_spacing {k n q : ℕ} (hs : edgeSystem k n q) (h₂ : q.Coprime 2)
    {u v w t : ℕ × ℕ} (hu : mixedEdge k n u v) (hw : mixedEdge k n w t)
    (hne : offsetVector u v ≠ offsetVector w t) :
    q < 6^radius (offsetVector u v - offsetVector w t) := by
  simp only [ne_eq,offsetVector,radius,Prod.mk.injEq,Prod.fst_sub,Prod.snd_sub] at hne ⊢
  by_cases h₃ : q.Coprime 3
  · have h := (hs _ _ hu).mul (hs _ _ hw).symm
    rw [mul_mul_mul_comm,mul_mul_mul_comm (2^v.1),← pow_add,← pow_add,← pow_add,← pow_add] at h
    exact modulus_lt h₂ (h₃.pow_right _) h (by omega) (by omega) (by omega) (by omega) (by omega)
  have hj := not_ne_iff.mp (mt (edge_coprime_three hs hu) h₃)
  have hj' := not_ne_iff.mp (mt (edge_coprime_three hs hw) h₃)
  have hh : 2^(u.1+t.1)*3^0 ≡ 2^(v.1+w.1)*3^0 [MOD q] := by
    simpa [pow_add] using (horizontal_power hs hu hj).mul (horizontal_power hs hw hj').symm
  exact modulus_lt h₂ (by simp) hh (by omega) (by omega) (by omega) (by omega) (by omega)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.vector_spacing
