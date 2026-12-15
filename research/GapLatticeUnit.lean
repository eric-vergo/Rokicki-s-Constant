/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeTargets

/-! # Coprimality of the divided geometric sum -/

open Finset
namespace RokickiConstant.GapModel
namespace Box.Lattice

lemma bases {b c : ℕ} (hb : 2 ≤ b) (hc : b < c) : Nonempty (Bases b c) := by
  have h := Nat.gcd_pos_of_pos_left c (show 0 < b by omega)
  exact ⟨⟨hb,hc,b.gcd c,b/(b.gcd c),c/(b.gcd c),
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm,Nat.coprime_div_gcd_div_gcd h⟩⟩

namespace Bases
variable {b c : ℕ} (P : Bases b c)

include P in
lemma hi : 2 ≤ c := P.lo.trans P.lt.le

lemma gp : 0 < P.g := by
  by_contra! h
  have := P.lo
  have := P.left
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at this
  omega

lemma uv : P.u < P.v := by
  by_contra! h
  exact P.lt.not_ge (P.right.trans_le ((Nat.mul_le_mul_left _ h).trans_eq P.left.symm))

include P in
lemma big : 2 < b*c := by nlinarith [P.lo,P.lt]

lemma pitch_pos (L : ℕ) : 0 < P.pitch L :=
  Nat.mul_pos (Nat.sub_pos_of_lt P.uv) (pow_pos P.gp _)

lemma period_pos (h L : ℕ) : 0 < P.period h L := by
  have := P.lo
  have := P.gp
  have : 0 < P.v := Nat.zero_lt_of_lt P.uv
  unfold period
  positivity

def geom (L : ℕ) := ∑ i ∈ range L, P.v^i * P.u^(L-1-i)

lemma geom_eq (L : ℕ) :
    (P.geom L:ℤ) * ((P.v:ℤ)-P.u) = (P.v:ℤ)^L - (P.u:ℤ)^L := by
  unfold geom
  push_cast
  exact geom_sum₂_mul ..

private lemma mod_identity {p L : ℕ} [Fact p.Prime] :
    (P.geom L : ZMod p) * ((P.v : ZMod p)-P.u) = (P.v:ZMod p)^L - (P.u:ZMod p)^L := by
  unfold geom
  push_cast
  exact geom_sum₂_mul ..

private lemma not_both {p : ℕ} (hp : p.Prime) (hu : (P.u : ZMod p) = 0)
    (hv : (P.v : ZMod p) = 0) : False :=
  hp.not_dvd_one (by
    rw [← P.cop.gcd_eq_one]
    exact Nat.dvd_gcd ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hu)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hv))

lemma cop_v {L : ℕ} (hl : 0 < L) : (P.geom L).Coprime P.v := by
  refine Nat.coprime_of_dvd fun p hp hd hv ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  have h₁ := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hd
  have h₂ := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hv
  have he := P.mod_identity (p := p) (L := L)
  rw [h₁,h₂,zero_mul,zero_pow hl.ne',zero_sub] at he
  exact P.not_both hp (eq_zero_of_pow_eq_zero (neg_eq_zero.mp he.symm)) h₂

lemma cop_g {L : ℕ} (hl : P.valid L) : (P.geom L).Coprime P.g := by
  obtain ⟨t,rfl⟩ := hl
  refine Nat.coprime_of_dvd fun p hp hd hg ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  let n := t*P.g.factorial
  have h₀ := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hd
  have h₁ : p ∣ n := dvd_mul_of_dvd_right
    (Nat.dvd_factorial hp.pos (Nat.le_of_dvd P.gp hg)) _
  have h₂ : p-1 ∣ n := dvd_mul_of_dvd_right
    (Nat.dvd_factorial (Nat.sub_pos_of_lt hp.one_lt) (by have := Nat.le_of_dvd P.gp hg; omega)) _
  have ht (x : ZMod p) (hx : x ≠ 0) : x ^ n = 1 := by
    obtain ⟨q,hq⟩ := h₂
    rw [hq,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  have hs (x : ZMod p) : x^(n+1) = x := by
    rw [pow_succ]
    by_cases hx : x = 0
    · simp [hx]
    rw [ht x hx,one_mul]
  have he := P.mod_identity (p := p) (L := n+1)
  rw [h₀,zero_mul,hs,hs] at he
  have heq := sub_eq_zero.mp he.symm
  have hx : (P.u : ZMod p) ≠ 0 := fun h ↦ P.not_both hp h (heq.trans h)
  have he' : (P.geom (n+1) : ZMod p) = ∑ _i ∈ range (n+1), (1 : ZMod p) := by
    unfold geom
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [heq,← pow_add,show i+(n-i)=n by have := mem_range.mp hi; omega,ht _ hx]
  rw [h₀,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h₁] at he'
  simp at he'

end Bases
end Box.Lattice

end RokickiConstant.GapModel
