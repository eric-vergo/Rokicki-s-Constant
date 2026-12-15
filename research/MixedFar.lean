/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFarRatio
import research.MixedFarStripTargets
import research.MixedClusterDivisor

/-! # The precision of a single edge constrains all displacements -/

open Filter Real
namespace RokickiConstant.MixedPower

private theorem far_period {k n L q : ℕ} (hkL : k ≤ L) (hk : 2 ≤ k)
    (hq : 0 < q) (h₂ : q.Coprime 2)
    (hp : ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] → L < P^7) (hs : edgeSystem k n q) :
    ∃ P : ℕ, L < P^7 ∧ P ≤ q ∧
      (∀ a b c d : ℕ × ℕ, mixedEdge k n a b → mixedEdge k n c d →
        (P:ℤ) ∣ ((a.1:ℤ)-b.1)*((c.2:ℤ)-d.2) - ((c.1:ℤ)-d.1)*((a.2:ℤ)-b.2)) ∧
      ∀ i j r : ℕ, mixedEdge k n (i,j) (i+r,j) → P ∣ r := by
  have hq' : 1 < q := by
    by_contra! hh
    have ht := hp 1 (by decide) (by simp [Nat.ModEq,show q = 1 by omega])
    simp at ht
    omega
  let P := orderOf (2 : ZMod q)
  have he : (2 : ZMod q)^q.totient = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient h₂.symm)
  have ht := Nat.totient_pos.mpr (Nat.zero_lt_of_lt hq')
  have hf : IsOfFinOrder (2 : ZMod q) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,ht,he⟩
  have hP : L < P^7 := by
    apply hp _ hf.orderOf_pos
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  have hle : P ≤ q := (Nat.le_of_dvd ht (orderOf_dvd_of_pow_eq_one he)).trans (Nat.totient_le q)
  obtain ⟨-,hd,hr⟩ := edge_lattice hq h₂ (fun p h₁ h₂ ↦ hkL.trans_lt (hp p h₁ h₂)) hs
  refine ⟨P,hP,hle,hd,?_⟩
  intro i j r hh
  have h₁ : observedDisplacement k n (k+r,k) := by
    refine ⟨_,_,edge_symm hh,?_,?_⟩ <;> dsimp <;> omega
  have h₂ : observedDisplacement k n (k,k) := by
    obtain ⟨m,hu,-⟩ := hh
    exact ⟨(i,j),(i,j),⟨m,hu,hu⟩,Nat.add_comm _ _,Nat.add_comm _ _⟩
  have hh' : k ≡ k+r [MOD P] := hr _ _ h₂ h₁ rfl
  rw [Nat.modEq_iff_dvd,Nat.cast_add,add_sub_cancel_left] at hh'
  exact Int.natCast_dvd_natCast.mp hh'

/-- Keep the common modulus for comparisons of two arbitrary displacements. -/
theorem mixedFarWitness_of_grid (h : Stammer.proportionalGridLaw) :
    ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n L : ℕ, n ≤ C*k → k ≤ L →
      ∀ u v : ℕ × ℕ, u ≠ v → u.1 ≤ k → u.2 ≤ k → v.1 ≤ k → v.2 ≤ k →
        mixedEdge L n u v →
        ∃ q P : ℕ, L < P^7 ∧ P ≤ q ∧ q ≤ 2^(4*k) ∧ q.Coprime 2 ∧ edgeSystem k n q ∧
          (∀ a b c d : ℕ × ℕ, mixedEdge k n a b → mixedEdge k n c d →
            (P:ℤ) ∣ ((a.1:ℤ)-b.1)*((c.2:ℤ)-d.2) - ((c.1:ℤ)-d.1)*((a.2:ℤ)-b.2)) ∧
          ∀ i j r : ℕ, mixedEdge k n (i,j) (i+r,j) → P ∣ r := by
  intro C
  obtain ⟨N,hN⟩ := eventually_atTop.mp (exclude_cell_period h (C+4))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with
    k hk hk' n L hn hkL u v hne hu hu' hv hv' he
  obtain ⟨D,z,hD,hb,hz,hs⟩ := far_ratio hk' hkL hne hu hu' hv hv' he
  let t := D.factorization 2
  let q := ordCompl[2] D
  have hq : 0 < q := Nat.ordCompl_pos 2 hD.ne'
  have ht : 2^t*q = D := Nat.ordProj_mul_ordCompl_eq_self ..
  have hd : q ∣ D := by rw [← ht]; exact dvd_mul_left _ _
  have hle : 2^t ≤ 2^(4*k) := (Nat.le_of_dvd hD (show 2^t ∣ D from ⟨q,ht.symm⟩)).trans hb
  have ht' : t ≤ 4*k := le_of_not_gt fun hh ↦
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hh).not_ge hle
  have hn' : n+t ≤ (C+4)*L := by
    apply le_trans _ (Nat.mul_le_mul_left _ hkL)
    rw [add_mul]
    exact Nat.add_le_add hn ht'
  have hz' : |q*(2:ℝ)^(n+t)*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*L) := by
    rw [← ht] at hz
    push_cast at hz
    rw [pow_add]
    convert hz using 4
    ring
  have hs' : edgeSystem k n q := fun a b hh ↦ Nat.ModEq.of_dvd hd (hs a b hh)
  obtain ⟨P,hP,hqP,hh⟩ := far_period hkL hk' hq (Nat.coprime_ordCompl Nat.prime_two hD.ne').symm
    (hN L (hk.trans hkL) (n+t) q hn' hq z hz') hs'
  exact ⟨q,P,hP,hqP,(Nat.le_of_dvd hD hd).trans hb,
    (Nat.coprime_ordCompl Nat.prime_two hD.ne').symm,hs',hh⟩

theorem mixedFarStrip_of_grid (h : Stammer.proportionalGridLaw) : mixedFarStripLaw := by
  intro C
  filter_upwards [mixedFarWitness_of_grid h C] with k hk n L hn hkL u v hne hu hu' hv hv' he
  obtain ⟨q,P,hP,hq,hb,-,-,hh⟩ := hk n L hn hkL u v hne hu hu' hv hv' he
  exact ⟨P,hP,hq.trans hb,hh⟩

theorem mixedFar_of_strip (h : mixedFarStripLaw) : mixedFarLaw := by
  intro C
  filter_upwards [h C] with k hk n L hn hkL u v hne hu hu' hv hv' he
  obtain ⟨P,hP,hb,hd,-⟩ := hk n L hn hkL u v hne hu hu' hv hv' he
  exact ⟨P,hP,hb,hd⟩

end RokickiConstant.MixedPower
