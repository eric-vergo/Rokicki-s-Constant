/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedEdgeSystem
import research.MixedClusterDivisor

/-! # Simultaneous restrictions across a full binary strip -/

open Filter Finset Real
namespace RokickiConstant.MixedPower

theorem mixedShared_of_grid (h : Stammer.proportionalGridLaw) : mixedSharedLaw := by
  intro C
  filter_upwards [exclude_cell_period h C,eventually_ge_atTop 2] with k hk hk' n a b d hn ha he
  obtain ⟨m,hu,hv⟩ := he
  have he : mixedEdge k n (0,d) (a,b) := ⟨m,hu,hv⟩
  obtain ⟨hb,he'⟩ := cell_approx (i := a) (d := d) (j := b) (by omega) hu hv
  have hb' : cellMultiplier d a b ≤ 2^(3*k) := by exact_mod_cast hb
  obtain ⟨q,z,hq,hbq,hred,hz,hs⟩ := edge_ratio (n := n) hk' (cellMultiplier_pos ha d b)
    (hb'.trans (Nat.pow_le_pow_right (by decide) (by omega))) he'
  have h₂ : q.Coprime 2 := by
    have hc : 3^b ≡ 2^a * 3^d [MOD q] := by simpa using hs _ _ he
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    have hh := (hc.dvd_iff hd).mpr (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh)
  have hp := hk n q hn hq z hz
  have hq' : 1 < q := by
    by_contra! hh
    have ht := hp 1 (by decide) (by simp [Nat.ModEq,show q = 1 by omega])
    simp at ht
    omega
  obtain ⟨hP,hdet,-⟩ := edge_lattice hq h₂ hp hs
  exact ⟨q,_,z,hq',hbq.trans hb',hred,hz,h₂,hP,rfl,fun u v huv ↦
    ⟨hs _ _ huv,edge_coprime_three hs huv,fun w t hwt ↦ hdet u v w t huv hwt⟩⟩

private theorem displacement_count {k n P : ℕ}
    (hr : ∀ d e : ℕ × ℕ, observedDisplacement k n d → observedDisplacement k n e →
      d.2 = e.2 → d.1 ≡ e.1 [MOD P])
    (F : Finset (ℕ × ℕ)) (hh : ∀ d ∈ F, observedDisplacement k n d) :
    F.card ≤ (2*k+1)*(2*k/P+1) := by
  rw [← card_range (2*k+1), ← card_range (2*k/P+1), ← card_product]
  apply card_le_card_of_injOn (fun w : ℕ × ℕ ↦ (w.2,w.1/P))
  · intro w hw
    obtain ⟨u,v,⟨m,hu,-⟩,h₁,h₂⟩ := hh w hw
    exact mem_product.mpr ⟨mem_range.mpr (by change w.2 < 2*k+1; have := hu.2.1; omega),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := hu.1; omega)))⟩
  · intro u hu v hv he
    obtain ⟨hrow,hdiv⟩ := Prod.mk.inj he
    have hres : u.1 % P = v.1 % P := hr u v (hh u hu) (hh v hv) hrow
    refine Prod.ext ?_ hrow
    calc
      _ = u.1 % P + P * (u.1 / P) := (Nat.mod_add_div _ _).symm
      _ = v.1 % P + P * (v.1 / P) := by rw [hdiv,hres]
      _ = _ := Nat.mod_add_div _ _

theorem mixedDisplacement_of_grid (h : Stammer.proportionalGridLaw) : mixedDisplacementLaw := by
  intro C
  filter_upwards [exclude_cell_period h (C+4),eventually_ge_atTop 2] with k hk hk' n hn
  by_cases hex : ∃ u v : ℕ × ℕ, mixedEdge k n u v ∧ u.1 < v.1
  · obtain ⟨u,v,huv,hlt⟩ := hex
    obtain ⟨hb,he⟩ := edge_approx (by omega) huv hlt.le
    obtain ⟨D,z,hD,hbD,-,hz,hs⟩ := edge_ratio hk' (Nat.mul_pos (by positivity)
      (cellMultiplier_pos (Nat.sub_pos_of_lt hlt) _ _)) hb he
    let t := D.factorization 2
    let q := ordCompl[2] D
    have hq : 0 < q := Nat.ordCompl_pos 2 hD.ne'
    have ht : 2^t*q = D := Nat.ordProj_mul_ordCompl_eq_self ..
    have hle : 2^t ≤ 2^(4*k) :=
      (Nat.le_of_dvd hD (show 2^t ∣ D from ⟨q,ht.symm⟩)).trans (hbD.trans hb)
    have ht' : t ≤ 4*k := le_of_not_gt fun hh ↦
      (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hh).not_ge hle
    have hs' : edgeSystem k n q := fun u v hh ↦
      Nat.ModEq.of_dvd (show q ∣ D by rw [← ht]; exact dvd_mul_left _ _) (hs u v hh)
    have hz' : |q*(2:ℝ)^(n+t)*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*k) := by
      rw [← ht] at hz
      push_cast at hz
      rw [pow_add]
      convert hz using 4
      ring
    obtain ⟨hP,hd,hr⟩ := edge_lattice hq (Nat.coprime_ordCompl Nat.prime_two hD.ne').symm
      (hk (n+t) q (by rw [add_mul]; omega) hq z hz') hs'
    exact ⟨_,hP,hd,hr,displacement_count hr⟩
  have hv : ∀ u v, mixedEdge k n u v → u.1 = v.1 := by
    intro u v huv
    exact le_antisymm (le_of_not_gt fun hh ↦ hex ⟨v,u,edge_symm huv,hh⟩)
      (le_of_not_gt fun hh ↦ hex ⟨u,v,huv,hh⟩)
  have hr : ∀ d e, observedDisplacement k n d → observedDisplacement k n e →
      d.2 = e.2 → d.1 ≡ e.1 [MOD k+1] := by
    rintro d e ⟨u,v,huv,h₁,-⟩ ⟨w,t,hwt,h₂,-⟩ _
    rw [hv u v huv] at h₁
    rw [hv w t hwt] at h₂
    rw [show d.1 = e.1 by omega]
  refine ⟨k+1,lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_self_pow (by decide) _),
    ?_,hr,displacement_count hr⟩
  intro u v w t huv hwt
  simp [hv u v huv,hv w t hwt]

theorem mixedEdgeExclusion_of_displacement (h : mixedDisplacementLaw) : mixedEdgeExclusionLaw := by
  intro C
  filter_upwards [h C,eventually_gt_atTop 0] with k hk hk' n hn r s t hu hv
  obtain ⟨P,hP,hd,-⟩ := hk n hn
  have hh := hd _ _ _ _ hu hv
  dsimp at hh
  ring_nf at hh
  have hp : P ∣ 1 := by exact_mod_cast (dvd_neg.mp hh)
  rw [Nat.dvd_one.mp hp,one_pow] at hP
  omega

end RokickiConstant.MixedPower
