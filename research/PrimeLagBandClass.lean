/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandClassTargets
import research.PrimeLagBandAnchor

/-! # Uniform unit residues descend to every supported modulus -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem unit_count (m : ℕ) : (residues true m).card = m.totient := by
  rw [Nat.totient_eq_card_coprime]
  simp only [residues,if_true]
  exact congrArg card (filter_congr fun _ _ ↦ Nat.coprime_comm)

theorem unit_one {m : ℕ} (hm : 0 < m) : average true m (fun _ ↦ 1) = 1 := by
  have h : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  rw [average,sum_const,nsmul_eq_mul,mul_one,unit_count,div_self h]

theorem restrictMeanLaw_proof : restrictMeanLaw := by
  intro B hb m hd f hf
  have hs := (period_squarefree hb).squarefree_of_dvd hd
  let S := m.primeFactors
  have hu : S ⊆ B := by
    rw [← show (period B).primeFactors = B from Nat.primeFactors_prod hb]
    exact Nat.primeFactors_mono hd (period_squarefree hb).ne_zero
  have hq : period S = m := Nat.prod_primeFactors_of_squarefree hs
  let s (b : Bool) := if b then S else B \ S
  let g (b : Bool) (x : ℕ) := if b then f x else 1
  have h₁ : univ.biUnion s = B := by
    ext p
    simp only [mem_biUnion,mem_univ,true_and,Bool.exists_bool,s,if_true,Bool.false_eq_true,
      if_false,mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left (fun h ↦ hu h),fun h ↦
      (em (p ∈ S)).elim Or.inr (fun hn ↦ Or.inl ⟨h,hn⟩)⟩
  have h₂ : Set.PairwiseDisjoint (↑(univ : Finset Bool)) s := by
    intro i _ j _ hij
    cases i <;> cases j
    · contradiction
    · exact sdiff_disjoint
    · exact sdiff_disjoint.symm
    contradiction
  have h₃ (b : Bool) (u : ℕ) : g b u = g b (u % period (s b)) := by
    cases b
    · rfl
    change f u = f (u%period S)
    rw [hq]
    exact hf _ _ (Nat.ModEq.symm (show u%m ≡ u [MOD m] from Nat.mod_mod ..))
  have h₄ : 0 < period (B \ S) :=
    (period_squarefree (fun _ h ↦ hb _ (mem_sdiff.mp h).1)).ne_zero.bot_lt
  simpa only [Fintype.prod_bool,g,s,if_true,Bool.false_eq_true,if_false,mul_one,hq,unit_one h₄]
    using average_parts hb h₁ h₂ true g h₃

theorem unit_class {m v : ℕ} (hm : 0 < m) (hv : m.Coprime v) :
    average true m (fun u ↦ if u ≡ v [MOD m] then 1 else 0) = 1 / (m.totient:ℝ) := by
  have h₁ : v%m ∈ residues true m := by
    have he : v%m ≡ v [MOD m] := Nat.mod_mod ..
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans hv.symm.gcd_eq_one)⟩
  rw [average,unit_count,sum_eq_single_of_mem _ h₁]
  · rw [if_pos (show v%m ≡ v [MOD m] from Nat.mod_mod ..)]
  intro u hu hn
  have hlt := mem_range.mp (mem_filter.mp hu).1
  exact if_neg (fun he ↦ hn ((Nat.mod_eq_of_lt hlt).symm.trans he))

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.restrictMeanLaw_proof
