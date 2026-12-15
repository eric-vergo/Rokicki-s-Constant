/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandAnchorTargets
import research.PrimeLagBandMass
import research.PrimeLagBandSlots

/-! # Uniform residues for a family of disjoint blocks of primes -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {B : Finset ℕ} {ι : Type} [Fintype ι] {s : ι → Finset ℕ}

theorem average_parts (hb : ∀ p ∈ B, Nat.Prime p) (hs : univ.biUnion s = B)
    (hd : Set.PairwiseDisjoint (↑(univ : Finset ι)) s) (units : Bool)
    (f : ι → ℕ → ℝ) (hf : ∀ i u, f i u = f i (u % period (s i))) :
    average units (period B) (fun u ↦ ∏ i, f i u) =
      ∏ i, average units (period (s i)) (f i) := by
  classical
  let A := residues units (period B)
  let U (i) := residues units (period (s i))
  have sub (i) : s i ⊆ B := by
    rw [← hs]
    exact subset_biUnion_of_mem _ (mem_univ i)
  have prime (i) (p) (hp : p ∈ s i) := hb p (sub i hp)
  have hv : A.card = ∏ i, (U i).card := by
    have h (C : Finset ℕ) (hc : ∀ p ∈ C, Nat.Prime p) :
        (residues units (period C)).card = ∏ p ∈ C, (classes units p).card := by
      rw [residue_count hc,prod_coe_sort C (fun p ↦ (classes units p).card)]
    simp only [A,U,h B hb,fun i ↦ h (s i) (prime i)]
    rw [← prod_biUnion hd,hs]
  have hu (v : ↥A) : v.val < period B := by
    have h := v.property
    cases units <;> simp [A,residues] at h ⊢ <;> tauto
  have hr (v : ↥A) (i : ι) : v.val % period (s i) ∈ U i := by
    have hlt := Nat.mod_lt v.val (period_squarefree (prime i)).ne_zero.bot_lt
    by_cases hun : units = true
    · have h := v.property
      simp only [A,residues,hun,if_true,mem_filter] at h
      have hc := h.2.of_dvd_right (show period (s i) ∣ period B from
        prod_dvd_prod_of_subset _ _ _ (sub i))
      have he : v.val % period (s i) ≡ v.val [MOD period (s i)] := Nat.mod_mod ..
      simp only [U,residues,hun,if_true,mem_filter,mem_range]
      exact ⟨hlt,Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans hc.gcd_eq_one)⟩
    simp [U,residues,hun,hlt]
  let F : ↥A → (∀ i, ↥(U i)) := fun v i ↦ ⟨_,hr v i⟩
  have hF : Function.Bijective F := by
    apply (Fintype.bijective_iff_injective_and_card F).mpr
    refine ⟨fun v w h ↦ Subtype.ext (Nat.ModEq.eq_of_lt_of_lt
      (period_congr hb fun p hp ↦ ?_) (hu v) (hu w)),?_⟩
    · rw [← hs] at hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      have he : v.val ≡ w.val [MOD period (s i)] := congrArg Subtype.val (congrFun h i)
      exact he.of_dvd (dvd_prod_of_mem (fun p ↦ p) hi)
    simp only [Fintype.card_coe,Fintype.card_pi,hv]
  let e := Equiv.ofBijective F hF
  let g (i : ι) (u : ↥(U i)) := f i u.val
  unfold average
  rw [prod_div_distrib,show (residues units (period B)).card = _ from hv,Nat.cast_prod]
  congr 1
  rw [← sum_coe_sort]
  refine Eq.trans ?_ ((e.sum_comp (fun v ↦ ∏ i, g i (v i))).trans
    ((Fintype.prod_sum g).symm.trans (prod_congr rfl fun i _ ↦ sum_coe_sort _ _)))
  exact sum_congr rfl fun v _ ↦ prod_congr rfl fun i _ ↦ hf i v.val

theorem truncated_period (B : Finset ℕ) (L u a : ℕ) :
    truncated B L (u+a) = truncated B L (u%period B+a) := by
  refine sum_congr rfl fun s hs ↦ prod_congr rfl fun p hp ↦ ?_
  have hd : p ∣ period B := dvd_prod_of_mem (fun i ↦ i)
    (mem_powerset.mp (mem_filter.mp hs).1 hp)
  rw [periodic_term p u,periodic_term p (u%period B),Nat.mod_mod_of_dvd _ hd]

theorem anchorIdentity_proof : anchorIdentity := by
  intro y a
  let f (j : Fin (y+1)) (u : ℕ) :=
    ∏ i, truncated (primes y j.val) (20+j.val) (u+a i)
  have hf (j u) : f j u = f j (u % period (primes y j.val)) :=
    prod_congr rfl fun _ _ ↦ truncated_period ..
  have he (u : ℕ) : ∏ i, test y 20 (u+a i) = ∏ j, f j u := by
    unfold test f
    rw [prod_comm,← Fin.prod_univ_eq_prod_range]
  unfold anchorMean jointMean
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [he]
  exact average_parts all_prime (prime_band_cover y) (prime_band_disjoint y) true f hf

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.anchorIdentity_proof
