/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridMinorant

/-! # Uniform conclusions across all choices of moduli -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open MeasureTheory ErdosPrimeSeries

lemma aligned_level (j : ℕ) : aligned (minorant (j+1)) :=
  minorant_aligned _ (by simp)

lemma family_null (hg : fixedClusters) : volume family = 0 := by
  let U (j : ℕ) := {u | ∃ x, realizes (minorant (j+1)) x u}
  have hU : volume (⋃ j, U j) = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    obtain ⟨hm,hd,hl⟩ := aligned_level j
    exact binaryGridLaw_proof hg _ hm hd hl
  refine measure_mono_null ?_ hU
  rintro u ⟨x,hx⟩
  obtain ⟨j,hj⟩ := (flexible_uniform hx).exists
  exact Set.mem_iUnion.mpr ⟨j,x,hj⟩

lemma common_grid {x z : ℕ → ℕ} {u v : ℝ} (hx : flexible x u) (hz : flexible z v) :
    ∃ a, aligned a ∧ realizes a x u ∧ realizes a z v := by
  obtain ⟨j,h₁,h₂⟩ := ((flexible_uniform hx).and (flexible_uniform hz)).exists
  exact ⟨_,aligned_level j,h₁,h₂⟩

lemma prime_mem_family : primeSeries ∈ family :=
  ⟨primes,aligned_flexible (aligned_level 0) (prime_realizes _)⟩

theorem familyLaw_proof : familyLaw := by
  intro hg
  refine ⟨family_null hg,?_,?_⟩
  · rintro u ⟨x,hx⟩ v ⟨z,hz⟩
    obtain ⟨a,ha,hu,hv⟩ := common_grid hx hz
    exact gridOrbitLaw_proof hg a ha x z u v hu hv
  intro r
  constructor
  · rintro ⟨u,⟨x,hx⟩,v,⟨z,hz⟩,he⟩
    obtain ⟨a,ha,hu,hv⟩ := common_grid hx hz
    exact (rational_difference_iff hg ha r).mp ⟨x,z,u,v,hu,hv,he⟩
  intro h
  obtain ⟨x,z,u,v,hx,hz,he⟩ := (rational_difference_iff hg (aligned_level 0) r).mpr h
  exact ⟨u,⟨x,aligned_flexible (aligned_level 0) hx⟩,
    v,⟨z,aligned_flexible (aligned_level 0) hz⟩,he⟩

/-- A sufficient condition in terms of an arbitrary modulus, with no
monotonicity or bounded step size in its factorization at two. -/
theorem mem_family_of_modulus {x Q : ℕ → ℕ} {u : ℝ}
    (hx : StrictMono x) (hu : HasSum (term x) u)
    (hb : ∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, |(x i:ℝ)-primes i| ≤ A*log i)
    (he : ∀ᶠ i : ℕ in atTop, x i ≡ primes i [MOD Q i])
    (hq : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∃ e : ℕ,
      log i ≤ C*(2:ℝ)^e ∧ 2^e ∣ Q i) : u ∈ family := by
  obtain ⟨C,hc,hq'⟩ := hq
  refine ⟨x,hx,hu,hb,C,hc,?_⟩
  filter_upwards [he,hq'] with i hi hd
  obtain ⟨e,hl,h⟩ := hd
  exact ⟨e,hl,hi.of_dvd h⟩

end MovingMod

end RokickiConstant.GapModel
