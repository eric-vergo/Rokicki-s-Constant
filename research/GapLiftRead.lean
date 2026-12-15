/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftReadTargets

/-! # A finite rational shift for every all-index residue reading -/

open Filter Finset
namespace RokickiConstant.GapModel

theorem allReadingLaw_proof : allReadingLaw := by
  intro M N x y hx m hm
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hx.2.2.2.1 m hm)
  refine ⟨k,fun b hb w ↦ ?_⟩
  let f (z : ℕ → ℕ) (i : ℕ) := (w (z i % m) : ℝ) / b^(i+1)
  let r : ℚ := ∑ i ∈ range k, (w (x i % m) - w (primes i % m)) / (b:ℚ)^(i+1)
  have hs (z : ℕ → ℕ) : Summable (f z) :=
    summable_comp_div_pow hb (fun i ↦ (⟨z i % m, Nat.mod_lt _ hm⟩ : Fin m))
      (fun j ↦ (w j.val : ℝ))
  have ht : (∑' i, f x (i+k)) = ∑' i, f primes (i+k) := by
    refine tsum_congr fun i ↦ ?_
    have he : x (i+k) % m = primes (i+k) % m := hk _ (Nat.le_add_left ..)
    simp only [f,he]
  have hp : (r:ℝ) = (∑ i ∈ range k, f x i) - ∑ i ∈ range k, f primes i := by
    simp [r,f,sub_div,sum_sub_distrib]
  have he : allReading x m b w = allReading primes m b w + r := by
    change (∑' i, f x i) = (∑' i, f primes i) + (r:ℝ)
    rw [← (hs x).sum_add_tsum_nat_add k,← (hs primes).sum_add_tsum_nat_add k,ht,hp]
    ring
  refine ⟨he,?_⟩
  rw [he]
  exact ⟨fun h ↦ by simpa using h.sub_ratCast r,fun h ↦ h.add_ratCast r⟩

theorem residueTransferLaw_proof : residueTransferLaw := by
  intro M N x y hx m b hm hb
  obtain ⟨_,h⟩ := allReadingLaw_proof hx m (by omega)
  have ht := (h b (by omega) (fun a ↦ (a : ℚ))).2
  simpa only [allReading, Rat.cast_natCast] using
    ht.mpr (by simpa only [allReading, Rat.cast_natCast, primes,Real.residueConstant]
      using Real.irrational_residueConstant hm hb)

end RokickiConstant.GapModel
