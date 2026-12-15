/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModDivisor

/-! # Fixed-length clusters suffice once the grid reaches logarithmic size -/

open Filter Finset Real MeasureTheory Topology
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

lemma null_grid (hg : fixedClusters) {a : ℕ → ℕ} (ha : Monotone a)
    (hd : ∀ i, a (i+1) ≤ a i+1) {C : ℝ} (hc : 0 < C)
    (hl : ∀ᶠ i : ℕ in atTop, log i ≤ C * binaryGrid a i)
    {A : ℝ} (hp : 0 < A) (D m : ℕ) : volume (bounded (binaryGrid a) A D m) = 0 := by
  obtain ⟨B,hB,hu⟩ := late_grid ha hd hc hl m
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num)).const_mul (((D:ℝ)+1)*2*A*B)
  rw [mul_zero] at ht
  have hv := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hv
  apply le_bot_iff.mp
  apply ge_of_tendsto hv
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (8*(2+2*A*B))]
    with k hk
  obtain ⟨H,hH⟩ := hg k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu k H)
  obtain ⟨n,hn,hs⟩ := hH (N+m+1)
  obtain ⟨q,hq,h₀,h₁,h₂,h₃,h₄⟩ := hN n (by omega)
  have he : (primes (n+k):ℝ) ≤ (primes n:ℝ)+q := by
    exact_mod_cast (by omega : primes (n+k) ≤ primes n+q)
  have hq' : (0:ℝ) < q := by positivity
  have hspan : 8*((primes (n+k):ℝ)-primes n+2*A*log (n+(k:ℝ))+q) ≤ (q:ℝ)*k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hq'.le)
    linarith [mul_le_mul_of_nonneg_left h₄ hp.le]
  refine (gridBoundLaw_proof _ _ hp D m n k q (by omega) (by omega) hq h₀ h₁ h₂ hspan).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_iff₀ hq').mpr h₄)
    (by positivity)) (by positivity)

theorem binaryGridLaw_proof : binaryGridLaw := by
  rintro hg a ha hd ⟨C,hc,hl⟩
  have hv : volume (⋃ D, ⋃ m, ⋃ j : ℕ, bounded (binaryGrid a) ((j:ℝ)+1) D m) = 0 :=
    measure_iUnion_null fun D ↦ measure_iUnion_null fun m ↦ measure_iUnion_null
      fun _ ↦ null_grid hg ha hd hc hl (by positivity) D m
  refine measure_mono_null ?_ hv
  rintro y ⟨x,hx,hy,hq,A,_,hA⟩
  obtain ⟨D,hD⟩ := exists_nat_gt y
  obtain ⟨j,hj⟩ := exists_nat_gt A
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hA.and hq)
  refine Set.mem_iUnion.mpr ⟨D,Set.mem_iUnion.mpr ⟨m+1,Set.mem_iUnion.mpr
    ⟨j,hD.le,x,hx,hy,?_⟩⟩⟩
  intro i hi
  obtain ⟨he,hg⟩ := hm i (by omega)
  exact ⟨he.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast (show 1 ≤ i by omega)))),hg⟩

end MovingMod

end RokickiConstant.GapModel
