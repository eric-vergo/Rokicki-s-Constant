/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapHighBits
import research.GapSparseModel

/-! # One rational model preserving the prescribed coordinates and all bounded patterns -/

open Filter
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

theorem jointSparseLaw_proof : jointSparseLaw := by
  intro M K N h hm hh
  obtain ⟨H,C,a,b,n₀,hH,hmono,hg,hcap,hC,hab,hs⟩ :=
    sparseModelLaw_proof (M*4*2^K) (N+1) h (by positivity) hh
  have hbase : primeSeries ≤ a := by
    obtain ⟨y, ⟨_,_,_,hy,_,ht⟩, _⟩ := hs a ⟨le_rfl, hab.le⟩
    exact (summable_primeSeries.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hy i).1) (by positivity)) ht.summable).trans_eq ht.tsum_eq
  obtain ⟨q, hq, hnd⟩ := exists_rat_off_grid hab primeSeries
  obtain ⟨x, ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩, hpat, hcount⟩ := hs q ⟨hq.1.le,hq.2.le⟩
  have he : agrees x := fun k ↦ h₅ (2^k) (by positivity)
  have hf (n : ℕ) : x n ≡ primes n [MOD 4] :=
    (h₃ n).of_dvd (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hd := frequent_changes he h₆ hnd
  refine ⟨H,x,q,C,hH,hmono,hg,hcap,⟨h₁,h₂,fun n ↦ (h₃ n).of_dvd ?_,h₄,h₅,h₆⟩,
    (h₂ 0 (by omega)).trans Nat.nth_prime_zero_eq_two, hbase.trans_lt hq.1, hnd, hf,
    reading_eq hf, ?_, ?_, hd.1, hd.2, hpat, hC, eventually_atTop.mpr ⟨n₀,hcount⟩⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · intro j hj
    refine tsum_congr fun n ↦ ?_
    have ht := bit_eq (x := x) (k := n) (j := j)
      ((h₃ (n+1)).of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 hj) _))
    rw [ht]
  · intro j
    obtain ⟨z,k,hk⟩ := coordinate_shift he j
    refine ⟨k,z,?_⟩
    rw [hk, add_sub_cancel_left]
    field_simp

end RokickiConstant.GapModel
