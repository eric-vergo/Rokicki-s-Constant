/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftReserve
import research.GapLiftScales

/-! # Jointly independent higher integer bases at a prescribed binary total -/

namespace RokickiConstant.GapModel
open ErdosPrimeSeries

theorem independentIntervalLaw_proof : independentIntervalLaw := by
  intro M N hm
  obtain ⟨a,l,r,hl,ha,hf,h⟩ := reserveLaw_proof M N hm
  let t := ∑' n, term a n
  refine ⟨l+t,r+t,by linarith,?_⟩
  intro y hy K hK
  have hy' : y-t ∈ Set.Icc l r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨z,hz,hs⟩ := h _ hy'
  have hg := (responseLaw_proof z a hz.summable ha hf).1
  obtain ⟨s,hind⟩ := (scalesLaw_proof _ hg K).nonempty
  exact ⟨_,by simpa only [t,sub_add_cancel] using hs s,hind⟩

theorem independentRationalLaw_proof : independentRationalLaw := by
  intro M N hm
  obtain ⟨a,b,hab,hs⟩ := independentIntervalLaw_proof (M*4) (N+1) (by positivity)
  obtain ⟨q,hq,hnd⟩ := exists_rat_off_grid hab primeSeries
  have ha : primeSeries ≤ a := by
    let K := (algebraMap ℚ ℝ).fieldRange
    let _ : Countable K := (Set.countable_range (algebraMap ℚ ℝ)).to_subtype
    obtain ⟨x,⟨_,_,hv,_,_,ht,_⟩,_⟩ := hs a ⟨le_rfl,hab.le⟩ K
    exact (summable_primeSeries.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hv i).1) (by positivity)) ht.summable).trans_eq ht.tsum_eq
  refine ⟨q,ha.trans_lt hq.1,hnd,?_⟩
  intro K hK
  obtain ⟨x,⟨hm',hp,hv,hr⟩,hi⟩ := hs q ⟨hq.1.le,hq.2.le⟩ K
  have hf (i) : x i ≡ primes i [MOD 4] := (hv i).2.of_dvd (dvd_mul_left ..)
  exact ⟨x,⟨hm',hp,fun i ↦ ⟨(hv i).1,(hv i).2.of_dvd (dvd_mul_right ..)⟩,hr⟩,
    hf,reading_eq hf,hi⟩

end RokickiConstant.GapModel
