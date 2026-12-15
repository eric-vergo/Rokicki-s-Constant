/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeOutput

/-! # Simultaneous prescription in two distinct integer bases -/

open Filter Real
namespace RokickiConstant.GapModel
namespace Box.Lattice

theorem distinctLaw_proof : distinctLaw := by
  intro b c M N hb h hm
  obtain ⟨A⟩ := bases hb h
  have hc := A.hi
  have hB := A.big.trans_le A.factor_ge
  obtain ⟨W⟩ := wheel_exists (A.factor*(4*M)) (N+1) (by positivity)
  let S : Schedule A (4*M) (N+1) := ⟨⟨hB,by positivity,W⟩⟩
  obtain ⟨l,r,s,t,hl,hs,hf⟩ := S.scheme.rectangle
  let a := ∑' i, entry b S.padded i
  let e := ∑' i, entry c S.padded i
  refine ⟨a+l,a+r,e+s,e+t,by linarith,by linarith,?_⟩
  intro y hy z hz
  obtain ⟨d,hd,hd'⟩ := hf (y-a) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (z-e) ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨_,S.properties d,?_,?_⟩
  · simpa only [hd,a,add_sub_cancel] using S.realize d hb
  · simpa only [hd',e,add_sub_cancel] using S.realize d hc

theorem distinctRationalLaw_proof : distinctRationalLaw := by
  intro b c M N hb h hm
  have hc := hb.trans h.le
  obtain ⟨l,u,s,t,hl,hs,hf⟩ := distinctLaw_proof b c M N hb h hm
  obtain ⟨_,h₀,h₁,h₂⟩ := hf l ⟨le_rfl,hl.le⟩ s ⟨le_rfl,hs.le⟩
  obtain ⟨q,hq,hq'⟩ := rat_choice hb hl
  obtain ⟨r,hr,hr'⟩ := rat_choice hc hs
  obtain ⟨x,hx,hy,hz⟩ := hf q ⟨hq.1.le,hq.2.le⟩ r ⟨hr.1.le,hr.2.le⟩
  exact ⟨q,r,x,hx,hy,hz,(lower hb h₀.2.2.1 h₁).trans_lt hq.1,
    (lower hc h₀.2.2.1 h₂).trans_lt hr.1,hq',hr',
    composite hx (changes hb hy (prime_sum hb) hq'),
    contains_of_stable hx.2.2.2.2.2.2.1 ∅⟩

/-- Equal bases cannot supply a nondegenerate vertical slice. -/
lemma diagonal (b : ℕ) (y z t : ℝ) (h : z < t) :
    ¬ ∀ u ∈ Set.Icc z t, ∃ x, HasSum (entry b x) y ∧ HasSum (entry b x) u := by
  intro ht
  obtain ⟨_,hy,hz⟩ := ht z ⟨le_rfl,h.le⟩
  obtain ⟨_,hy',ht'⟩ := ht t ⟨h.le,le_rfl⟩
  exact h.ne ((hz.unique hy).trans (hy'.unique ht'))

/-- Dependent powers and bases having a proper common factor both qualify. -/
theorem controls (M N : ℕ) (hm : 0 < M) :
    (∃ (x : ℕ → ℕ) (q r : ℚ), output 8 M N x ∧
      HasSum (entry 2 x) q ∧ HasSum (entry 4 x) r ∧ offGrid 2 q ∧ offGrid 4 r) ∧
    (∃ (x : ℕ → ℕ) (q r : ℚ), output 24 M N x ∧
      HasSum (entry 4 x) q ∧ HasSum (entry 6 x) r ∧ offGrid 4 q ∧ offGrid 6 r) := by
  constructor
  · obtain ⟨q,r,x,hx,hy,hz,_,_,hq,hr,_⟩ :=
      distinctRationalLaw_proof 2 4 M N le_rfl (by decide) hm
    exact ⟨x,q,r,hx,hy,hz,hq,hr⟩
  · obtain ⟨q,r,x,hx,hy,hz,_,_,hq,hr,_⟩ :=
      distinctRationalLaw_proof 4 6 M N (by decide) (by decide) hm
    exact ⟨x,q,r,hx,hy,hz,hq,hr⟩

end Box.Lattice

end RokickiConstant.GapModel
