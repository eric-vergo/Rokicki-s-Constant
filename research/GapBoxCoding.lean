/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxLattice

/-! # A rectangle of exact values from a single endpoint per block -/

open Filter Topology
namespace RokickiConstant.GapModel
namespace Box

theorem codingLaw_proof : codingLaw := by
  intro b c hb hc h P
  obtain ⟨r,⟨x,y⟩,hp⟩ := nonempty_interior_of_iUnion_of_closed
    (P.closed_translate hb hc) (P.full_union hb hc h)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let u := r.1 / (b:ℝ)^P.edge 0
  let v := r.2 / (c:ℝ)^P.edge 0
  refine ⟨x-u,x-u+ε/2,y-v,y-v+ε/2,by linarith,by linarith,?_⟩
  intro z hz t ht
  have hm : (z+u,t+v) ∈ P.translated b c r := by
    apply hε
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,abs_lt]
    constructor <;> constructor <;> linarith [hz.1,hz.2,ht.1,ht.2]
  obtain ⟨d,hd⟩ := hm
  obtain ⟨hx,hy⟩ := Prod.mk.inj hd
  exact ⟨d,add_right_cancel hx,add_right_cancel hy⟩

/-- A finite signed control at bases two and three with two places.
The digit 23 simultaneously represents −1 modulo 4 and 5 modulo 9. -/
example : (23:ℕ) < (2*3)^2 ∧ ((-1:ℤ) = 23 + 2^2*(-6)) ∧
    ((5:ℤ) = 23 + 3^2*(-2)) := by decide

end Box

end RokickiConstant.GapModel
