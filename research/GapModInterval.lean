/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModRoom
import research.GapModRate
import research.GapModFill

/-! # A sharp interval benchmark for moving moduli -/

open Filter Real
namespace RokickiConstant.GapModel
namespace MovingMod

theorem powerLaw_proof : powerLaw := by
  intro Q hm hp hr θ ht hu h N
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨P⟩ := exists_plan hm hp hr ht hu (width_budget ht hu hc hh) (N+1)
  let a := ∑' i, term (base Q P.A) i
  refine ⟨a,a+P.weight 0,lt_add_of_pos_right _ (P.weight_pos _),?_⟩
  intro y hy
  obtain ⟨d,hd,hs⟩ := P.fill (y := y-a) ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
  refine ⟨P.seq d,P.strict hd,fun i hi ↦ P.early d ((Nat.lt_succ_of_le hi).trans_le P.start),
    P.lower d,P.congr d,?_,by simpa only [a,add_sub_cancel] using hs,
    negligible_of_tiny P.tiny (fun i ↦ ⟨P.lower d i,P.bound hd i⟩),
    fun _ hv ↦ P.rate d hv⟩
  intro ε hε
  filter_upwards [P.tiny ε hε,loglog_grows.eventually_ge_atTop 0] with i hi hl
  refine (mul_le_mul_of_nonneg_right ?_ hl).trans hi
  rw [sub_le_iff_le_add,add_comm _ (primes i:ℝ)]
  exact_mod_cast P.bound hd i

theorem benchmarkLaw_proof : benchmarkLaw := by
  obtain ⟨c,hc,h⟩ := small_room
  refine ⟨c,hc,fun Q hm hp hs ↦ ⟨h Q hs,?_⟩⟩
  have hb := powerLaw_proof Q hm hp (h Q hs) 0 le_rfl zero_lt_one
    ⟨c,hc,by simpa [small] using hs⟩
  simpa using hb

/-- Every exhibited interval admits a rational witness with infinitely many
actual edits. No integer scaling by a power of two cancels the correction. -/
theorem rational {Q : ℕ → ℕ} {r : ℝ} (hi : interval Q r) (N : ℕ) :
    ∃ (q : ℚ) (x : ℕ → ℕ), output Q N r x q ∧ ErdosPrimeSeries.primeSeries < q ∧
      ¬dyadic (q-ErdosPrimeSeries.primeSeries) ∧ (∃ᶠ i in atTop, x i ≠ primes i) := by
  obtain ⟨l,u,hl,h⟩ := hi N
  obtain ⟨q,hq,ho⟩ := Box.rat_choice (b := 2) le_rfl hl
  obtain ⟨x,hx⟩ := h q (Set.Ioo_subset_Icc_self hq)
  obtain ⟨z,hz⟩ := h l ⟨le_rfl,hl.le⟩
  have he : Box.entry 2 = term := by funext v i; simp [Box.entry,term]
  have hs := hx.2.2.2.2.2.1
  have ht := hz.2.2.2.2.2.1
  rw [← he] at hs ht
  refine ⟨q,x,hx,?_,?_,Box.changes le_rfl hs (Box.prime_sum le_rfl) ho⟩
  · have hb := (Box.lower le_rfl hz.2.2.1 ht).trans_lt hq.1
    rw [he] at hb
    exact hb
  unfold Box.offGrid at ho
  rw [he] at ho
  simp only [Nat.cast_ofNat] at ho
  exact ho

end MovingMod

end RokickiConstant.GapModel
