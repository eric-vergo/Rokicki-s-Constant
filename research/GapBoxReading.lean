/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxReadingTargets
import research.GapLiftFilter

/-! # Field transfer for any sequence with eventual congruences -/

open Filter Finset
namespace RokickiConstant.GapModel
namespace Box

private lemma mem_tail {α : Type} [Finite α] {b : ℕ} (hb : 2 ≤ b)
    (f : ℕ → α) (w : α → ℚ) (k : ℕ) (K : IntermediateField ℚ ℝ) :
    (∑' i : ℕ, (w (f i) : ℝ) / b^(i+1)) ∈ K ↔
      (∑' i : ℕ, (w (f (i+k)) : ℝ) / b^(i+1)) ∈ K := by
  let u := ∑ i ∈ range k, w (f i) / (b:ℚ)^(i+1)
  have hu : (u:ℝ) ∈ K := by simp
  have hp : (b:ℝ)^k ∈ K := by
    have hr (q : ℚ) : (q:ℝ) ∈ K := by simp
    simpa using hr ((b:ℚ)^k)
  have hz : (b:ℝ)^k ≠ 0 := by positivity
  have hs := summable_comp_div_pow hb f (fun a ↦ (w a : ℝ))
  have he : (∑' i : ℕ, (w (f i) : ℝ) / b^(i+1)) = (u:ℝ) +
      (∑' i : ℕ, (w (f (i+k)) : ℝ) / b^(i+1)) / b^k := by
    rw [← hs.sum_add_tsum_nat_add k,← tsum_div_const]
    have hx : (∑ i ∈ range k, (w (f i) : ℝ) / b^(i+1)) = u := by simp [u]
    rw [hx]
    congr 1
    refine tsum_congr fun i ↦ ?_
    rw [div_div,← pow_add,Nat.add_right_comm i k 1]
  rw [he]
  constructor
  · intro h
    rw [add_comm] at h
    have hv := K.sub_mem h hu
    rw [add_sub_cancel_right] at hv
    simpa only [div_mul_cancel₀ _ hz] using K.mul_mem hv hp
  · exact fun h ↦ K.add_mem hu (K.div_mem h hp)

theorem membershipLaw_proof : membershipLaw := by
  intro x hx m hm b hb K
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hx m (NeZero.pos m))
  let k := max t m
  have ha : aligned x m k :=
    fun i hi ↦ ⟨ht i ((le_max_left ..).trans hi),late_prime_unit ((le_max_right ..).trans hi)⟩
  constructor
  · intro w
    rw [← filtered_primes]
    unfold filteredReading
    rw [mem_tail hb _ _ (kept x m k),mem_tail hb (letter primes m) w (kept primes m k)]
    have he (n : ℕ) : letter x m (n+kept x m k) = letter primes m (n+kept primes m k) := by
      apply Units.ext
      rw [letter_tail (unit_of_aligned ha),letter_tail (k := k) (fun i hi ↦ (ha i hi).2)]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr (ha _ (by omega)).1
    simp only [he]
  · intro w
    let F (z : ℕ → ℕ) (i : ℕ) : Fin m := ⟨z i % m,Nat.mod_lt _ (NeZero.pos _)⟩
    have he (i : ℕ) : F x (i+t) = F primes (i+t) := Fin.ext (ht _ (by omega))
    exact (mem_tail hb (F x) (fun a ↦ w a.val) t K).trans (by
      simp only [he]
      exact (mem_tail hb (F primes) (fun a ↦ w a.val) t K).symm)

theorem familyLaw_proof : familyLaw := by
  intro x hx T ι τ m b hm w r c v hb hr hc
  apply eq_of_forall_ge_iff
  intro K
  have hu (i : ι) := (membershipLaw_proof x hx (m i) (b i) (hb i) K).1 (w i)
  have ha (j : τ) : allReading x (r j) (c j) (v j) ∈ K ↔
      allReading primes (r j) (c j) (v j) ∈ K := by
    let _ : NeZero (r j) := ⟨(hr j).ne'⟩
    exact (membershipLaw_proof x hx (r j) (c j) (hc j) K).2 (v j)
  simp only [IntermediateField.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff,
    SetLike.mem_coe,hu,ha]

lemma contains_of_stable {x : ℕ → ℕ} (hx : stable x) (T : Set ℝ) :
    containsReadings (sourceField T) x := by
  intro m hm b hb
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m-1,by have := NeZero.pos m; omega⟩
  obtain ⟨c,rfl⟩ : ∃ c : ℕ, b = c + 2 := ⟨b-2,by omega⟩
  have hs {v : ℝ} (hv : v ∈ residueSources) : v ∈ sourceField T :=
    IntermediateField.mem_adjoin_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Or.inr hv)))
  obtain ⟨hu,ha⟩ := membershipLaw_proof x hx (r+1) (c+2) hb (sourceField T)
  exact ⟨fun w ↦ (ha w).mpr (hs (Set.mem_iUnion₂.mpr ⟨r,c,Or.inl ⟨w,rfl⟩⟩)),
    fun w ↦ (hu w).mpr (hs (Set.mem_iUnion₂.mpr ⟨r,c,Or.inr ⟨w,rfl⟩⟩))⟩

end Box

end RokickiConstant.GapModel
