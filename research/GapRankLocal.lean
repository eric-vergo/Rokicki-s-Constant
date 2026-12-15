/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankLocalTargets

/-! # A fixed wheel alone cannot rule out any even two-step innovation -/

namespace RokickiConstant.GapCarry

private theorem local_choice {M : ℕ} (hm : 0 < M) (a : ℕ → ℕ) :
    ∃ g, 0 < g ∧ g ≤ M ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → g ≡ a ℓ [MOD ℓ] := by
  have ht : ∀ i ∈ M.primeFactors, id i ≠ 0 :=
    fun _ hi ↦ (Nat.prime_of_mem_primeFactors hi).ne_zero
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a id M.primeFactors ht (by
    intro i hi j hj he
    have hp := Nat.prime_of_mem_primeFactors hi
    have hq := Nat.prime_of_mem_primeFactors hj
    exact hp.coprime_iff_not_dvd.mpr (fun hd ↦ he ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)))
  have hs : ∃ g, 0 < g ∧ g ≤ M ∧ g ≡ x [MOD M] := by
    by_cases hz : x%M=0
    · exact ⟨M,hm,le_rfl,by unfold Nat.ModEq; rw [hz,Nat.mod_self]⟩
    exact ⟨x%M,Nat.pos_of_ne_zero hz,(Nat.mod_lt _ hm).le,Nat.mod_mod _ _⟩
  obtain ⟨g,hg,hg',he⟩ := hs
  exact ⟨g,hg,hg',fun ℓ hp hd ↦ (he.of_dvd hd).trans (hx _ (hp.mem_primeFactors hd hm.ne'))⟩

theorem localStrideLaw_proof : localStrideLaw := by
  intro P D p q hp hd hD hu hq hq'
  let a (ℓ : ℕ) := if ℓ ∣ p+q+D then p else 0
  obtain ⟨g,hg,hg',ht⟩ := local_choice (by omega : 0 < 2*P) a
  have hn (ℓ : ℕ) (hl : ℓ.Prime) (hm : ℓ ∣ 2*P) : ¬ℓ ∣ p :=
    hl.coprime_iff_not_dvd.mp (hu.of_dvd_left hm)
  have h₀ : 2 ∣ 2*P := dvd_mul_right _ _
  have h₁ : ¬2 ∣ p+q+D := by
    have := hn 2 Nat.prime_two h₀
    omega
  have he : 2 ∣ g := by
    have hh := ht 2 Nat.prime_two h₀
    rw [show a 2 = 0 by simp [a,h₁]] at hh
    exact Nat.modEq_zero_iff_dvd.mp hh
  let z := q+D-2*g
  have hz : p+g+z+g = p+q+D := by unfold z; omega
  refine ⟨g,z,hg,hg',by unfold z; omega,he,by unfold z; omega,
    Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_,by unfold z; omega,by unfold z; omega⟩
  · intro ℓ hl hm hc
    have hs := ht ℓ hl hm
    have h₂ : ℓ ∣ p+a ℓ := Nat.modEq_zero_iff_dvd.mp
      ((hs.add_left p).symm.trans (Nat.modEq_zero_iff_dvd.mpr hc))
    unfold a at h₂
    split at h₂
    · rename_i hh
      rw [← two_mul] at h₂
      have ht := (hl.dvd_mul.mp h₂).resolve_right (hn ℓ hl hm)
      have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp ht
      exact h₁ (this ▸ hh)
    · exact hn ℓ hl hm (by simpa using h₂)
  · intro ℓ hl hm hc
    have hs := ht ℓ hl hm
    have h₂ : p+q+D ≡ a ℓ [MOD ℓ] := by
      rw [← hz]
      exact ((Nat.modEq_zero_iff_dvd.mpr hc).add hs).trans (by rw [zero_add])
    unfold a at h₂
    split at h₂
    · rename_i hh
      exact hn ℓ hl hm (Nat.modEq_zero_iff_dvd.mp (h₂.symm.trans (Nat.modEq_zero_iff_dvd.mpr hh)))
    · rename_i hh
      exact hh (Nat.modEq_zero_iff_dvd.mp h₂)

end RokickiConstant.GapCarry
