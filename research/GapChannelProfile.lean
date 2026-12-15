/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelDiagonal
import research.GapLiftSource

/-! # A triangular family suffices for simultaneous assignment -/

open Filter Finset
namespace RokickiConstant.GapModel
namespace Channel

private lemma composite {M N : ℕ} {x : ℕ → ℕ} (hx : admissible M N x)
    (hf : ∃ᶠ i in atTop, x i ≠ primes i) :
    ∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime := by
  obtain ⟨hs,_,hl,_,_,_,_,_,_,hr,_⟩ := hx
  apply frequently_atTop.mpr
  intro L
  obtain ⟨i,hi,hne⟩ := frequently_atTop.mp hf L
  have he : ∃ j, i ≤ j ∧ x j = primes j := by
    by_contra! h
    obtain ⟨n,hn,hc,hp⟩ := ((hr (1/2) (by norm_num)).and
      ((eventually_ge_atTop i).and (eventually_gt_atTop 0))).exists
    have hu : edits x primes n = n := by
      unfold edits
      rw [filter_eq_self.mpr (fun k hk ↦ h k (hc.trans (mem_Ico.mp hk).1)),Nat.card_Ico]
      omega
    rw [hu] at hn
    linarith [Nat.cast_pos (α := ℝ) |>.mpr hp]
  obtain ⟨hj,heq⟩ := Nat.find_spec he
  have hij : i < Nat.find he := lt_of_le_of_ne hj (by rintro he'; exact hne (he' ▸ heq))
  let k := Nat.find he - 1
  have hk : i ≤ k := by unfold k; omega
  have hg : primes k < x k := lt_of_le_of_ne (hl k) fun h ↦
    Nat.find_min he (show k < Nat.find he by unfold k; omega) ⟨hk,h.symm⟩
  have hu : x k < primes (k+1) := by
    rw [show k+1 = Nat.find he by unfold k; omega,← heq]
    exact hs (by unfold k; omega)
  exact ⟨k,hi.trans hk,hg,hu,fun hp ↦ hu.not_ge (next_prime_le hg hp)⟩

private lemma changed {x : ℕ → ℕ} {A : Set ℕ} {T : Set ℝ}
    (hp : profile A (sourceField T).toSubfield x) (hs : Summable (Box.entry 2 x)) :
    ∃ᶠ i in atTop, x i ≠ primes i := by
  have hu := Box.prime_sum (b := 2) le_rfl
  by_cases h : 2 ∈ A
  · obtain ⟨_,hq,ho⟩ := hp.1 2 le_rfl h
    exact Box.changes le_rfl hq hu ho
  let K := (sourceField T).toSubfield
  have hm : total primes 2 ∈ K := by
    have he : total primes 2 = ErdosPrimeSeries.primeSeries := by
      simp [total, Box.entry, ErdosPrimeSeries.primeSeries,primes]
    rw [he]
    exact IntermediateField.mem_adjoin_of_mem _ (Set.mem_insert _ _)
  by_contra hd
  simp only [not_frequently,not_not] at hd
  obtain ⟨k,hk⟩ := eventually_atTop.mp hd
  have hr (w : ℕ → ℕ) : (∑ i ∈ range k, Box.entry 2 w i) ∈ K := by
    refine K.sum_mem fun i _ ↦ ?_
    exact K.div_mem (natCast_mem K _) (K.pow_mem (natCast_mem K _) _)
  have ht : (∑' n, Box.entry 2 x (n+k)) = ∑' n, Box.entry 2 primes (n+k) :=
    tsum_congr fun n ↦ by rw [Box.entry,Box.entry,hk _ (by omega)]
  have hx : total x 2 ∈ K := by
    unfold total at hm ⊢
    rw [← hs.sum_add_tsum_nat_add k,ht,eq_sub_of_add_eq' (hu.sum_add_tsum_nat_add k)]
    exact K.add_mem (hr x) (K.sub_mem hm (hr primes))
  exact hp.2.transcendental ⟨2,le_rfl,h⟩ (isAlgebraic_algebraMap (⟨_,hx⟩ : K))

theorem pattern_of_triangular (ht : triangularLaw) : patternLaw := by
  intro M N hm A T hT
  let K := (sourceField T).toSubfield
  let _ : Countable K := (sourceFieldLaw_proof T hT).1
  obtain ⟨X,hx,hp,hq⟩ := ht M N hm
  obtain ⟨d,hd⟩ := select K A (fun d ↦ total (X d)) hp hq
  have hs := (hx d).2.2.2.2.2.2.2.2.2.2
  have hc : profile A K (X d) := by
    refine ⟨fun b hb ha ↦ ?_,independent K A hd⟩
    obtain ⟨q,he,ho⟩ := (hd b hb).1 ha
    exact ⟨q,by rw [← he]; exact (hs b hb).hasSum,ho⟩
  exact ⟨X d,hx d,Box.contains_of_stable (hx d).2.2.2.2.2.2.1 T,hc,
    composite (hx d) (changed hc (hs 2 le_rfl))⟩

end Channel

end RokickiConstant.GapModel
