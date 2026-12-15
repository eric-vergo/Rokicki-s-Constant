/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModSieve

/-! # The span defect for a moving scale -/

open Filter Finset Real Topology
namespace RokickiConstant.GapModel
namespace MovingMod

private lemma interval_count {j i X : ℕ} (_hj : j ≤ i) (hs : primes i < primes j + X) :
    i-j ≤ ((range X).filter fun n ↦ (primes j+n).Prime).card := by
  rw [← Nat.card_Ico]
  refine card_le_card_of_injOn (fun k ↦ primes k - primes j) ?_ ?_
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have := primes_mono.monotone hl
    have := primes_mono hu
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp; omega),?_⟩
    rw [Nat.add_sub_of_le (primes_mono.monotone hl)]
    exact Nat.prime_nth_prime k
  intro k hk l hl he
  have := primes_mono.monotone (mem_Ico.mp hk).1
  have := primes_mono.monotone (mem_Ico.mp hl).1
  apply primes_mono.injective
  dsimp at he
  omega

/-- The displacement from enforcing average spacing D can never exceed
a fixed threshold plus exp(C·D), uniformly in both endpoints. -/
theorem span_defect :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ D i j : ℕ, j ≤ i →
      primes j + D*(i-j) ≤ primes i + (X₀+⌊exp (C*D)⌋₊) := by
  obtain ⟨C,hC,h⟩ := translatesLaw_proof
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp h
  refine ⟨C,hC,X₀+2,?_⟩
  intro D i j hj
  let X := D*(i-j)
  have hji := primes_mono.monotone hj
  rcases le_or_gt (primes j+X) (primes i) with hs|hs
  · unfold X at hs; omega
  rcases le_or_gt X (X₀+2) with he|he
  · unfold X at he; omega
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlt : 0 < i-j := by
    by_contra! hk
    simp [X,Nat.eq_zero_of_le_zero hk] at he
  have hx := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (interval_count hj hs))
    (log_pos hp).le).trans (hX₀ X (by omega) _)
  have hb : log X ≤ C*D := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hlt)
    conv_rhs => rw [mul_comm, mul_assoc, ← Nat.cast_mul]
    exact hx
  have hu : X ≤ ⌊exp (C*D)⌋₊ := Nat.le_floor ((log_le_iff_le_exp (by positivity)).mp hb)
  unfold X at hu
  omega

theorem small_room :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ → ℕ, small Q c → room Q := by
  obtain ⟨C,hC,X₀,h⟩ := span_defect
  refine ⟨1/(8*C),by positivity,?_⟩
  intro Q hQ
  refine ⟨fun i ↦ X₀+⌊exp (C*(4*Q i:ℕ))⌋₊,?_,Eventually.of_forall fun i ↦ h _ i⟩
  intro ε hε
  have ht : Tendsto (fun i : ℕ ↦ log (log i) / 2) atTop atTop :=
    loglog_grows.atTop_div_const (by norm_num)
  have hv := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul
    (2*((X₀:ℝ)+1))
  rw [mul_zero] at hv
  filter_upwards [hQ,hv.eventually (gt_mem_nhds hε),loglog_grows.eventually_ge_atTop 0,
    eventually_gt_atTop 1] with i hi hh hu hn
  let u := log (log i) / 2
  have hm : C*(4*Q i:ℕ) ≤ u := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hi
    push_cast
    unfold u
    linarith
  have he : 1 ≤ exp u := one_le_exp (by unfold u; positivity)
  have hb : ((X₀ + ⌊exp (C*(4*Q i:ℕ))⌋₊ : ℕ):ℝ) ≤ ((X₀:ℝ)+1)*exp u := by
    rw [Nat.cast_add]
    have := (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr hm)
    nlinarith [Nat.cast_nonneg (α := ℝ) X₀]
  have hw : exp (u+u) = log i := by
    rw [show u+u=log (log i) by unfold u; ring,exp_log (log_pos (by exact_mod_cast hn))]
  change 2*((X₀:ℝ)+1)*(u^1*exp (-u)) < ε at hh
  refine (mul_le_mul_of_nonneg_right hb hu).trans ?_
  rw [← hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.le (exp_pos (u+u)).le)
  rw [log_exp,mul_assoc,mul_assoc,mul_assoc (u^1),← exp_add,show -u+(u+u)=u by ring]
  unfold u
  ring_nf
  exact le_rfl

end MovingMod

end RokickiConstant.GapModel
