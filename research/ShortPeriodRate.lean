/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FixedGridPrimeClusters

/-! # Fixed-period stretches under Maynard's short-interval prime-tuple bound -/

open Filter Topology Real

namespace RokickiConstant.ThirdGrid

private theorem length_le_wait {n p s t L : ℕ} (hp : 0 < p) (w : ℕ → ℕ)
    (hw : ∀ j < L, rokickiDigit (n+j) = w ((n+j)%p))
    (hs : ∀ i < p, rokickiDigit (n+s+i) = 0)
    (ht : ∀ i < p, rokickiDigit (n+t+i) = 1) : L ≤ max s t + p := by
  by_contra! h
  have hz := hw (s+t%p) (by have := Nat.mod_lt t hp; omega)
  have ho := hw (t+s%p) (by have := Nat.mod_lt s hp; omega)
  rw [← Nat.add_assoc,hs _ (Nat.mod_lt _ hp)] at hz
  rw [← Nat.add_assoc,ht _ (Nat.mod_lt _ hp)] at ho
  have he : (n+s+t%p)%p = (n+t+s%p)%p := by
    rw [Nat.add_mod_mod, Nat.add_mod_mod]
    congr 1
    omega
  rw [he] at hz
  omega

/-- Prime heights raised to θ are bounded by index powers β whenever θ<β and β>0. -/
private theorem eventually_prime_pow_le_index {θ β : ℝ} (hβ : 0 < β) (hlt : θ < β) :
    ∀ᶠ n : ℕ in atTop, (oddPrime n : ℝ)^θ ≤ (n : ℝ)^β := by
  have h := tendsto_prime_rpow_div ((div_lt_one hβ).mpr hlt)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hnpos
  have h₁ := (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).mp hn
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by simpa using h₁.le) hβ.le
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hβ.ne'] at hh

/-- The same finite mask works for all stretch lengths at the chosen period. -/
theorem periodicLengthBound_of_clusterSizeAt {p : ℕ} (hp : 0 < p) {θ β : ℝ}
    (hθ : 0 ≤ θ) (hlt : θ < β) (ha : ClusterSizeAt p θ) : periodicLengthBound p β := by
  obtain ⟨W₀,C₀,h₀⟩ := boundedRun_of_clusterSizeAt hθ hp (by decide : 0 ≤ 1) ha
  obtain ⟨W₁,C₁,h₁⟩ := boundedRun_of_clusterSizeAt hθ hp (by decide : 1 ≤ 1) ha
  let K : ℕ := 2*(W₀+W₁)+C₀+C₁+p+1
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [h₀,h₁,eventually_prime_pow_le_index (hθ.trans_lt hlt) hlt,
    eventually_ge_atTop 1] with n hn₀ hn₁ hpow hn
  intro w L hL
  obtain ⟨s,hs,hr₀⟩ := hn₀
  obtain ⟨t,ht,hr₁⟩ := hn₁
  have hl := length_le_wait hp w hL hr₀ hr₁
  let z := (n : ℝ)^β
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hn) (hθ.trans hlt.le)
  have hceil : (⌈(oddPrime n : ℝ)^θ⌉₊ : ℝ) ≤ 2*z :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le.trans (by linarith)
  have hl' : L ≤ W₀*⌈(oddPrime n : ℝ)^θ⌉₊+C₀ + (W₁*⌈(oddPrime n : ℝ)^θ⌉₊+C₁)+p := by omega
  apply (Nat.cast_le.mpr hl' : (L : ℝ) ≤ _).trans
  simp only [Nat.cast_add,Nat.cast_mul]
  change _ ≤ (K:ℝ)*z
  dsimp [K]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg W₀),
    mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg W₁),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg C₀),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg C₁),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg p)]

/-- Maynard's Theorem 3.4 at each fixed exponent above 7/12 gives the corresponding bound
for every fixed-period word, balanced or unbalanced, in the genuine prime-index scale. -/
theorem periodicLengthBound_seven_twelfths {p : ℕ} (hp : 0 < p)
    (ha : ∀ η : ℝ, 0 < η → η < 5/12 → ClusterSizeAt p (7/12+η))
    {ε : ℝ} (hε : 0 < ε) : periodicLengthBound p (7/12+ε) := by
  let η := min (ε/2) (1/12)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hη' : η < 5/12 := (min_le_right _ _).trans_lt (by norm_num)
  apply periodicLengthBound_of_clusterSizeAt hp (by linarith : 0 ≤ 7/12+η) (by linarith)
  exact ha η hη hη'

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.periodicLengthBound_seven_twelfths
