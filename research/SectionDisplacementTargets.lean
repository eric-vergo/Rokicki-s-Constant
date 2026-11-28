/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ReplacementSectionFamily

/-! # Endpoint and threshold targets for prescribed prime residues -/

open Filter Set
open scoped Topology

namespace RokickiConstant.ErdosResidueTargets

/-- The set of increases in the full sum, with pointwise agreement modulo `D`, eventual
agreement modulo every fixed modulus, and displacement bounded by the index. -/
def attainableIncreases (D : ℕ) : Set ℝ :=
  {e | ∃ x : ℕ → ℕ, respects x D 0 id ∧ hasValue x (ErdosPrimeSeries.primeSeries + e)}

/-- A sharp upper endpoint that can be approached while eventually returning to the primes. -/
def displacementEndpoint : Prop := ∀ D : ℕ, 0 < D →
  IsLUB (attainableIncreases D) ((D : ℝ) / (2 ^ D - 1)) ∧
    (D : ℝ) / (2 ^ D - 1) ∉ attainableIncreases D

/-- A finite prefix of any admissible increasing walk can be completed by eventually taking
the actual primes at every index. -/
def finitePrefixExtension : Prop := ∀ (D N : ℕ) (x : ℕ → ℕ), 0 < D → StrictMono x →
  (∀ n, p n ≤ x n ∧ x n ≤ p n + n) → (∀ n, x n ≡ p n [MOD D]) →
    ∃ y : ℕ → ℕ, respects y D 0 id ∧ (∀ n < N, y n = x n) ∧ ∀ᶠ n in atTop, y n = p n

/-- The maximal displacement is the largest multiple of `D` no greater than the index. -/
def stepExcess (D n : ℕ) : ℕ := D * (n / D)

/-- With any admissible full sum, proportional displacement determines the secondary
asymptotic for the thresholds; `k log 2` is the natural logarithm of `2^k`. -/
def thresholdDisplacementLaw : Prop := ∀ (x : ℕ → ℕ) (c : ℝ), StrictMono x →
  (∀ n, p n ≤ x n ∧ x n ≤ p n + n) →
  Tendsto (fun n ↦ ((x n : ℝ) - p n) / n) atTop (𝓝 c) →
  Tendsto (fun k ↦ ((Nat.count Nat.Prime (2 ^ k) : ℝ) - threshold x k) *
    (k * Real.log 2) ^ 2 / 2 ^ k) atTop (𝓝 c)

/-- All residues and the true first prime are preserved, while the asymptotic fraction of
the index used for upward displacement can be prescribed even for a rational full sum. -/
def rationalSumWithDisplacement : Prop := ∀ (M N : ℕ), 0 < M → ∀ c ∈ Icc (0 : ℝ) 1,
  ∃ (q : ℚ) (x : ℕ → ℕ), respects x M (N + 1) id ∧ hasValue x q ∧
    Tendsto (fun n ↦ ((x n : ℝ) - p n) / n) atTop (𝓝 c)

/-- The weighted sum of the largest termwise displacements permitted by modulus `D`. -/
theorem hasSum_stepExcess {D : ℕ} (hD : 0 < D) :
    HasSum (fun n : ℕ ↦ (stepExcess D n : ℝ) / 2 ^ (n + 1)) (D / ((2 : ℝ) ^ D - 1)) := by
  let f (n : ℕ) := (stepExcess D n : ℝ) / 2 ^ (n + 1)
  have hlin : Summable fun n : ℕ ↦ (n : ℝ) / 2 ^ (n + 1) := by
    simpa using (hasSum_indicator_div_two_pow 0).summable
  have hf : Summable f := hlin.of_nonneg_of_le (fun n ↦ by dsimp [f]; positivity) fun n ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_div_le n D) (by positivity)
  have hgeo : HasSum (fun n : ℕ ↦ (D : ℝ) / 2 ^ (n + 1)) (D : ℝ) := by
    refine (hasSum_geometric_two' (D : ℝ)).congr_fun fun n ↦ ?_
    rw [div_div, pow_succ, mul_comm (2 : ℝ)]
  have ht := ((hf.hasSum.add hgeo).div_const ((2 : ℝ) ^ D))
  have hs : HasSum (fun n ↦ f (n + D)) (((∑' n, f n) + D) / 2 ^ D) := by
    refine ht.congr_fun fun n ↦ ?_
    dsimp [f, stepExcess]
    rw [Nat.add_div_right _ hD, Nat.mul_add, Nat.mul_one, Nat.cast_add,
      show n + D + 1 = (n + 1) + D by omega, pow_add, ← add_div, div_div]
  have hz : ∑ n ∈ Finset.range D, f n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by simp [f, stepExcess, Nat.div_eq_of_lt (Finset.mem_range.mp hn)]
  have he := hf.sum_add_tsum_nat_add D
  rw [hz, zero_add, hs.tsum_eq, div_eq_iff (by positivity)] at he
  have hpos : 1 < (2 : ℝ) ^ D := one_lt_pow₀ (by norm_num) (by omega)
  convert hf.hasSum using 1
  apply (div_eq_iff (by linarith : (2 : ℝ) ^ D - 1 ≠ 0)).2
  linarith

private theorem displacement_le_step {x : ℕ → ℕ} {D : ℕ} (hD : 0 < D)
    (hx : respects x D 0 id) (n : ℕ) : x n - p n ≤ stepExcess D n := by
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' (hx.2.1 n).1).mp (hx.1.2.2 n).symm
  have hle : x n - p n ≤ n := by have := (hx.2.1 n).2; change x n ≤ p n + n at this; omega
  rw [ha] at hle ⊢
  exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hle))

/-- Every attainable increase is strictly below the geometric upper endpoint. -/
theorem lt_displacementEndpoint {e : ℝ} {D : ℕ} (hD : 0 < D) (he : e ∈ attainableIncreases D) :
    e < D / ((2 : ℝ) ^ D - 1) := by
  obtain ⟨x, hx, hval⟩ := he
  have hv := hval.sub ErdosPrimeSeries.hasSum_primeSeries
  have hs : HasSum (fun n ↦ ((x n - p n : ℕ) : ℝ) / 2 ^ (n + 1)) e := by
    rw [show e = ErdosPrimeSeries.primeSeries + e - ErdosPrimeSeries.primeSeries by ring]
    apply hv.congr_fun
    intro n
    rw [Nat.cast_sub (hx.2.1 n).1, sub_div]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.2.2 (D * 2) (by positivity))
  let i := D * (2 * N + 1)
  have hi : N ≤ i := by dsimp [i]; nlinarith
  have hstep : stepExcess D i = i := by simp [stepExcess, i, hD.ne']
  have hlt : x i - p i < stepExcess D i := by
    refine lt_of_le_of_ne (displacement_le_step hD hx i) fun heq ↦ ?_
    have hd := (Nat.modEq_iff_dvd' (hx.2.1 i).1).mp (hN i hi).symm
    rw [heq, hstep] at hd
    obtain ⟨a, ha⟩ := hd
    change D * (2 * N + 1) = D * 2 * a at ha
    rw [mul_assoc] at ha
    have := Nat.eq_of_mul_eq_mul_left hD ha
    omega
  exact hasSum_lt (fun n ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (displacement_le_step hD hx n) : ((x n - p n : ℕ) : ℝ) ≤ stepExcess D n) (by positivity))
    (div_lt_div_of_pos_right (by exact_mod_cast hlt) (by positivity)) hs (hasSum_stepExcess hD)

/-- Past any prime there is a consecutive prime gap exceeding any prescribed width. -/
theorem exists_prime_gap_gt (N width : ℕ) : ∃ j ≥ N, p j + width < p (j + 1) := by
  let L := p N + width + 3
  let F := L.factorial
  let c := Nat.count Nat.Prime (F + 2)
  have hL : L ≤ F := Nat.self_le_factorial _
  have hpc : p N < F + 2 := by dsimp [L] at hL; omega
  have hc : N < c := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 hpc
  let j := c - 1
  have hj : j + 1 = c := by dsimp [j]; omega
  have hbefore : p j < F + 2 :=
    Nat.nth_lt_of_lt_count (by change j < c; omega)
  have hafter : F + 2 ≤ p c := Nat.le_nth_count Nat.infinite_setOfPred_prime _
  refine ⟨j, by omega, ?_⟩
  rw [hj]
  by_contra! hgap
  let d := p c - F
  have he : F + d = p c := by dsimp [d]; omega
  have hd : 1 < d := by omega
  have hdL : d ≤ L := by dsimp [L]; omega
  have hdvd : d ∣ p c := he ▸ dvd_add (Nat.dvd_factorial (by omega) hdL) (dvd_refl d)
  rcases (Nat.prime_nth_prime c).eq_one_or_self_of_dvd d hdvd with h | h
  · omega
  · change d = p c at h
    have : 0 < F := Nat.factorial_pos _
    omega

/-- Hold the last displacement constant until one sufficiently large prime gap, then
use the actual primes for the whole remaining tail. -/
theorem finitePrefixExtension_proof : finitePrefixExtension := by
  intro D N x _ hmono hbound hmod
  let c := x N - p N
  obtain ⟨j, hj, hgap⟩ := exists_prime_gap_gt N c
  let y (i : ℕ) := if i < N then x i else if i ≤ j then p i + c else p i
  have hxN : p N + c = x N := Nat.add_sub_of_le (hbound N).1
  have hc : c ≤ N := by have := (hbound N).2; omega
  have hd : D ∣ c := (Nat.modEq_iff_dvd' (hbound N).1).mp (hmod N).symm
  have htail : ∀ᶠ n in atTop, y n = p n := (eventually_gt_atTop j).mono fun n hn ↦ by
    simp [y, not_lt.mpr (by omega : N ≤ n), not_le.mpr hn]
  refine ⟨y, ⟨⟨strictMono_nat_of_lt_succ fun i ↦ ?_, by simp, fun i ↦ ?_⟩,
    fun i ↦ ?_, fun m _ ↦ htail.mono fun n hn ↦ hn ▸ Nat.ModEq.refl _⟩,
    fun n hn ↦ by simp [y, hn], htail⟩
  · have hpi : p i < p (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hxi : x i < x (i + 1) := hmono (Nat.lt_succ_self i)
    by_cases hi : i < N
    · by_cases hnext : i + 1 < N
      · simpa [y, hi, hnext] using hxi
      · have he : i + 1 = N := by omega
        rw [he] at hxi ⊢
        simpa [y, hi, hj, hxN] using hxi
    · by_cases hij : i < j
      · simpa [y, hi, show ¬i + 1 < N by omega, hij.le, show i + 1 ≤ j by omega] using hpi
      · rcases eq_or_lt_of_le (le_of_not_gt hij) with he | hj'
        · subst i
          simpa [y, hi, show ¬j + 1 < N by omega] using hgap
        · simpa [y, hi, show ¬i + 1 < N by omega, not_le.mpr hj', show ¬i + 1 ≤ j by omega]
            using hpi
  · dsimp only [y]
    split_ifs
    · exact hmod _
    · exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 (by simpa using hd)).symm
    · rfl
  · change p i ≤ y i ∧ y i ≤ p i + i
    dsimp only [y]
    split_ifs
    · exact hbound _
    · omega
    · omega

/-- The sharp supremum follows by retaining any finite prefix of the termwise maximal walk
and extending it with eventual equality to the primes. -/
theorem displacementEndpoint_proof : displacementEndpoint := by
  intro D hD
  refine ⟨⟨fun _ he ↦ (lt_displacementEndpoint hD he).le, ?_⟩,
    fun he ↦ (lt_irrefl _) (lt_displacementEndpoint hD he)⟩
  intro b hb
  let f (n : ℕ) := (stepExcess D n : ℝ) / 2 ^ (n + 1)
  have hf : HasSum f (D / ((2 : ℝ) ^ D - 1)) := hasSum_stepExcess hD
  apply le_of_tendsto' hf.tendsto_sum_nat
  intro N
  let x (n : ℕ) := p n + stepExcess D n
  have hmono : StrictMono x := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le (Nat.nth_strictMono Nat.infinite_setOfPred_prime hij)
      (Nat.mul_le_mul_left _ (Nat.div_le_div_right hij.le))
  have hmod (n : ℕ) : x n ≡ p n [MOD D] := by simp [x, stepExcess, Nat.ModEq]
  obtain ⟨y, hy, heq, _⟩ := finitePrefixExtension_proof D N x hD hmono
    (fun n ↦ ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_div_le _ _) _⟩) hmod
  let g (n : ℕ) := ((y n - p n : ℕ) : ℝ) / 2 ^ (n + 1)
  have hg₀ (n) : 0 ≤ g n := by dsimp [g]; positivity
  have hg : Summable g := hf.summable.of_nonneg_of_le hg₀ fun n ↦
    div_le_div_of_nonneg_right (by exact_mod_cast displacement_le_step hD hy n) (by positivity)
  have hyval : hasValue y (ErdosPrimeSeries.primeSeries + ∑' n, g n) := by
    refine (ErdosPrimeSeries.hasSum_primeSeries.add hg.hasSum).congr_fun fun n ↦ ?_
    simp only [g, Nat.cast_sub (hy.2.1 n).1, sub_div, p]
    ring
  have he : ∑' n, g n ∈ attainableIncreases D := ⟨y, hy, hyval⟩
  have hprefix : ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range N, g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [f, g, heq i (Finset.mem_range.mp hi), x]
  rw [hprefix]
  exact (hg.sum_le_tsum _ fun n _ ↦ hg₀ n).trans (hb he)

end RokickiConstant.ErdosResidueTargets

#print axioms RokickiConstant.ErdosResidueTargets.finitePrefixExtension_proof
#print axioms RokickiConstant.ErdosResidueTargets.displacementEndpoint_proof
