/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex, Claude (Anthropic)
-/
import RokickiConstant.General.ErdosMultiscaleCountermodel
import RokickiConstant.General.ErdosResidueCountermodel

/-! # What congruence information alone can establish about the Erdős prime series -/

open Filter Set
open scoped Topology

namespace RokickiConstant.ErdosResidueTargets

noncomputable abbrev p (n : ℕ) := Nat.nth Nat.Prime n

/-- The actual weighted series converges to the given real. -/
def hasValue (x : ℕ → ℕ) (v : ℝ) := HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) v

/-- Preserve any prescribed initial segment and every residue modulo M. -/
def preserves (x : ℕ → ℕ) (M N : ℕ) : Prop :=
  StrictMono x ∧ (∀ n < N, x n = p n) ∧ ∀ n, x n ≡ p n [MOD M]

/-- Candidate with the original binary residue digits, target value four, and two possible
increments to each consecutive prime gap. -/
def valueFour : Prop := ∃ x : ℕ → ℕ, preserves x 4 1 ∧ hasValue x 4 ∧
  ∀ n, x (n + 1) - x n = p (n + 1) - p n ∨ x (n + 1) - x n = p (n + 1) - p n + 4

/-- The full closed interval of increases attainable by altering each gap by zero or M. -/
def intervalOfValues : Prop := ∀ M N : ℕ, 0 < M → ∀ y : ℝ, y ∈ Icc 0 1 →
  ∃ x : ℕ → ℕ, preserves x M N ∧
    hasValue x (ErdosPrimeSeries.primeSeries + 2 * M * y / 2 ^ N) ∧
    ∀ n, x (n + 1) - x n = p (n + 1) - p n ∨ x (n + 1) - x n = p (n + 1) - p n + M

/-- Every fixed congruence is eventually preserved while the upward displacement is
pointwise bounded by the prescribed function h. -/
def respects (x : ℕ → ℕ) (M N : ℕ) (h : ℕ → ℕ) : Prop :=
  preserves x M N ∧ (∀ n, p n ≤ x n ∧ x n ≤ p n + h n) ∧
    ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ p n [MOD m]

/-- With any diverging allowance the attainable values contain a nondegenerate real interval. -/
def intervalWithAllResidues : Prop := ∀ M N : ℕ, 0 < M → ∀ h : ℕ → ℕ,
  Tendsto h atTop atTop → ∃ a b : ℝ, a < b ∧
    ∀ v ∈ Icc a b, ∃ x : ℕ → ℕ, respects x M N h ∧ hasValue x v

/-- A bounded displacement that eventually vanishes modulo every fixed modulus is eventually zero. -/
def boundedRigidity : Prop := ∀ (x : ℕ → ℕ) (C : ℕ),
  (∀ n, p n ≤ x n ∧ x n ≤ p n + C) →
  (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ p n [MOD m]) → x =ᶠ[atTop] p

/-- Keep the first term exactly and the lowest `k` bits of every later term. -/
noncomputable def replacementSection (x : ℕ → ℕ) (k : ℕ) : ℝ :=
  (x 0 : ℝ) / 2 + (∑' n : ℕ, ((x (n + 1) % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)) / 2

/-- Eventual agreement for one bit depth changes that section by a dyadic rational. -/
def dyadicSectionShift : Prop := ∀ (x : ℕ → ℕ) (k : ℕ),
  (∀ᶠ n in atTop, x n ≡ p n [MOD 2 ^ k]) →
    ∃ (z : ℤ) (d : ℕ), replacementSection x k = ErdosPrimeSeries.bitSection k + z / (2 : ℝ) ^ d

/-- A single rational-sum witness retains an irrational section at every bit depth at least two. -/
def rationalLimitIrrationalSections : Prop := ∀ (N : ℕ) (h : ℕ → ℕ), Tendsto h atTop atTop →
  ∃ (q : ℚ) (x : ℕ → ℕ), respects x 4 (N + 1) h ∧ hasValue x q ∧
    (∀ k, 2 ≤ k → Irrational (replacementSection x k)) ∧
    Tendsto (replacementSection x) atTop (𝓝 (q : ℝ))

/-- Every value of the closed interval is attained with each gap raised by zero or `M`. -/
theorem intervalOfValues_proof : intervalOfValues := by
  intro M N _ y hy
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅⟩ := ErdosResidueCountermodel.exists_of_mem_Icc M N hy
  exact ⟨x, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩

/-- The value-four construction from the certified enclosure `3 < S < 4`. -/
theorem valueFour_of_mem_Ioo (h : ErdosPrimeSeries.primeSeries ∈ Ioo 3 4) : valueFour := by
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅⟩ := ErdosResidueCountermodel.exists_hasSum_four h.2.le
  exact ⟨x, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩

/-- Dilute windows with growing moduli fill a nondegenerate interval of values. -/
theorem intervalWithAllResidues_proof : intervalWithAllResidues := by
  intro M N hM h hh
  obtain ⟨a, b, hab, hv⟩ := ErdosMultiscale.exists_interval (N := N) hM hh
  refine ⟨a, b, hab, fun v hmem ↦ ?_⟩
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hv v hmem
  exact ⟨x, ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩, h₆⟩

/-- Every real number has a rational translate attained by a residue-preserving sequence. -/
theorem exists_rational_translate {M N : ℕ} (hM : 0 < M) {h : ℕ → ℕ}
    (hh : Tendsto h atTop atTop) (t : ℝ) :
    ∃ (q : ℚ) (x : ℕ → ℕ), respects x M N h ∧ hasValue x ((q : ℝ) + t) := by
  obtain ⟨a, b, hab, hv⟩ := intervalWithAllResidues_proof M N hM h hh
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_right hab t)
  exact ⟨q, hv _ ⟨by linarith, by linarith⟩⟩

/-- One modulus larger than the displacement forces eventual equality. -/
theorem boundedRigidity_proof : boundedRigidity := by
  intro x C h hmod
  filter_upwards [hmod (C + 1) (by omega)] with n hn
  obtain ⟨hlo, hhi⟩ := h n
  apply hn.eq_of_abs_lt
  rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hlo))]
  omega

open Finset

private theorem prefix_eq_div (a : ℕ → ℕ) (N : ℕ) :
    ∃ z : ℕ, (∑ n ∈ range N, (a n : ℝ) / 2 ^ (n + 1)) = z / 2 ^ N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨2 * z + a N, ?_⟩
    rw [sum_range_succ, hz, pow_succ]
    push_cast
    field_simp

private theorem mod_summable (x : ℕ → ℕ) (k : ℕ) :
    Summable fun n : ℕ ↦ ((x (n + 1) % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1) := by
  apply summable_div_pow_of_abs_le (b := 2) (B := (2 ^ k : ℕ)) (by decide)
  intro n
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.mod_lt _ (by positivity : 0 < 2 ^ k)).le

/-- A common tail modulo a power of two leaves only a dyadic difference in that section. -/
theorem dyadicSectionShift_proof : dyadicSectionShift := by
  intro x k hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  let a := fun n ↦ x (n + 1) % 2 ^ k
  let b := fun n ↦ p (n + 1) % 2 ^ k
  obtain ⟨u, hu⟩ := prefix_eq_div a N
  obtain ⟨v, hv⟩ := prefix_eq_div b N
  have ha := (mod_summable x k).sum_add_tsum_nat_add N
  have hb := (mod_summable p k).sum_add_tsum_nat_add N
  change (∑ n ∈ range N, (a n : ℝ) / 2 ^ (n + 1)) + _ = _ at ha
  change (∑ n ∈ range N, (b n : ℝ) / 2 ^ (n + 1)) + _ = _ at hb
  rw [hu] at ha
  rw [hv] at hb
  have ht : (∑' n : ℕ, (a (n + N) : ℝ) / 2 ^ (n + N + 1)) =
      ∑' n : ℕ, (b (n + N) : ℝ) / 2 ^ (n + N + 1) :=
    tsum_congr fun n ↦ by rw [show a (n + N) = b (n + N) from hN _ (by omega)]
  refine ⟨((x 0 : ℤ) - 2) * 2 ^ N + u - v, N + 1, ?_⟩
  change (x 0 : ℝ) / 2 + (∑' n, (a n : ℝ) / 2 ^ (n + 1)) / 2 =
    1 + (∑' n, (b n : ℝ) / 2 ^ (n + 1)) / 2 + _
  rw [← ha, ← hb]
  change _ + (_ + (∑' n : ℕ, (a (n + N) : ℝ) / 2 ^ (n + N + 1))) / 2 = _
  rw [ht, pow_succ]
  push_cast
  field_simp
  ring

/-- Bit truncations converge to the weighted sum of any nonnegative integer sequence with a sum. -/
theorem tendsto_replacementSection {x : ℕ → ℕ} {v : ℝ} (hx : hasValue x v) :
    Tendsto (replacementSection x) atTop (𝓝 v) := by
  let f := fun n : ℕ ↦ (x n : ℝ) / 2 ^ (n + 1)
  have h := ((hasSum_nat_add_iff' 1).mpr (show HasSum f v from hx)).mul_left 2
  have hs : HasSum (fun n : ℕ ↦ (x (n + 1) : ℝ) / 2 ^ (n + 1)) (2 * v - x 0) := by
    simp only [sum_range_one, f, zero_add, pow_one, mul_sub] at h
    rw [show 2 * v - x 0 = 2 * v - 2 * (x 0 / 2) by ring]
    refine h.congr_fun fun n ↦ ?_
    rw [pow_succ (2 : ℝ) (n + 1)]
    ring
  let t := fun k n : ℕ ↦ ((x (n + 1) % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)
  have he (n : ℕ) : ∀ᶠ k : ℕ in atTop, t k n = (x (n + 1) : ℝ) / 2 ^ (n + 1) := by
    filter_upwards [eventually_ge_atTop (x (n + 1))] with k hk
    simp only [t, Nat.mod_eq_of_lt (hk.trans_lt (Nat.lt_two_pow_self))]
  have hb : ∀ᶠ k in atTop, ∀ n, ‖t k n‖ ≤ (x (n + 1) : ℝ) / 2 ^ (n + 1) := by
    exact Eventually.of_forall fun k n ↦ by
      rw [Real.norm_of_nonneg (by dsimp [t]; positivity)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_le ..)) (by positivity)
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := t)
    hs.summable (fun n ↦ tendsto_const_nhds.congr' ((he n).mono fun _ e ↦ e.symm)) hb
  rw [hs.tsum_eq] at hlim
  have heq : (x 0 : ℝ) / 2 + (2 * v - x 0) / 2 = v := by ring
  rw [← heq]
  exact tendsto_const_nhds.add (hlim.div_const 2)

/-- Transfer prime-section irrationality to a single replacement with rational limit. -/
theorem rationalLimitIrrationalSections_of_primeSections
    (hprime : ∀ k, 2 ≤ k → Irrational (ErdosPrimeSeries.bitSection k)) :
    rationalLimitIrrationalSections := by
  intro N h hh
  obtain ⟨q, x, hx, hsum⟩ := exists_rational_translate (N := N + 1) (by decide : 0 < 4) hh 0
  rw [add_zero] at hsum
  refine ⟨q, x, hx, hsum, ?_, tendsto_replacementSection hsum⟩
  intro k hk
  obtain ⟨z, d, he⟩ := dyadicSectionShift_proof x k (hx.2.2 _ (by positivity))
  rw [he]
  have hir := (hprime k hk).add_ratCast (z / (2 : ℚ) ^ d)
  push_cast at hir
  exact hir

end RokickiConstant.ErdosResidueTargets
#print axioms RokickiConstant.ErdosResidueTargets.boundedRigidity_proof
#print axioms RokickiConstant.ErdosResidueTargets.intervalOfValues_proof
#print axioms RokickiConstant.ErdosResidueTargets.valueFour_of_mem_Ioo
#print axioms RokickiConstant.ErdosResidueTargets.intervalWithAllResidues_proof
#print axioms RokickiConstant.ErdosResidueTargets.exists_rational_translate
#print axioms RokickiConstant.ErdosResidueTargets.dyadicSectionShift_proof
#print axioms RokickiConstant.ErdosResidueTargets.tendsto_replacementSection
#print axioms RokickiConstant.ErdosResidueTargets.rationalLimitIrrationalSections_of_primeSections
