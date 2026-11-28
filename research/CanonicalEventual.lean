/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CanonicalClassGrowth

/-! # Eventual realization on the canonical prediction moduli -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

private theorem common_denominator (a b : ℚ) : ∃ (d : ℕ) (A B : ℤ), 0 < d ∧
    (a : ℝ) * d = A ∧ (b : ℝ) * d = B := by
  refine ⟨a.den*b.den, a.num*b.den, b.num*a.den, Nat.mul_pos a.den_pos b.den_pos, ?_, ?_⟩ <;>
    push_cast <;> rw [Rat.cast_def] <;> field_simp

private theorem attainable_of_counts (N : ℕ) (a b v : ℝ) (d : ℕ) (A B : ℤ)
    (ha : a*d=A) (hb : b*d=B) (hs : |b| ≤ 1) (hv : v=a+b*rokickiConstant)
    (hdiv : 2*d ∣ #(unresolvedClasses N))
    (hv₀ : 1 < (2:ℝ)^N*v) (hv₁ : 1 < (2:ℝ)^N*(1-v)) : canonicalAttained N v := by
  obtain ⟨w,hw⟩ := hdiv
  let U : ℝ := #(unresolvedClasses N)
  let H : ℝ := #(eligibleClasses N)
  let E := binaryTail rokickiDigit N
  let k : ℤ := ((d:ℤ)-B)*w
  let j : ℤ := 2^N*(2*w:ℤ)*A-k+(2*w:ℤ)*B*oeisA362583 N
  have hwR : U=2*d*w := by dsimp [U]; exact_mod_cast hw
  have hH : H=(2:ℝ)^N*U := by dsimp [H,U]; exact_mod_cast (two_pow_mul_card_unresolvedClasses N).symm
  have hpos : 0 < H := by
    have h := two_mul_card_eligibleClasses N
    have hp := Nat.totient_pos.mpr (predictionModulus_pos N)
    have : 0 < #(eligibleClasses N) := by omega
    dsimp [H]; exact_mod_cast this
  have hu : 0 ≤ U := Nat.cast_nonneg _
  have hk : 2*(k:ℝ) = (1-b)*U := by
    dsimp [k]; push_cast; rw [hwR,← hb]; ring
  have hpre := two_pow_mul_rokickiConstant_sub_oeisA362583 N
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at hpre
  have heq : (j:ℝ)+(k:ℝ)+(U-2*k)*E=H*v := by
    change _ + _ + _ * binaryTail rokickiDigit N = _
    rw [←hpre,hv,hH,hwR]
    dsimp [j,k]; push_cast; rw [←ha,←hb]; ring
  have hk₀ : 0 ≤ (k:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hs).2) hu]
  have hkU : (k:ℝ) ≤ U := by nlinarith [mul_nonneg (show 0 ≤ 1+b by linarith [(abs_le.mp hs).1]) hu]
  have he := binaryTail_rokickiDigit_mem_Ioo N
  have hE₀ : 0 ≤ E := he.1.le
  have hE₁ : 0 ≤ 1-E := by linarith [he.2.le]
  have hmass₀ : 0 ≤ (k:ℝ)+(U-2*k)*E := by
    nlinarith [mul_nonneg hk₀ hE₁, mul_nonneg (sub_nonneg.mpr hkU) hE₀]
  have hmass₁ : (k:ℝ)+(U-2*k)*E ≤ U := by
    nlinarith [mul_nonneg hk₀ hE₀, mul_nonneg (sub_nonneg.mpr hkU) hE₁]
  have hj₀ : 0 ≤ (j:ℝ) := by
    rw [hH] at heq
    nlinarith [mul_nonneg (sub_nonneg.mpr hv₀.le) hu]
  have hjR : (j:ℝ) ≤ #(resolvedClasses N) := by
    have hR : (#(resolvedClasses N):ℝ)+U=H := by dsimp [H,U]; exact_mod_cast card_resolvedClasses_add N
    rw [hH] at heq hR
    nlinarith [mul_nonneg (sub_nonneg.mpr hv₁.le) hu]
  have hjZ : 0 ≤ j := by exact_mod_cast hj₀
  have hkZ : 0 ≤ k := by exact_mod_cast hk₀
  apply (canonicalAttained_iff N v).2
  refine ⟨j.toNat, ?_, k.toNat, ?_, ?_⟩
  · exact Int.toNat_le.mpr (by exact_mod_cast hjR)
  · dsimp [U] at hkU
    exact Int.toNat_le.mpr (by exact_mod_cast hkU)
  · have hj' : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjZ
    have hk' : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkZ
    unfold canonicalError
    rw [hj',hk',div_eq_iff (ne_of_gt hpos)]
    simpa [mul_comm H v] using heq

/-- Every admissible affine rate is realized at every sufficiently large canonical level. -/
theorem eventualCanonicalAttainment_proof : eventualCanonicalAttainment := by
  rintro v ⟨hv₀,hv₁,a,b,hs,hv⟩
  obtain ⟨d,A,B,hd,ha,hb⟩ := common_denominator a b
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_dvd_unresolvedCard (2*d) (by positivity),
    (hg.atTop_mul_const hv₀).eventually_gt_atTop 1,
    (hg.atTop_mul_const (sub_pos.mpr hv₁)).eventually_gt_atTop 1] with N hdiv h₀ h₁
  exact attainable_of_counts N a b v d A B ha hb (by exact_mod_cast hs) hv hdiv h₀ h₁

/-- The first attaining level is characterized entirely by the finite error tables up to it. -/
theorem firstCanonicalLevel_iff (v : ℝ) (n : ℕ) :
    IsLeast {i | canonicalAttained i v} n ↔
      (∃ j ≤ #(resolvedClasses n), ∃ k ≤ #(unresolvedClasses n), canonicalError n j k = v) ∧
      ∀ i < n, ∀ j ≤ #(resolvedClasses i), ∀ k ≤ #(unresolvedClasses i),
        canonicalError i j k ≠ v := by
  constructor
  · rintro ⟨hn,hmin⟩
    refine ⟨(canonicalAttained_iff n v).1 hn, fun i hi j hj k hk he ↦ ?_⟩
    exact (not_le_of_gt hi) (hmin ((canonicalAttained_iff i v).2 ⟨j,hj,k,hk,he⟩))
  · rintro ⟨hn,hmin⟩
    refine ⟨(canonicalAttained_iff n v).2 hn, fun i hi ↦ ?_⟩
    obtain ⟨j,hj,k,hk,he⟩ := (canonicalAttained_iff i v).1 hi
    exact le_of_not_gt (fun h ↦ hmin i h j hj k hk he)

/-- Each admissible rate has a first canonical level. -/
theorem exists_firstCanonicalLevel {v : ℝ} (hv : admissibleError v) :
    ∃ n, IsLeast {i | canonicalAttained i v} n := by
  classical
  have h := (eventualCanonicalAttainment_proof v hv).exists
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi ↦ Nat.find_min' h hi⟩

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.eventualCanonicalAttainment_proof
