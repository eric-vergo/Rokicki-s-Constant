/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModBlock
import research.GapModTail

/-! # Compressed blocks rule out positive measure even without edit constraints -/

open Filter Finset Real MeasureTheory Topology
namespace RokickiConstant.GapModel
namespace MovingMod
open ErdosPrimeSeries LiftCount

def bounded (Q : ℕ → ℕ) (A : ℝ) (D m : ℕ) : Set ℝ :=
  {y | y ≤ D ∧ ∃ x : ℕ → ℕ, StrictMono x ∧ HasSum (term x) y ∧
    ∀ i ≥ m, near A x i ∧ x i ≡ primes i [MOD Q i]}

theorem local_volume {Q : ℕ → ℕ} {A : ℝ} (ha : 0 < A) (D : ℕ) {m k n q : ℕ}
    (hm : m ≤ n) (hn : 1 ≤ n) (hq : 0 < q) (hd : ∀ i : Fin k, q ∣ Q (n+i))
    (hl : log (n+(k:ℝ)) ≤ (11/10:ℝ)^k)
    (hs : 8*((primes (n+k):ℝ)-primes n+2*A*log (n+(k:ℝ))+q) ≤ (q:ℝ)*k) :
    volume (bounded Q A D m) ≤ ENNReal.ofReal (((D:ℝ)+1)*4*A*(11/12:ℝ)^k) := by
  obtain ⟨W,hw,hword⟩ := short_words hn hq ha hs
  let S := range (D*2^n+1) ×ˢ W
  let r := A*(log ((n+k:ℕ):ℝ)+1)/2^(n+k)
  let center (z : ℕ × (Fin k → ℕ)) :=
    primeSeries + ((z.1:ℝ)/2^n + (∑ i : Fin k, (z.2 i:ℝ)/2^(n+i.val+1)) -
      ∑ i ∈ range (n+k), term primes i)
  let I (z : ℕ × (Fin k → ℕ)) := Set.Icc (center z-r) (center z+r)
  have hsub : bounded Q A D m ⊆ ⋃ z ∈ S, I z := by
    rintro y ⟨hy,x,hx,ht,hb⟩
    obtain ⟨j,hj,he⟩ := free_prefix (n := n) ht hy
    have hmem := hword x hx fun i ↦
      ⟨(hb _ (by omega)).1,(hb _ (by omega)).2.of_dvd (hd i)⟩
    let z : ℕ × (Fin k → ℕ) := (j,fun i ↦ x (n+i))
    refine Set.mem_iUnion₂.mpr ⟨z,mem_product.mpr ⟨hj,hmem⟩,?_⟩
    have hc : center z = primeSeries + partialRead x (n+k) := by
      unfold center partialRead delta
      rw [sum_sub_distrib,Finset.sum_range_add (term x),he,← Fin.sum_univ_eq_sum_range (fun i ↦ term x (n+i))]
      rfl
    have hb' : |y - primeSeries - partialRead x (n+k)| ≤ r :=
      local_tail ha.le (by omega) (fun i hi ↦ (hb _ (by omega)).1) ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb'
    show center z-r ≤ y ∧ y ≤ center z+r
    rw [hc]; constructor <;> linarith
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le S I)).trans ?_
  have hi (z) : volume (I z) = ENNReal.ofReal (2*r) := by
    unfold I; rw [volume_Icc]; congr 1; ring
  simp only [hi,sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc : (S.card:ℝ) ≤ ((D:ℝ)+1)*2^n*(5/3:ℝ)^k := by
    unfold S
    rw [card_product,card_range]
    push_cast
    exact mul_le_mul (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)])
      hw (by positivity) (by positivity)
  have hr : 0 ≤ r := by
    have := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+k) : (1:ℝ) ≤ ↑(n+k:ℕ))
    unfold r; positivity
  have hru : r ≤ A*(2*(11/10:ℝ)^k)/2^(n+k) := by
    unfold r
    rw [Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 11/10) (n := k)]
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left hru (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,show (11/12:ℝ) = (5/3)*(11/10)/2 by norm_num]
  conv_rhs => rw [div_pow,mul_pow]
  field_simp
  ring

theorem localLaw_proof : localLaw := by
  intro Q hg
  have hz (D m j : ℕ) : volume (bounded Q ((j:ℝ)+1) D m) = 0 := by
    let A := (j:ℝ)+1
    have ha : 0 < A := by unfold A; positivity
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 11/12)
      (by norm_num)).const_mul (((D:ℝ)+1)*4*A)
    rw [mul_zero] at ht
    have hv := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hv
    apply le_bot_iff.mp
    refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hv ?_
    refine ((hg A ha).and_eventually (eventually_gt_atTop m)).mono ?_
    rintro k ⟨⟨n,q,hn,hq,hd,hl,hs⟩,hm⟩
    exact local_volume ha D (by omega) (by omega) hq hd hl hs
  have hv : volume (⋃ D, ⋃ m, ⋃ j : ℕ, bounded Q ((j:ℝ)+1) D m) = 0 :=
    measure_iUnion_null fun D ↦ measure_iUnion_null fun m ↦ measure_iUnion_null (hz D m)
  refine measure_mono_null ?_ hv
  rintro y ⟨x,hx,hy,hq,A,_,hA⟩
  obtain ⟨D,hD⟩ := exists_nat_gt y
  obtain ⟨j,hj⟩ := exists_nat_gt A
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hA.and hq)
  refine Set.mem_iUnion.mpr ⟨D,Set.mem_iUnion.mpr ⟨m+1,Set.mem_iUnion.mpr
    ⟨j,hD.le,x,hx,hy,?_⟩⟩⟩
  intro i hi
  obtain ⟨ha,hg⟩ := hm i (by omega)
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast (show 1 ≤ i by omega)))),hg⟩

end MovingMod

end RokickiConstant.GapModel
