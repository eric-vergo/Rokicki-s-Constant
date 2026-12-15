/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorLocalMask
import research.PrimeXorKernelScore

/-! # The difference of the two scores is an average of short-range rows -/

open Finset
open scoped symmDiff
namespace RokickiConstant.PrimeXor.LocalSigns
open GapWords DampedRace Kernel

variable {L n m : ℕ} {w : ℝ → ℝ} {S : Set ℕ} {f : Stream → ℝ} {C : ℝ}

private structure Pair (L n m : ℕ) (C : ℝ) (f : Stream → ℝ) : Prop where
  row : Row L n f
  bound : ∀ x, |f x| ≤ C
  far : 2*L ≤ n-m → ∀ x, f x = 0

private theorem Pair.mono (h : Pair L n m C f) {D : ℝ} (hd : C ≤ D) : Pair L n m D f :=
  ⟨h.row,fun x ↦ (h.bound x).trans hd,h.far⟩

private theorem Pair.scale (h : Pair L n m C f) (a : ℝ) (ha : 0 ≤ a) :
    Pair L n m (a*C) (fun x ↦ a*f x) := by
  refine ⟨h.row.scale a,fun x ↦ ?_,fun hd x ↦ by rw [h.far hd x,mul_zero]⟩
  rw [abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (h.bound x) ha

private theorem Pair.sum {α : Type*} (T : Finset α) (F : α → Stream → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ T, Pair L n m (g a) (F a)) :
    Pair L n m (∑ a ∈ T, g a) (fun x ↦ ∑ a ∈ T, F a x) :=
  ⟨Row.sum T F (fun i hi ↦ (h i hi).row),
    fun x ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ (h i hi).bound x),
    fun hd x ↦ sum_eq_zero fun i hi ↦ (h i hi).far hd x⟩

private theorem term_bound (S : Set ℕ) (m i j) (I : Finset ℕ) (x) :
    |term S m i j I x| ≤ 1 := by
  unfold term
  split <;> simp [abs_mul,abs_character]

private theorem pair_mask (hs : ∀ q : ℕ, 0 < q → 4*q ∉ S) (hm : m ≤ n)
    {J : Finset ℕ} (hj : J ⊆ range L) :
    let I := J ∆ shift J (n-m)
    Pair L n m 2 (fun x ↦ selected S x L m I - selected S (parityCode 4 x) L m I) := by
  classical
  intro I
  let t i j x := term S m i j I x - term S m i j I (parityCode 4 x)
  have hv i (hi : i ∈ range L) j (hk : j ∈ range L) : Pair L n m 2 (t i j) := by
    obtain ⟨hr,hf⟩ := term_row hs hj (mem_range.mp hi) (mem_range.mp hk) hm
    refine ⟨hr,fun x ↦ ?_,hf⟩
    exact (abs_sub _ _).trans ((add_le_add (term_bound _ _ _ _ _ _)
      (term_bound _ _ _ _ _ _)).trans_eq (by norm_num))
  have h := (Pair.sum (range L) (fun i x ↦ ∑ j ∈ range L, t i j x)
    (fun _ ↦ ∑ _j ∈ range L, (2:ℝ))
    (fun i hi ↦ Pair.sum (range L) (t i) (fun _ ↦ 2) (hv i hi))).scale
      (((L:ℝ)^2)⁻¹) (by positivity)
  have he : ((L:ℝ)^2)⁻¹ * (∑ _i ∈ range L, ∑ _j ∈ range L, (2:ℝ)) ≤ 2 := by
    rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]
    by_cases h : L = 0
    · simp [h]
    exact le_of_eq (by field_simp)
  simpa only [t,term,selected,sum_sub_distrib,mul_sub,div_eq_inv_mul] using h.mono he

noncomputable def contrast (S : Set ℕ) (L n m : ℕ) (x : Stream) : ℝ :=
  packet (selected S x L m) L (n-m) - packet (selected S (parityCode 4 x) L m) L (n-m)

private theorem pair_contrast (hs : ∀ q : ℕ, 0 < q → 4*q ∉ S) (hm : m ≤ n) :
    Pair L n m 2 (contrast S L n m) := by
  let T r := (range r).powerset.filter (fun J ↦ J.Nonempty)
  let v J x := selected S x L m (J ∆ shift J (n-m)) -
    selected S (parityCode 4 x) L m (J ∆ shift J (n-m))
  have hv (r) (hr : r ∈ Ioc 0 L) : Pair L n m ((1/2:ℝ)^r*2)
      (fun x ↦ (1/4:ℝ)^r * ∑ J ∈ T r, v J x) := by
    refine ((Pair.sum (T r) v (fun _ ↦ 2) (fun J hJ ↦ pair_mask hs hm
      ((mem_powerset.mp (mem_filter.mp hJ).1).trans
        (range_mono (mem_Ioc.mp hr).2)))).scale _ (by positivity)).mono ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    have hc : (T r).card ≤ 2^r :=
      (card_le_card (filter_subset _ _)).trans_eq (by simp)
    have hc' : ((T r).card:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hc'
      (by positivity : 0 ≤ (1/4:ℝ)^r)).trans_eq (by rw [← mul_pow]; norm_num)) (by norm_num)
  have hg : (∑ r ∈ Ioc 0 L, (1/2:ℝ)^r * 2) ≤ 2 := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by norm_num) ((geom_interval 0 L (Nat.zero_le _)).trans_eq
      (pow_zero _))
  change Pair L n m 2 (fun x ↦ contrast S L n m x)
  simpa only [contrast,packet,v,T,sum_sub_distrib,mul_sub] using
    (Pair.sum (Ioc 0 L) (fun r x ↦ (1/4:ℝ)^r * ∑ J ∈ T r, v J x)
      (fun r ↦ (1/2:ℝ)^r*2) hv).mono hg

noncomputable def rowValue (w : ℝ → ℝ) (S : Set ℕ) (L n : ℕ) (x : Stream) : ℝ :=
  ∑ m ∈ range n, w (((oddPrime n - oddPrime m : ℕ) : ℝ) / L) * contrast S L n m x

theorem row_local (w : ℝ → ℝ) (hs : ∀ q : ℕ, 0 < q → 4*q ∉ S) (L n) :
    Row L n (rowValue w S L n) := by
  unfold rowValue
  exact Row.sum _ _ (fun m hm ↦ (pair_contrast hs (mem_range.mp hm).le).row.scale _)

theorem row_bound (hw : admissible w) (hs : ∀ q : ℕ, 0 < q → 4*q ∉ S) (L n x) :
    |rowValue w S L n x| ≤ 4*w 0*L := by
  let D := Ico (n-2*L) n
  have h (m) (hm : m ∈ range n) :
      |w (((oddPrime n - oddPrime m : ℕ) : ℝ) / L) * contrast S L n m x| ≤
        if m ∈ D then w 0*2 else 0 := by
    have h₀ := mem_range.mp hm
    have hp := pair_contrast (L:=L) hs h₀.le
    by_cases hd : m ∈ D
    · have hu : 0 ≤ ((oddPrime n - oddPrime m : ℕ) : ℝ) / L := by positivity
      rw [ite_eq_left hd,abs_mul,abs_of_pos (hw.2 _ hu)]
      exact mul_le_mul (hw.1 (show (0:ℝ) ≤ 0 from le_rfl) hu hu) (hp.bound x)
        (abs_nonneg _) (hw.2 0 le_rfl).le
    simp only [D,mem_Ico] at hd
    rw [hp.far (by omega) x,mul_zero,abs_zero]
    split <;> first | exact le_rfl | exact mul_nonneg (hw.2 0 le_rfl).le (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range n).filter (· ∈ D)).card ≤ 2*L := by
    refine (card_le_card (show _ ⊆ D from fun _ h ↦ (mem_filter.mp h).2)).trans ?_
    unfold D
    rw [Nat.card_Ico]
    omega
  have hc' : (((range n).filter (· ∈ D)).card:ℝ) ≤ 2*L := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hc' (mul_nonneg (hw.2 0 le_rfl).le
    (by norm_num))).trans_eq (by ring)

theorem row_eq (w : ℝ → ℝ) (S : Set ℕ) (x : Stream) (N : ℕ) :
    physicalScore w S x N - physicalScore w S (parityCode 4 x) N =
      (∑ n ∈ range N, rowValue w S (depth N) n x) / N := by
  simp only [physicalScore,rowValue,contrast,distance,packet,mul_sub,sum_sub_distrib,sub_div]

end RokickiConstant.PrimeXor.LocalSigns

#print axioms RokickiConstant.PrimeXor.LocalSigns.row_local
#print axioms RokickiConstant.PrimeXor.LocalSigns.row_bound
