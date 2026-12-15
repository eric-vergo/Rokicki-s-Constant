/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorDivergenceTargets
import research.PrimeXorBlockSource
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Sparse changes preserving every finite sign mean -/

open Finset Filter Topology
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

theorem exists_normal_bits : ∃ x : ℕ → Bit, Normal x := by
  obtain ⟨x,hx⟩ := blockSourceLaw_proof 2 le_rfl
  refine ⟨fun n ↦ x (2*n),(normal_iff_bias _).mpr ?_⟩
  intro I hi
  refine (hx _ (hi.image (fun n ↦ 2*n))).congr (fun N ↦ ?_)
  unfold bias character
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun m _ ↦ ?_)
  rw [prod_image (Set.injOn_of_injective
    (show Function.Injective (fun n : ℕ ↦ 2*n) by intro i j h; dsimp at h; omega))]
  simp only [Nat.left_distrib]

namespace SparseBlocks

def width (k : ℕ) := 8 * 2^k

theorem width_le (k : ℕ) : 8 ≤ width k := Nat.le_mul_of_pos_right _ (by positivity)

variable (K : ℕ → ℕ)

def patch (k : ℕ) := Ico (width k * K k - 4*K k) (width k * K k)

def hits (a N k : ℕ) := (range N).filter fun m ↦ m+a ∈ patch K k

theorem hits_le (a N k : ℕ) : (hits K a N k).card ≤ 4*K k := by
  refine le_trans (card_le_card_of_injOn (s := hits K a N k) (t := patch K k) (· + a)
    (fun _ h ↦ (mem_filter.mp h).2) (Set.injOn_of_injective (add_left_injective _))) ?_
  rw [patch,Nat.card_Ico]
  omega

noncomputable def frac (a N k : ℕ) : ℝ := ((hits K a N k).card:ℝ) / N

theorem frac_nonneg (a N k : ℕ) : 0 ≤ frac K a N k := by unfold frac; positivity

theorem frac_le (a N k : ℕ) (hn : 0 < N) :
    frac K a N k ≤ (a+1:ℝ)*(1/2:ℝ)^k := by
  by_cases h : (hits K a N k).Nonempty
  · obtain ⟨m,hm⟩ := h
    obtain ⟨hm,hi⟩ := mem_filter.mp hm
    have hu := (mem_Ico.mp hi).1
    have hmk : 8*K k ≤ width k*K k := Nat.mul_le_mul_right _ (width_le k)
    have h₁ : 2^k * 4 * K k ≤ N+a := by
      have he : width k * K k = 2*(2^k*4*K k) := by unfold width; ring
      have := mem_range.mp hm
      omega
    have h₂ : (hits K a N k).card * 2^k ≤ (a+1)*N := calc
      _ ≤ 4*K k*2^k := Nat.mul_le_mul_right _ (hits_le K a N k)
      _ = 2^k*4*K k := by ring
      _ ≤ N+a := h₁
      _ ≤ _ := by nlinarith
    rw [frac,one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h₂
  rw [frac,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div]
  positivity

theorem union_density (a : ℕ) :
    Tendsto (fun N ↦ ∑' k, frac K a N k) atTop (𝓝 0) := by
  have hf (k) : Tendsto (fun N ↦ frac K a N k) atTop (𝓝 0) := by
    apply squeeze_zero (fun N ↦ frac_nonneg K a N k) _
      (tendsto_const_div_atTop_nhds_zero_nat ((4*K k : ℕ) : ℝ))
    exact fun N ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hits_le K a N k))
      (Nat.cast_nonneg _)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (a+1:ℝ)
  have ht := tendsto_tsum_of_dominated_convergence (f := frac K a) hs hf (by
    filter_upwards [eventually_gt_atTop 0] with N hn k
    rw [Real.norm_eq_abs,abs_of_nonneg (frac_nonneg K a N k)]
    exact frac_le K a N k hn)
  simpa only [tsum_zero] using ht

open scoped Classical in
noncomputable def modify (x : ℕ → Bit) (n : ℕ) : Bit :=
  if ∃ k, n ∈ patch K k then 0 else x n

theorem modify_normal (hk : ∀ k, k+1 ≤ K k) {x : ℕ → Bit} (hx : Normal x) :
    Normal (modify K x) := by
  classical
  rw [normal_iff_bias] at hx ⊢
  intro I hi
  have ht := (tendsto_finsetSum I (fun a _ ↦ union_density K a)).const_mul 2
  simp only [sum_const_zero,mul_zero] at ht
  suffices Tendsto (fun N ↦ bias (modify K x) I N - bias x I N) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using this.add (hx I hi)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0] with N hn
  let b (a m : ℕ) : ℝ := if ∃ k, m+a ∈ patch K k then 1 else 0
  have hb (a m) : 0 ≤ b a m := by unfold b; split <;> norm_num
  have he (m) : |character (modify K x) I m - character x I m| ≤ 2 * ∑ a ∈ I, b a m := by
    by_cases h : ∃ a ∈ I, ∃ k, m+a ∈ patch K k
    · obtain ⟨a,ha,h⟩ := h
      refine (abs_sub _ _).trans ?_
      rw [abs_character,abs_character]
      have hu := single_le_sum (f := fun i ↦ b i m) (fun i _ ↦ hb i m) ha
      rw [show b a m = 1 from ite_eq_left h] at hu
      linarith
    push Not at h
    have hq : character (modify K x) I m = character x I m := by
      apply prod_congr rfl
      intro a ha
      simp [modify,h a ha]
    rw [hq,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ hb _ _)
  rw [Real.norm_eq_abs,bias,bias,← sub_div,abs_div,Nat.abs_cast,← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun m _ ↦ he m))) (Nat.cast_nonneg N)).trans ?_
  rw [← mul_sum,sum_comm,mul_div_assoc,sum_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro a _
  have hs : Summable (frac K a N) := Summable.of_nonneg_of_le (frac_nonneg K a N)
    (fun k ↦ frac_le K a N k hn) ((summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
  refine le_trans ?_ (hs.sum_le_tsum (range (N+a)) fun _ _ ↦ frac_nonneg K a N _)
  simp only [frac,hits,← sum_boole,← sum_div]
  rw [sum_comm (s := range (N+a))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro m hm
  unfold b
  split
  · rename_i h
    obtain ⟨k,hk'⟩ := h
    have hu := (mem_Ico.mp hk').1
    have := Nat.mul_le_mul_right (K k) (width_le k)
    have hkn := hk k
    have hmn := mem_range.mp hm
    have hd : k ∈ range (N+a) := mem_range.mpr (by omega)
    exact le_trans (le_of_eq (ite_eq_left hk').symm)
      (single_le_sum (f := fun i ↦ if m+a ∈ patch K i then (1:ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hd)
  exact sum_nonneg fun _ _ ↦ by split <;> norm_num

end SparseBlocks

open SparseBlocks in
theorem sparseBlocksLaw_proof : sparseBlocksLaw := by
  intro P hp
  have h (k : ℕ) := ((eventually_ge_atTop (k+1)).and (hp _ (width_le k))).exists
  choose K hk using h
  obtain ⟨x,hx⟩ := exists_normal_bits
  refine ⟨SparseBlocks.modify K x,modify_normal K (fun k ↦ (hk k).1) hx,?_⟩
  intro M
  refine ⟨width M,K M,width_le _,le_trans (Nat.le_succ M) ((hk M).1.trans
    (Nat.le_mul_of_pos_left _ (by have := width_le M; omega))),(hk M).2,?_⟩
  intro n hn
  exact ite_eq_left ⟨M,hn⟩

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.sparseBlocksLaw_proof
