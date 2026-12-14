/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicRepeatTargets

/-! # From equal blocks of odd prime residues to a mixed approximation -/

open Finset Filter Real
namespace RokickiConstant.MixedPower

theorem earlyRepeats_of_linearSubsequence (h : linearSubsequence) : earlyRepeats := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,hC.mono fun L hL ↦ ?_⟩
  let w (n : ℕ) (i : Fin L) : Fin 2 :=
    ⟨rokickiDigit (n+i), Nat.lt_succ_of_le (rokickiDigit_le_one _)⟩
  let f (i : Fin (C*L+1)) : Set.range w := ⟨w i, i, rfl⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    have hb := (Nat.card_le_card_of_injective f hi).trans hL
    rw [Nat.card_fin] at hb
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u,v,he,hne⟩ := hn
  have hw : ∀ i < L, rokickiDigit (u+i) = rokickiDigit (v+i) :=
    fun i hi ↦ congrArg Fin.val (congrFun (congrArg Subtype.val he) ⟨i,hi⟩)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨u,v,hl,Nat.le_of_lt_succ v.isLt,hw⟩
  · exact ⟨v,u,hl,Nat.le_of_lt_succ u.isLt,fun i hi ↦ (hw i hi).symm⟩

private theorem tail_distance {u v L : ℕ}
    (h : ∀ i < L, rokickiDigit (u+i) = rokickiDigit (v+i)) :
    |binaryTail rokickiDigit v - binaryTail rokickiDigit u| ≤ 1 / 2^L := by
  induction L generalizing u v with
  | zero =>
    obtain ⟨hu,hu'⟩ := binaryTail_mem_Icc rokickiDigit_le_one u
    obtain ⟨hv,hv'⟩ := binaryTail_mem_Icc rokickiDigit_le_one v
    rw [pow_zero, div_one, abs_le]
    constructor <;> linarith
  | succ L ih =>
    have hh := ih (u := u+1) (v := v+1) fun i hi ↦ by
      rw [add_assoc, add_assoc]
      exact h _ (by omega)
    have h₀ : rokickiDigit u = rokickiDigit v := h 0 (by omega)
    rw [binaryTail_succ rokickiDigit_le_one, binaryTail_succ rokickiDigit_le_one,
      h₀, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    rw [pow_succ, div_mul_eq_div_div, le_div_iff₀ (by norm_num), mul_comm]
    exact hh

private theorem repeat_integer {u v L : ℕ} (hu : u < v)
    (h : ∀ i < L, rokickiDigit (u+i) = rokickiDigit (v+i)) :
    ∃ a : ℤ, |((2^v - 2^u : ℕ) : ℝ)*rokickiConstant - a| ≤ 1 / 2^L := by
  have aux (n : ℕ) :
      2^n * rokickiConstant - binaryTail rokickiDigit n = (oeisA362583 n : ℝ) := by
    simpa [rokickiConstant,oeisA362583] using
      two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one n
  refine ⟨(oeisA362583 v:ℤ) - oeisA362583 u, ?_⟩
  rw [Nat.cast_sub (pow_le_pow_right₀ (by decide) hu.le), Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← aux u, ← aux v]
  convert tail_distance h using 2
  ring

/-- Discard the first half of the repeated blocks to force the denominator to
grow even for bounded lags. -/
private theorem shifted_repeat {C L N : ℕ} (hL : 2*(N+1) ≤ L) {u v : ℕ}
    (hu : u < v) (hv : v ≤ C*L)
    (h : ∀ i < L, rokickiDigit (u+i) = rokickiDigit (v+i)) :
    ∃ U V : ℕ, 0 < U ∧ U < V ∧ N ≤ 2^V - 2^U ∧
      ∃ a : ℤ, |((2^V - 2^U : ℕ) : ℝ)*rokickiConstant - a| ≤
        1 / ((2^V - 2^U : ℕ) : ℝ)^((↑(3*C+1:ℕ):ℝ)⁻¹) := by
  let M := L/2
  have hM : N < M := by unfold M; omega
  have hV : v+M ≤ M*(3*C+1) := by
    have hl : L ≤ 3*M := by unfold M; omega
    nlinarith [Nat.mul_le_mul_left C hl]
  have hu' : u+M < v+M := by omega
  have hd : N ≤ 2^(v+M) - 2^(u+M) := by
    have hp : 2^(u+M+1) ≤ (2:ℕ)^(v+M) := pow_le_pow_right₀ (by decide) hu'
    rw [pow_succ] at hp
    have : u+M < 2^(u+M) := Nat.lt_two_pow_self
    omega
  obtain ⟨a,ha⟩ := repeat_integer (L := M) hu' fun i hi ↦ by
    rw [add_assoc,add_assoc]
    exact h _ (by unfold M at *; omega)
  refine ⟨u+M,v+M,by omega,hu',hd,a,ha.trans (one_div_le_one_div_of_le ?_ ?_)⟩
  · have : 0 < 2^(v+M) - (2:ℕ)^(u+M) :=
      Nat.sub_pos_of_lt (pow_lt_pow_right₀ (by decide) hu')
    positivity
  · have hD : ((2^(v+M) - 2^(u+M) : ℕ) : ℝ) ≤ ((2:ℝ)^M)^(3*C+1) := by
      rw [← pow_mul]
      exact_mod_cast le_trans (Nat.sub_le _ _) (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hV)
    refine (rpow_le_rpow (by positivity) hD (by positivity)).trans_eq ?_
    rw [← rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity), rpow_one]

/-- For an integer within one unit of Dρ, the numerator contributes at most D. -/
theorem charge_numerator {D : ℕ} {a : ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hd : 1 < (D:ℝ)) (hx : 1 < (D:ℝ)*rokickiConstant)
    (he : |(D:ℝ)*rokickiConstant - a| ≤ 1 / (D:ℝ)^δ) :
    a ≠ 0 ∧ |rokickiConstant - a / (D:ℝ)| * (outside {2} a : ℝ) ≤ 1 / (D:ℝ)^δ := by
  have hd₀ := zero_lt_one.trans hd
  have hu := he.trans_lt ((div_lt_one (by positivity)).mpr (one_lt_rpow hd hδ))
  have ha : 0 < a := by
    have : 0 < (a:ℝ) := by linarith [(abs_lt.mp hu).2]
    exact_mod_cast this
  have hb : a ≤ D := by
    have : (a:ℝ) < D + 1 := by
      linarith [(abs_lt.mp hu).1, mul_le_mul_of_nonneg_left rokickiConstant_mem_Icc.2 hd₀.le]
    have : a < (D:ℤ) + 1 := by exact_mod_cast this
    omega
  have hW : outside {2} a ≤ D := by
    refine le_trans ?_ (show a.natAbs ≤ D by omega)
    unfold outside
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr ha.ne')).symm.le
    exact prod_le_prod_of_subset_of_one_le sdiff_subset
      fun p hp _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨ha.ne', ?_⟩
  rw [sub_div' hd₀.ne', mul_comm rokickiConstant, abs_div, abs_of_pos hd₀]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hW) (by positivity)).trans
    ((div_mul_cancel₀ _ hd₀.ne').le.trans he)

theorem repeatApproximationLaw_proof : repeatApproximationLaw := by
  rintro ⟨C,hC⟩
  let δ := (↑(3*C+1:ℕ):ℝ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let A (i : ℕ) : ℚ := if i = 0 then 1 else 0
  let B (i : ℕ) : ℚ := if i = 0 then 0 else 1
  refine ⟨{2},by simp [Nat.prime_two],{0,1,2},A,B,δ,hδ,frequently_atTop.mpr ?_⟩
  intro N
  have hx : 0 < rokickiConstant :=
    lt_of_le_of_ne rokickiConstant_mem_Icc.1 irrational_rokickiConstant'.ne_zero.symm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((eventually_ge_atTop N).and
    (ht.eventually_gt_atTop 1)).and ((ht.atTop_mul_const hx).eventually_gt_atTop 1))
  obtain ⟨L,hL,u,v,hu,hv,h⟩ := frequently_atTop.mp hC (2*(K+1))
  obtain ⟨U,V,hU,hV,hD,a,he⟩ := shifted_repeat hL hu hv h
  obtain ⟨⟨hN,hd⟩,hx'⟩ := hK _ hD
  obtain ⟨ha,hb⟩ := charge_numerator hδ hd hx' he
  let y (i : ℕ) : ℤ := if i = 0 then a else if i = 1 then 2^V else -(2^U)
  refine ⟨_,hN,y,a,by simp [y,ha],by simp [form,y,A],?_,?_⟩
  · rw [Nat.cast_sub (pow_le_pow_right₀ (by decide) hV.le)]
    simp [form,y,B,sub_eq_add_neg]
  · have hp : 0 < V := hU.trans hV
    have ho {i : ℕ} (hi : 0 < i) : outside {2} (2^i) = 1 := by
      simp [outside,Nat.primeFactors_pow 2 hi.ne',Nat.prime_two]
    have hm : outside {2} (-(2^U)) = 1 := by
      simp [outside,Nat.primeFactors_pow 2 hU.ne',Nat.prime_two]
    simpa [y,ho hp,hm] using hb

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.earlyRepeats_of_linearSubsequence
#print axioms RokickiConstant.MixedPower.repeatApproximationLaw_proof
