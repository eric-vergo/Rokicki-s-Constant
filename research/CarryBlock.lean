/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryBlockTargets

/-! # A nonzero multiplier for the four-word test with carries -/

open Real Filter Finset
namespace RokickiConstant.MixedPower

private theorem digit_lt {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : rokickiDigit i < b :=
  lt_of_le_of_lt (rokickiDigit_le_one i) hb

private theorem prefix_eq {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    (b:ℝ)^i * rokickiConstantBase b - primePrefix b i = expansionTail b rokickiDigit i := by
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  simpa [primePrefix, rokickiConstantBase] using pow_mul_tsum_sub_expansionTail hb (digit_lt hb) i

private theorem word_eq {b : ℕ} (hb : 2 ≤ b) (L i : ℕ) :
    (b:ℝ)^L * expansionTail b rokickiDigit i =
      carryWord b L i + expansionTail b rokickiDigit (i+L) := by
  rw [← prefix_eq hb, ← prefix_eq hb, pow_add]
  unfold carryWord
  push_cast
  ring

/-- The largest shift cannot cancel, even if the four starts are consecutive. -/
theorem carry_multiplier {b u v w z : ℕ} (hb : 2 ≤ b)
    (hu : u < v) (hv : v < w) (hw : w < z) :
    b^z + 2*(b^u+b^v) ≤ 3*b^z + b^w ∧ 3*b^z+b^w ≤ b^(z+2) := by
  have h₁ := pow_le_pow_right₀ (show 1 ≤ b by omega) hu.le
  have h₂ : b^(v+1) ≤ b^z := pow_le_pow_right₀ (by omega) (by omega)
  rw [pow_succ] at h₂
  have h₃ : b^w ≤ b^z := pow_le_pow_right₀ (by omega) hw.le
  have h₄ := Nat.mul_le_mul_left (b^v) hb
  have h₅ := Nat.mul_le_mul_left (b^z) (Nat.pow_le_pow_left hb 2)
  rw [pow_add]
  norm_num at h₅
  constructor <;> omega

private theorem carry_residual {b L u v w z : ℕ} (hb : 2 ≤ b) (hl : 4 ≤ L)
    (hu : u < v) (hv : v < w) (hw : w < z)
    (he : |3 * carryWord b L z + carryWord b L w -
      2 * (carryWord b L u + carryWord b L v)| ≤ (b:ℤ)^(L/4)) :
    let D := 3*b^z+b^w - 2*(b^u+b^v)
    ∃ a : ℤ, |(D:ℝ)*rokickiConstantBase b - a| ≤ 1 / (b:ℝ)^(L/4) := by
  intro D
  let m := L/4
  let f := expansionTail b rokickiDigit
  let t := 3*f z + f w - 2*(f u + f v)
  have ha : |(b:ℝ)^L * t| ≤ (b:ℝ)^m + 4 := by
    have hc : |3 * (carryWord b L z:ℝ) + carryWord b L w -
        2 * (carryWord b L u + carryWord b L v)| ≤ (b:ℝ)^m := by unfold m; exact_mod_cast he
    have ht : |3*f (z+L) + f (w+L) - 2*(f (u+L) + f (v+L))| ≤ 4 := by
      have h (i : ℕ) : f i ∈ Set.Icc (0:ℝ) 1 := expansionTail_mem_Icc hb (digit_lt hb) i
      rw [abs_le]
      constructor <;> linarith [(h (u+L)).1,(h (v+L)).1,(h (z+L)).1,(h (w+L)).1,
        (h (u+L)).2,(h (v+L)).2,(h (z+L)).2,(h (w+L)).2]
    refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add hc ht))
    apply le_of_eq
    congr 1
    unfold t f
    rw [mul_sub,mul_add,mul_left_comm _ 3,mul_left_comm _ 2,mul_add,word_eq hb,word_eq hb,
      word_eq hb,word_eq hb]
    ring
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have hm : (2:ℝ) ≤ (b:ℝ)^m :=
    hb'.trans (le_self_pow₀ hb₁ (show m ≠ 0 by unfold m; omega))
  have hpow : ((b:ℝ)^m)^4 ≤ (b:ℝ)^L := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb₁ (by unfold m; omega)
  have hq : (b:ℝ)^m + 4 ≤ ((b:ℝ)^m)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ((b:ℝ)^m))]
  have hh : |t| ≤ 1 / (b:ℝ)^m := by
    rw [le_div_iff₀ (by positivity)]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<b^L)] at ha
    have hh := (mul_le_mul_of_nonneg_right hpow (abs_nonneg t)).trans (ha.trans hq)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((b:ℝ)^m)^3)
    linarith only [hh]
  refine ⟨3*primePrefix b z + primePrefix b w - 2*(primePrefix b u + primePrefix b v), ?_⟩
  have hd := (carry_multiplier hb hu hv hw).1
  unfold D
  rw [Nat.cast_sub (by omega)]
  push_cast
  unfold t f at hh
  simp only [← prefix_eq hb] at hh
  exact (le_of_eq (congrArg abs (by ring))).trans hh

private theorem charge_word (S : Finset ℕ) {x : ℝ} (hx₁ : x ≤ 1) {D : ℕ} {a : ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hd : 1 < (D:ℝ)) (hx : 1 < (D:ℝ)*x)
    (he : |(D:ℝ)*x - a| ≤ 1 / (D:ℝ)^δ) :
    a ≠ 0 ∧ |x - a / (D:ℝ)| * (outside S a : ℝ) ≤ 1 / (D:ℝ)^δ := by
  have hd₀ := zero_lt_one.trans hd
  have hu := he.trans_lt ((div_lt_one (by positivity)).mpr (one_lt_rpow hd hδ))
  have ha : 0 < a := by
    have : 0 < (a:ℝ) := by linarith [(abs_lt.mp hu).2]
    exact_mod_cast this
  have hb : a ≤ D := by
    have : (a:ℝ) < D + 1 := by
      linarith [(abs_lt.mp hu).1, mul_le_mul_of_nonneg_left hx₁ hd₀.le]
    have : a < (D:ℤ) + 1 := by exact_mod_cast this
    omega
  have hW : outside S a ≤ D := by
    refine le_trans ?_ (show a.natAbs ≤ D by omega)
    unfold outside
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr ha.ne')).symm.le
    exact prod_le_prod_of_subset_of_one_le sdiff_subset
      fun p hp _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨ha.ne', ?_⟩
  rw [sub_div' hd₀.ne', mul_comm x, abs_div, abs_of_pos hd₀]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hW) (by positivity)).trans
    ((div_mul_cancel₀ _ hd₀.ne').le.trans he)

private theorem outside_power (b n : ℕ) : outside b.primeFactors ((b:ℤ)^n) = 1 := by
  by_cases hn : n = 0
  · simp [hn,outside]
  simp [outside,Nat.primeFactors_pow b hn]

theorem carryApproximationLaw_proof : carryApproximationLaw := by
  intro b hb
  rintro ⟨C,hC⟩
  let δ := (↑(7*C+2:ℕ):ℝ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let A (i : ℕ) : ℚ := if i = 0 then 1 else 0
  let B (i : ℕ) : ℚ := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else -2
  refine ⟨b.primeFactors,fun _ hp ↦ Nat.prime_of_mem_primeFactors hp,{0,1,2,3,4},A,B,δ,hδ,
    frequently_atTop.mpr ?_⟩
  intro N
  have hx : rokickiConstantBase b ∈ Set.Icc (0:ℝ) 1 := by
    simpa [expansionTail_zero,rokickiConstantBase] using expansionTail_mem_Icc hb (digit_lt hb) 0
  have hx' := lt_of_le_of_ne hx.1 (irrational_rokickiConstantBase hb).ne_zero.symm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((eventually_ge_atTop N).and
    (ht.eventually_gt_atTop 1)).and ((ht.atTop_mul_const hx').eventually_gt_atTop 1))
  obtain ⟨z,hz,u,v,w,L,hu,hv,hw,hL,he⟩ := frequently_atTop.mp hC (K+4*C+1)
  have hl : 4 ≤ L := by
    by_contra! hlt
    nlinarith
  let m := L/4
  let D := 3*b^z + b^w - 2*(b^u+b^v)
  obtain ⟨hlo,hhi⟩ := carry_multiplier hb hu hv hw
  have hD : K ≤ D := by
    have hz' := (Nat.lt_two_pow_self (n := z)).trans_le (Nat.pow_le_pow_left hb z)
    unfold D
    omega
  obtain ⟨⟨hN,hd⟩,hxD⟩ := hK D hD
  have hupper : D ≤ (b^m)^(7*C+2) := by
    refine ((Nat.sub_le _ _).trans hhi).trans ?_
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by omega)
    have : L ≤ 7*m := by unfold m; omega
    have : 1 ≤ m := by unfold m; omega
    nlinarith
  have hscale : (D:ℝ)^δ ≤ (b:ℝ)^m := by
    have hu' : (D:ℝ) ≤ ((b:ℝ)^m)^(7*C+2) := by exact_mod_cast hupper
    refine (rpow_le_rpow (by positivity) hu' hδ.le).trans_eq ?_
    unfold δ
    rw [← rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity), rpow_one]
  obtain ⟨a,ha⟩ := carry_residual hb hl hu hv hw he
  obtain ⟨ha',he'⟩ := charge_word b.primeFactors hx.2 hδ hd hxD
    (ha.trans (one_div_le_one_div_of_le (by positivity) hscale))
  let y (i : ℕ) : ℤ := if i = 0 then a else if i = 1 then b^z else if i = 2 then b^w
    else if i = 3 then b^u else b^v
  have hb₀ : b ≠ 0 := by omega
  refine ⟨D,hN,y,a,by simp [y,ha',hb₀],by simp [form,y,A],?_,?_⟩
  · unfold D
    rw [Nat.cast_sub (by omega)]
    simp [form,y,B]
    ring
  · simpa [y,outside_power] using he'

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.carry_multiplier
#print axioms RokickiConstant.MixedPower.carryApproximationLaw_proof
