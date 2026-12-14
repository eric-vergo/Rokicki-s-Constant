/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BlockSumTargets
import research.DyadicRepeat

/-! # Controlling two pair sums of prime blocks with carries -/

open Real Filter Finset
namespace RokickiConstant.MixedPower

private noncomputable abbrev tail := binaryTail rokickiDigit

private theorem prefix_tail (u : ℕ) :
    2^u * rokickiConstant - (oeisA362583 u : ℝ) = tail u := by
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  simpa [rokickiConstant,oeisA362583] using
    two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one u

private theorem block_tail (L u : ℕ) :
    2^L * tail u = (blockValue L u : ℝ) + tail (u+L) := by
  rw [← prefix_tail, ← prefix_tail, pow_add]
  unfold blockValue
  push_cast
  ring

private theorem sum_bound {L u v w z : ℕ}
    (h : |blockValue L w + blockValue L z - (blockValue L u + blockValue L v)| ≤ 2^(L/4)) :
    (2:ℝ)^L * |tail w + tail z - (tail u + tail v)| ≤ 2^(L/4) + 2 := by
  obtain ⟨hu,hu'⟩ := binaryTail_mem_Icc rokickiDigit_le_one (u+L)
  obtain ⟨hv,hv'⟩ := binaryTail_mem_Icc rokickiDigit_le_one (v+L)
  obtain ⟨hw,hw'⟩ := binaryTail_mem_Icc rokickiDigit_le_one (w+L)
  obtain ⟨hz,hz'⟩ := binaryTail_mem_Icc rokickiDigit_le_one (z+L)
  have hb : |(blockValue L w:ℝ) + blockValue L z - (blockValue L u + blockValue L v)| ≤
      2^(L/4) := by exact_mod_cast h
  have ht : |tail (w+L) + tail (z+L) - (tail (u+L) + tail (v+L))| ≤ 2 := by
    unfold tail
    rw [abs_le]
    constructor <;> linarith
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^L), ← abs_mul,
    mul_sub, mul_add, mul_add, block_tail, block_tail, block_tail, block_tail]
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add hb ht))
  apply le_of_eq
  congr 1
  ring

private theorem amplify {L : ℕ} {t : ℝ} (hl : 4 ≤ L)
    (ht : (2:ℝ)^L * |t| ≤ 2^(L/4) + 2) :
    |2^(L/4) * t| ≤ 1 / 2^(L/4) := by
  let m := L/4
  have hq : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m by unfold m; omega)
  have hp : (2:ℝ)^m + 2 ≤ (2^m)^2 := by nlinarith
  have hb : (2:ℝ)^L * |t| ≤ (2^m)^2 := ht.trans hp
  have hx := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show m*4 ≤ L by unfold m; omega))
    (abs_nonneg t)).trans hb
  rw [pow_mul] at hx
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^(L/4)), le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (2^m)^2)
  change (2^m)^2 * (2^m * |t| * 2^m) ≤ _
  linarith only [hx]

private theorem block_denominator {C L u v w z : ℕ} (hl : 4 ≤ L)
    (hu : u < v) (hv : v < z) (hw : w < z) (hz : z ≤ C*L) :
    let m := L/4
    let d := 2^w + 2^z - (2^u + 2^v)
    2^u + 2^v ≤ (2:ℕ)^w + 2^z ∧ 2^m ≤ 2^m * d ∧
      2^m * d ≤ ((2:ℕ)^m)^(7*C+2) := by
  intro m d
  have hM : 1 ≤ m := by unfold m; omega
  have htz : 2^u + 2^v < (2:ℕ)^z := by
    have hu' := pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hu
    have hv' : (2:ℕ)^(v+1) ≤ 2^z := pow_le_pow_right₀ (by decide) hv
    rw [pow_succ] at hv'
    omega
  have hlt := htz.trans_le (Nat.le_add_left (2^z) (2^w))
  refine ⟨hlt.le,Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hlt),?_⟩
  have hw' := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hw.le
  have hd : d ≤ (2:ℕ)^(z+1) := by
    refine (Nat.sub_le _ _).trans ?_
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right hw' _
  apply (Nat.mul_le_mul_left _ hd).trans
  rw [← pow_add, ← pow_mul]
  apply pow_le_pow_right₀ (by decide)
  have ht : L ≤ 7*m := by unfold m; omega
  nlinarith [Nat.mul_le_mul_left C ht]

private theorem block_integer {C L u v w z : ℕ} (hl : 4 ≤ L)
    (hu : u < v) (hv : v < z) (hw : w < z) (hz : z ≤ C*L)
    (he : |blockValue L w + blockValue L z - (blockValue L u + blockValue L v)| ≤ 2^(L/4)) :
    let m := L/4
    let D := 2^m * (2^w + 2^z - (2^u + 2^v) : ℕ)
    ∃ a : ℤ, |(D:ℝ)*rokickiConstant - a| ≤ 1 / (D:ℝ)^((↑(7*C+2:ℕ):ℝ)⁻¹) := by
  intro m D
  obtain ⟨hs,hD,hD'⟩ := block_denominator hl hu hv hw hz
  have hd : 0 < D := (Nat.two_pow_pos _).trans_le hD
  refine ⟨2^m * ((oeisA362583 w:ℤ) + oeisA362583 z - (oeisA362583 u + oeisA362583 v)), ?_⟩
  have hh := amplify hl (sum_bound he)
  rw [← prefix_tail, ← prefix_tail, ← prefix_tail, ← prefix_tail] at hh
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) (show
      (D:ℝ)^((↑(7*C+2:ℕ):ℝ)⁻¹) ≤ (2:ℝ)^m from ?_))
  · unfold D
    rw [Nat.cast_mul,Nat.cast_sub hs]
    push_cast
    convert hh using 2
    unfold m
    ring
  · have hb : (D:ℝ) ≤ ((2:ℝ)^m)^(7*C+2) := by exact_mod_cast hD'
    refine (rpow_le_rpow (by positivity) hb (by positivity)).trans_eq ?_
    rw [← rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity), rpow_one]

theorem blockSumApproximationLaw_proof : blockSumApproximationLaw := by
  rintro ⟨C,hC⟩
  let δ := (↑(7*C+2:ℕ):ℝ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let A (i : ℕ) : ℚ := if i = 0 then 1 else 0
  let B (i : ℕ) : ℚ := if i = 0 then 0 else 1
  refine ⟨{2},by simp [Nat.prime_two],{0,1,2,3,4},A,B,δ,hδ,frequently_atTop.mpr ?_⟩
  intro N
  have hx : 0 < rokickiConstant :=
    lt_of_le_of_ne rokickiConstant_mem_Icc.1 irrational_rokickiConstant'.ne_zero.symm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((eventually_ge_atTop N).and
    (ht.eventually_gt_atTop 1)).and ((ht.atTop_mul_const hx).eventually_gt_atTop 1))
  obtain ⟨L,hL,u,v,w,z,hu,hv,hw,hz,he⟩ := frequently_atTop.mp hC (4*(K+1))
  have hl : 4 ≤ L := by omega
  let m := L/4
  have hm : K < m := by unfold m; omega
  obtain ⟨hs,hD,_⟩ := block_denominator hl hu hv hw hz
  obtain ⟨a,ha⟩ := block_integer hl hu hv hw hz he
  obtain ⟨⟨hN,hd⟩,hx'⟩ := hK _ ((hm.trans Nat.lt_two_pow_self).le.trans hD)
  obtain ⟨ha',hb⟩ := charge_numerator hδ hd hx' ha
  let y (i : ℕ) : ℤ := if i = 0 then a else if i = 1 then 2^(w+m)
    else if i = 2 then 2^(z+m) else if i = 3 then -(2^(u+m)) else -(2^(v+m))
  refine ⟨_,hN,y,a,by simp [y,ha'],by simp [form,y,A],?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_sub hs]
    simp [form,y,B,m,pow_add]
    ring
  · have hp (i : ℕ) : outside {2} (2^(i+m)) = 1 := by
      simp [outside,Nat.primeFactors_pow 2 (show i+m ≠ 0 by omega),Nat.prime_two]
    have hn (i : ℕ) : outside {2} (-(2^(i+m))) = 1 := by
      simp [outside,Nat.primeFactors_pow 2 (show i+m ≠ 0 by omega),Nat.prime_two]
    simpa [y,hp,hn] using hb

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.blockSumApproximationLaw_proof
