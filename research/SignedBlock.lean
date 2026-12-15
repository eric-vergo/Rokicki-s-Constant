/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SignedBlockTargets

/-! # From prime-race separation to modular lower bounds for signed block sums -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

private theorem centered_sum (t : Finset ℕ) (c : ℕ → ℤ) (u : ℕ → ℕ) (L : ℕ) :
    |∑ i ∈ t, (c i : ℝ) * binaryTail rokickiDigit (u i + L)| ≤
      ((∑ i ∈ t, |(c i:ℝ)|) + |∑ i ∈ t, (c i:ℝ)|) / 2 := by
  let f (i : ℕ) := binaryTail rokickiDigit (u i + L)
  have h (i : ℕ) : |f i - 1/2| ≤ 1/2 := by
    unfold f
    obtain ⟨h₁,h₂⟩ := binaryTail_mem_Icc rokickiDigit_le_one (u i + L)
    rw [abs_le]
    constructor <;> linarith
  have hh : |∑ i ∈ t, (c i : ℝ) * (f i - 1/2)| ≤ (∑ i ∈ t, |(c i : ℝ)|) * (1/2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at hh
  have hb := abs_add_le ((∑ i ∈ t, (c i : ℝ) * f i) - (∑ i ∈ t, (c i : ℝ)) * (1/2))
    ((∑ i ∈ t, (c i : ℝ)) * (1/2))
  rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hb
  exact hb.trans (by linarith only [hh])

private theorem block_identity (L u : ℕ) :
    (2:ℝ)^L * (2^u * rokickiConstant - (oeisA362583 u:ℝ)) =
      blockValue L u + binaryTail rokickiDigit (u+L) := by
  have ha : 2^(u+L) * rokickiConstant - binaryTail rokickiDigit (u+L) =
      (oeisA362583 (u+L) : ℝ) := by
    simpa [rokickiConstant,oeisA362583] using
      two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one (u+L)
  unfold blockValue
  push_cast
  rw [← ha,pow_add]
  ring

private theorem signed_approximation (L : ℕ) (t : Finset ℕ) (c : ℕ → ℤ) (u : ℕ → ℕ)
    (h : ℤ) {s q : ℕ} (hs : (∑ i ∈ t, c i * 2^(u i)) = (q:ℤ)*2^s) :
    ∃ a : ℤ, (2:ℝ)^L * |q * 2^s * rokickiConstant - a| ≤
      |(∑ i ∈ t, (c i:ℝ) * blockValue L (u i)) - h * 2^L| +
        ((∑ i ∈ t, |(c i:ℝ)|) + |∑ i ∈ t, (c i:ℝ)|) / 2 := by
  have hs' : ∑ i ∈ t, (c i:ℝ) * 2^(u i) = (q:ℝ)*2^s := by exact_mod_cast hs
  have hb := sum_congr (s₁ := t) (s₂ := t) rfl
    (fun i _ ↦ congrArg (fun x : ℝ ↦ (c i:ℝ) * x) (block_identity L (u i)))
  simp_rw [mul_left_comm (c := _) (a := (_ : ℝ)) (b := (2:ℝ)^L),
    ← mul_sum, mul_add, sum_add_distrib, mul_sub, sum_sub_distrib,
    ← mul_assoc, ← sum_mul, hs'] at hb
  refine ⟨(∑ i ∈ t, c i * oeisA362583 (u i)) + h, ?_⟩
  push_cast
  conv_lhs => rw [← abs_of_pos (by positivity : (0:ℝ)<2^L), ← abs_mul, ← sub_sub, mul_sub, hb]
  refine le_trans ?_ ((abs_add_le _ _).trans
    (add_le_add le_rfl (centered_sum t c u L)))
  apply le_of_eq
  congr 1
  ring

private theorem grid_lower (hg : Stammer.proportionalGridLaw) (C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∀ s q P : ℕ,
    s ≤ C*m → 0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    let p := (oddPrime (s+m) : ℝ)
    K * log p ^ 8 * P < p ^ (1/6 : ℝ) →
    ∀ a : ℤ, 1 < (2:ℝ)^(2*m) * |q * 2^s * rokickiConstant - a| := by
  obtain ⟨K,hK,hg'⟩ := hg (1/((C:ℝ)+2)) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg'
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with m hm hm'
  intro s q P hs hq hp hP p h a
  have hl := hN (s+m) (by omega) q P hq hp hP h (2^m*a)
  have he : ⌊(1/((C:ℝ)+2)) * ↑(s+m)⌋₊ < m := by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [Nat.cast_add,one_div,inv_mul_lt_iff₀ (by positivity)]
    have h' : (s:ℝ) ≤ C*m := by exact_mod_cast hs
    nlinarith only [h',show (0:ℝ)<m by positivity]
  have hh := (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) he)).trans_le hl
  rw [div_lt_iff₀ (by positivity), Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    pow_add, show (q:ℝ) * (2^s * 2^m) * rokickiConstant - 2^m * a =
    2^m * (q * 2^s * rokickiConstant - a) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^m)] at hh
  rw [two_mul,pow_add]
  rw [mul_right_comm]
  exact hh

theorem signedBlock_of_grid (hg : Stammer.proportionalGridLaw) : signedBlockLaw := by
  intro C
  obtain ⟨K,hK,he⟩ := grid_lower hg C
  refine ⟨K,hK,he.mono ?_⟩
  intro m hm s q P hs hq hp hP p ht L t c u h heq
  obtain ⟨a,ha⟩ := signed_approximation L t c u h heq
  have hl := hm s q P hs hq hp hP ht a
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ha (by positivity))
  convert mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ)<2^L) using 1 <;> ring

theorem blockSumOrder_of_signedBlock (hg : signedBlockLaw) : blockSumOrderLaw := by
  intro C
  obtain ⟨K,hK,hg'⟩ := hg (C*7)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg'
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (4*(N+1))] with L hL
  intro u v w z s q P h hs hq hp hP hd he p
  by_contra! hlt
  let m := L/4
  have hm : N < m := by unfold m; omega
  have hs' : s ≤ C*7*m := by
    rw [mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ (by unfold m; omega))
  let c (i : ℕ) : ℤ := if i < 2 then 1 else -1
  let a (i : ℕ) : ℕ := if i = 0 then w else if i = 1 then z else if i = 2 then u else v
  have hd' : (2:ℤ)^w + 2^z = 2^u + 2^v + (q:ℤ)*2^s := by exact_mod_cast hd
  have hd'' : (∑ i ∈ ({0,1,2,3} : Finset ℕ), c i * 2^(a i)) = (q:ℤ)*2^s := by
    norm_num [c,a]
    linarith
  have hb := hN m hm.le s q P hs' hq hp hP hlt L _ c a h hd''
  norm_num [c,a] at hb
  have he' : |(blockValue L w:ℝ) + blockValue L z - (blockValue L u + blockValue L v) - h*2^L|
      ≤ 2^m := by unfold m; exact_mod_cast he
  have hq' : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m by omega)
  have hh : (2:ℝ)^m + 2 ≤ 2^(2*m) := by rw [mul_comm 2 m, pow_mul]; nlinarith
  have hl : (2:ℝ)^(2*m) * 2^(2*m) ≤ 2^L := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  apply hb.not_ge
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hl
  apply le_trans _ hh
  refine add_le_add ?_ le_rfl
  refine le_trans (le_of_eq ?_) he'
  congr 1
  ring

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.signedBlock_of_grid
#print axioms RokickiConstant.MixedPower.blockSumOrder_of_signedBlock
