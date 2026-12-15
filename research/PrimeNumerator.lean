/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNumeratorTargets
import research.RootGridPrefix
import Mathlib.Combinatorics.Colex

/-! # Reversing signed powers for numerators at block denominators -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

/-- Terms above the binary point contribute an integer. The remaining terms have
distinct reversed exponents, even when the original sum has large cancellations. -/
private theorem reverse_terms {s : Finset ℕ} {σ : ℕ → ℤ} {B : ℤ}
    (hσ : ∀ j ∈ s, |σ j| = 1) (hb : B = ∑ j ∈ s, σ j * (2:ℤ)^j) (M : ℕ) :
    ∃ (K : ℤ) (w : Finset ℕ) (τ : ℕ → ℤ), (∀ v ∈ w, |τ v| = 1) ∧
      (B:ℝ)/2^M = K + correction w τ ∧ (∀ v ∈ w, v ≤ M ∧ M-v ∈ s) := by
  let lo := s.filter fun j ↦ j ≤ M
  let hi := s.filter fun j ↦ ¬ j ≤ M
  let w := lo.image (M - ·)
  let τ := fun v ↦ σ (M-v)
  let K := ∑ j ∈ hi, σ j * (2:ℤ)^(j-M)
  have hw : ∀ v ∈ w, v ≤ M ∧ M-v ∈ s := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    rw [Nat.sub_sub_self (mem_filter.mp hj).2]
    exact ⟨Nat.sub_le _ _,(mem_filter.mp hj).1⟩
  refine ⟨K,w,τ,fun v hv ↦ hσ _ (hw v hv).2,?_,hw⟩
  have hl : (∑ j ∈ lo, σ j * (2:ℤ)^j : ℤ) / (2:ℝ)^M = correction w τ := by
    have hinj : Set.InjOn (M - ·) ↑lo := by
      intro j hj k hk he
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      change M-j = M-k at he
      omega
    unfold correction w
    rw [sum_image hinj,Int.cast_sum,sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    have he := (mem_filter.mp hj).2
    unfold τ
    rw [Nat.sub_sub_self he,pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) he]
    push_cast
    field_simp
  have hh : (∑ j ∈ hi, σ j * (2:ℤ)^j : ℤ) / (2:ℝ)^M = K := by
    unfold K
    rw [Int.cast_sum,sum_div,Int.cast_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have he := le_of_not_ge (mem_filter.mp hj).2
    push_cast
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) he]
    ring
  rw [hb,← sum_filter_add_sum_filter_not s (fun j ↦ j ≤ M),Int.cast_add,
    add_div,hl,hh,add_comm]

private theorem reverse_count {s w : Finset ℕ} {L r P : ℕ}
    (hL : 12*(P+4) ≤ L) (hw : ∀ v ∈ w, v ≤ r+L ∧ r+L-v ∈ s) :
    (w ∩ Ioc (L/3) (2*(L/3)+P+1)).card ≤ (s ∩ Ico (r+L/4) (r+3*L/4)).card := by
  refine card_le_card_of_injOn (fun v ↦ r+L-v) ?_ ?_
  · intro v hv
    obtain ⟨hv,hi⟩ := mem_inter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    exact mem_inter.mpr ⟨(hw v hv).2,mem_Ico.mpr (by dsimp; omega)⟩
  · intro v hv j hj he
    have := (hw v (mem_inter.mp hv).1).1
    have := (hw j (mem_inter.mp hj).1).1
    change r+L-v = r+L-j at he
    omega

private theorem absorb_integer {u : ℤ} (K : ℤ) (t : ℕ) {q : ℕ} (hq : 0 < q)
    (hu : ¬ q ∣ u.natAbs) :
    ∃ z : ℤ, ¬ q ∣ z.natAbs ∧ (z:ℝ)/(2^t*q) = (u:ℝ)/(2^t*q) + K := by
  refine ⟨u + q * ((2:ℤ)^t*K),?_,?_⟩
  · intro hz
    exact hu (Int.natCast_dvd.mp ((dvd_add_left (dvd_mul_right (q:ℤ) _)).mp
      (Int.natCast_dvd.mpr hz)))
  · push_cast
    field_simp

theorem blockDen_pos {r L : ℕ} (hL : 0 < L) : 0 < blockDen r L := by
  have hp : 1 < (2:ℕ)^L := one_lt_pow₀ (by decide) hL.ne'
  exact Nat.mul_pos (by positivity) (by omega)

/-- Scaling the signed difference by a power of two costs at most a constant
times 2^(-L), uniformly in the preperiod and both rounded numerators. -/
private theorem rounding_bound {r L J d : ℕ} {a k : ℤ} {x : ℝ}
    (hL : 0 < L) (hd : 2 + |rokickiConstant - x| ≤ (2:ℝ)^d) (hj : J+d ≤ L)
    (ha : |rokickiConstant - a/(blockDen r L:ℝ)| ≤ 1/(blockDen r L:ℝ))
    (hk : |x - k/(blockDen r L:ℝ)| ≤ 1/(blockDen r L:ℝ)) :
    |rokickiConstant - (x + ((a-k:ℤ):ℝ)/2^(r+L))| ≤ 1/2^J := by
  let D : ℝ := blockDen r L
  have hD : 0 < D := Nat.cast_pos.mpr (blockDen_pos hL)
  have hr : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hM : (2:ℝ)^(r+L) = D + 2^r := by
    unfold D blockDen
    rw [Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))),Nat.cast_pow,
      Nat.cast_pow,pow_add]
    norm_num
    ring
  have scale (y : ℝ) (b : ℤ) (h : |y - b/D| ≤ 1/D) : |D*y - b| ≤ 1 := by
    rw [show D*y - b = (y-b/D)*D by field_simp,abs_mul,abs_of_pos hD]
    exact (le_div_iff₀ hD).mp h
  have he : (2:ℝ)^(r+L) * (rokickiConstant - (x + ((a-k:ℤ):ℝ)/2^(r+L))) =
      (D*rokickiConstant-a) - (D*x-k) + 2^r*(rokickiConstant-x) := by
    push_cast
    rw [mul_sub,mul_add,mul_div_cancel₀ _ (by positivity),hM]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(r+L) by positivity)
  nth_rw 1 [← abs_of_pos (by positivity : 0 < (2:ℝ)^(r+L))]
  rw [← abs_mul,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^r)]
  calc
    _ ≤ (1+1) + 2^r*|rokickiConstant-x| :=
      add_le_add_left ((abs_sub _ _).trans (add_le_add (scale _ a ha) (scale _ k hk))) _
    _ ≤ (2:ℝ)^r * (2+|rokickiConstant-x|) := by linarith only [hr]
    _ ≤ (2:ℝ)^r * 2^d := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by
      rw [← pow_add,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem numeratorLaw_of_period (h : signedLaw) {u : ℤ} {t q P : ℕ} (hq : 0 < q)
    (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q]) (hu : ¬ q ∣ u.natAbs) :
    numeratorLaw (u / ((2:ℝ)^t*q)) := by
  let x := u / ((2:ℝ)^t*q)
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨d,hd⟩ := (hg.eventually_ge_atTop (2+|rokickiConstant-x|)).exists
  obtain ⟨c,hc,hs⟩ := h 1 zero_lt_one
  let R := (P:ℝ)^((2:ℝ)+1)
  have hR : 0 < R := by unfold R; positivity
  have ht : Tendsto (fun L : ℕ ↦ L/3) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (3*n)] with L hL
    omega
  have hl : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c/(4*R),by positivity,?_⟩
  filter_upwards [ht.eventually (hs 1 zero_lt_one.le),ht.eventually (hl.eventually_ge_atTop P),
    ht.eventually_ge_atTop t,eventually_ge_atTop (12*(P+d+4))] with L hn h₁ h₂ hL
  intro r a k
  dsimp only
  intro ha hk s σ hσ hb
  obtain ⟨K,w,τ,hτ,hb',hw⟩ := reverse_terms hσ hb (r+L)
  obtain ⟨z,hz,hz'⟩ := absorb_integer K t hq hu
  have he : |rokickiConstant - ((z:ℝ)/(2^t*q) + correction w τ)| ≤ 1/2^(2*(L/3)+P+1) := by
    rw [hz',add_assoc,← hb']
    exact rounding_bound (by omega) hd (by omega) ha hk
  have hv : c * ((L/3:ℕ):ℝ) ≤ R * (w ∩ Ioc (L/3) (2*(L/3)+P+1)).card :=
    hn P hp (by simpa using h₁) z t q h₂ hq hm hz w τ hτ he
  have hcount := reverse_count (P := P) (by omega) hw
  have hlen : (L:ℝ) ≤ 4 * ((L/3:ℕ):ℝ) := by exact_mod_cast (show L ≤ 4*(L/3) by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hlen hc.le,hv,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) hR.le]

private theorem floor_grid (y : ℝ) {D : ℕ} (hD : 0 < D) :
    |y - ⌊(D:ℝ)*y⌋/(D:ℝ)| ≤ 1/(D:ℝ) := by
  have h : (0:ℝ) < D := by positivity
  rw [le_div_iff₀ h]
  suffices |(y - ⌊(D:ℝ)*y⌋/(D:ℝ))*D| ≤ 1 by simpa only [abs_mul,abs_of_pos h] using this
  rw [sub_mul,div_mul_cancel₀ _ h.ne',mul_comm]
  exact abs_le.mpr ⟨by linarith only [Int.floor_le ((D:ℝ)*y)],
    by linarith only [Int.lt_floor_add_one ((D:ℝ)*y)]⟩

theorem fixedNumeratorLaw_of_signed (h : signedLaw) : fixedNumeratorLaw := by
  intro u t q hq h₂ hu b x
  obtain ⟨hp,hm⟩ := rootGrid_order_period hq h₂
  have hx : numeratorLaw x := by
    unfold x b
    push_cast
    exact numeratorLaw_of_period h hq hp hm hu
  refine ⟨hx,?_⟩
  obtain ⟨c,hc,hs⟩ := hx
  refine ⟨c,hc,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with L hl hL
  intro r D
  have hD : 0 < D := blockDen_pos hL
  have hD' : (0:ℝ) < D := by positivity
  refine ⟨hl r _ _ (floor_grid _ hD) (floor_grid _ hD),?_⟩
  intro hdiv a ha
  apply hl r
  · refine ha.trans (one_div_le_one_div_of_le hD' ?_)
    exact le_self_pow₀ (by exact_mod_cast hD : 1 ≤ (D:ℝ)) (by decide)
  · have hb : 0 < b := by unfold b; positivity
    have he : (D:ℝ) = (D/b:ℕ) * (b:ℝ) := by exact_mod_cast (Nat.div_mul_cancel hdiv).symm
    change |(u:ℝ)/b - ((u * (D/b:ℕ):ℤ):ℝ)/D| ≤ 1/(D:ℝ)
    have he' : ((u * (D/b:ℕ):ℤ):ℝ)/(D:ℝ) = u/(b:ℝ) := by
      rw [div_eq_div_iff hD'.ne' (by positivity : (b:ℝ) ≠ 0),he,Int.cast_mul,Int.cast_natCast,
        mul_assoc]
    rw [he',sub_self,abs_zero]
    positivity

/-- Ordinary unsigned support, with a common negative sign for a negative integer. -/
theorem manyTerms.bit_count {c : ℝ} {r L : ℕ} {B : ℤ} (h : manyTerms c r L B) :
    c*L ≤ (B.natAbs.bitIndices.toFinset ∩ Ico (r+L/4) (r+3*L/4)).card := by
  have he : ∑ j ∈ B.natAbs.bitIndices.toFinset, (2:ℤ)^j = (B.natAbs:ℤ) := by
    exact_mod_cast sum_toFinset_bitIndices_two_pow B.natAbs
  rw [Int.natCast_natAbs] at he
  rcases le_total 0 B with hb | hb
  · apply h _ (fun _ ↦ 1) (by simp)
    simp only [one_mul,he,abs_of_nonneg hb]
  · apply h _ (fun _ ↦ -1) (by simp)
    rw [← mul_sum,he,abs_of_nonpos hb]
    ring

theorem binaryNumeratorLaw_of_fixed (h : fixedNumeratorLaw) : binaryNumeratorLaw := by
  intro u t q hq h₂ hu
  obtain ⟨c,hc,hs⟩ := (h u t q hq h₂ hu).2
  refine ⟨c,hc,?_⟩
  filter_upwards [hs] with L hl
  intro r
  simpa using (hl r).1.bit_count

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.numeratorLaw_of_period
#print axioms RokickiConstant.MarkedMoments.Lag.Template.fixedNumeratorLaw_of_signed
#print axioms RokickiConstant.MarkedMoments.Lag.Template.binaryNumeratorLaw_of_fixed
