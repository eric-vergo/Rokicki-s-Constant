/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeExcursionTargets
import research.PrimeWindow
import research.PrimeProbe

/-! # A large centered segment by Cauchy–Schwarz -/

open Finset
namespace RokickiConstant.MarkedMoments

theorem testPrimes_card (H : ℕ) : #(testPrimes H) ≤ H := by
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)

theorem testPrimes_mass (H : ℕ) :
    (#(testPrimes H) : ℝ) ≤ 2 * H * primeMass H := by
  unfold primeMass
  rw [mul_sum]
  calc
    _ = ∑ _q ∈ testPrimes H, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hi,hp⟩ := mem_filter.mp hq
      have hp' : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
      have hq' : (q : ℝ) ≤ 2 * H := by exact_mod_cast (mem_Ioc.mp hi).2
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by linarith : 0 < (q : ℝ) - 1)]
      linarith

private theorem probe_total {X H : ℕ} (hh : 2 ≤ H) (hs : 4 * H^3 ≤ X)
    (ha : 0 < primeMass H) :
    ∑ x ∈ range (2*X), (Complex.I^x * primeProbe H x).im ^ 2 ≤
      8 * X * H * primeMass H := by
  refine le_trans (sum_le_sum (fun x _ ↦ ?_)) ((primeProbeLaw_proof (2*X) H hh).trans ?_)
  · have he := Complex.abs_im_le_norm (Complex.I^x * primeProbe H x)
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul] at he
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  · have hk := mul_le_mul (Nat.cast_le.mpr (testPrimes_card H)) (testPrimes_mass H)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hx : 4 * (H : ℝ)^3 ≤ X := by exact_mod_cast hs
    change _ ≤ _ * _ * primeMass H
    push_cast
    calc
      _ ≤ 2 * (2 * (X : ℝ)) * H * primeMass H +
          8 * (H : ℝ)^2 * (H * (2 * H * primeMass H)) := by
        rw [sq (#(testPrimes H) : ℝ)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by positivity))
      _ = 4 * X * H * primeMass H + (4 * (H : ℝ)^3) * (4 * H * primeMass H) := by ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hx
          (show (0 : ℝ) ≤ 4 * H * primeMass H by positivity)]

private theorem excursion_algebra {H X A L V : ℝ} (hh : 0 < H) (hx : 0 < X)
    (hl : 0 < L) (ha : 1 / (4*L) ≤ A)
    (he : (H * X * A / (4 * L))^2 ≤ (2 * X * V) * (8 * X * H * A)) :
    H ≤ 1024 * L^3 * V := by
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ha
  have ht : H * A ≤ 256 * L^2 * V := by
    apply le_of_mul_le_mul_left _ (show 0 < H * X^2 * A by positivity)
    rw [div_pow, div_le_iff₀ (by positivity)] at he
    linarith only [he]
  rw [div_le_iff₀ (by positivity)] at ha
  linarith only [mul_le_mul_of_nonneg_left ha hh.le, mul_le_mul_of_nonneg_left ht hl.le]

theorem finiteExcursionLaw_proof : finiteExcursionLaw := by
  intro X H L m hx hh hs hl ha hm
  have hH : H ≤ X := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) H]
  have hp : 0 < primeMass H := lt_of_lt_of_le (by positivity) ha
  have hh' : (0 : ℝ) < H := by positivity
  have hx' : (0 : ℝ) < X := by positivity
  let f := fun x ↦ primeSegment X (2 * X) H x m
  let g := fun x ↦ (Complex.I^x * primeProbe H x).im
  obtain ⟨x,hx₁,hmax⟩ := exists_max_image (range (2*X)) (fun x ↦ f x ^ 2)
    (nonempty_range_iff.mpr (by omega))
  refine ⟨x, mem_range.mp hx₁, excursion_algebra hh' hx' hl ha ?_⟩
  rw [← primeWindowLaw_proof X (2*X) H m hx hH] at hm
  refine (pow_le_pow_left₀ (by positivity) hm 2).trans
    ((sum_mul_sq_le_sq_mul_sq (range (2*X)) f g).trans ?_)
  refine mul_le_mul ?_ (probe_total hh hs hp) (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  refine (sum_le_sum hmax).trans_eq ?_
  simp [f]

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.finiteExcursionLaw_proof
