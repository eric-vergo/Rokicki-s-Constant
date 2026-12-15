/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridOrbit

/-! # Only dyadic rationals occur as differences -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

lemma rational_step {u : ℝ} {r : ℚ} (hr : u = r)
    {l : ℕ} {z : ℤ} (h : |2^l*u-z| < 1/(r.den:ℝ)) :
    (2:ℝ)^l*u = z := by
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hn : u*r.den = r.num := by
    rw [hr]
    exact (eq_div_iff hb.ne').mp (Rat.cast_def r)
  let w : ℤ := 2^l*r.num-z*r.den
  have hw : (w:ℝ) = (2^l*u-z)*r.den := by
    unfold w
    push_cast
    rw [sub_mul,mul_assoc,hn]
  rw [lt_div_iff₀ hb,← abs_of_pos hb,← abs_mul,← hw] at h
  have hz : w = 0 := by
    by_contra hne
    exact h.not_ge (by exact_mod_cast Int.one_le_abs hne)
  rw [hz,Int.cast_zero] at hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hw.symm).resolve_right hb.ne')

theorem rationalGridLaw_proof : rationalGridLaw := by
  intro hg a ha x z u v hx hz r hr
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨l,_,i,j,hi,hj⟩ := gridOrbitLaw_proof hg a ha x z u v hx hz (1/r.den/2)
    (by positivity) 0
  refine ⟨l,i-j,rational_step hr ?_⟩
  rw [Int.cast_sub, show 2^l*(u-v)-((i:ℝ)-j) =
    (2^l*(u-primeSeries)-i)-(2^l*(v-primeSeries)-j) by ring]
  exact (abs_sub ..).trans_lt (by linarith)

theorem prime_realizes (a : ℕ → ℕ) : realizes a primes primeSeries := by
  refine ⟨primes_mono,summable_primeSeries.hasSum,
    Eventually.of_forall fun _ ↦ Nat.ModEq.refl _,1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with i hi
  simpa using log_nonneg (by exact_mod_cast hi : (1:ℝ) ≤ i)

theorem rational_correction (hg : fixedClusters) {a x : ℕ → ℕ} {u : ℝ}
    (ha : aligned a) (hx : realizes a x u) (r : ℚ) (hr : u-primeSeries = r) :
    dyadic (u-primeSeries) :=
  rationalGridLaw_proof hg a ha x primes u primeSeries hx (prime_realizes a) r hr

end MovingMod

end RokickiConstant.GapModel
