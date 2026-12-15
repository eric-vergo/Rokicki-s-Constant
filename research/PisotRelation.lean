/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotRelationTargets

/-! # Field-linear relations from the weight classification -/

open Finset
namespace RokickiConstant.Pisot

private theorem geom {b : ℝ} (hb : 1 < b) :
    HasSum (fun n : ℕ ↦ 1 / b^(n+1)) (1 / (b-1)) := by
  have hb₀ : 0 < b := by linarith
  have h := (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)).mul_left b⁻¹
  have hf : (fun n : ℕ ↦ 1 / b^(n+1)) = fun i ↦ b⁻¹ * (b⁻¹)^i := by
    funext n
    rw [pow_succ',one_div,mul_inv,inv_pow]
  rw [hf,show 1 / (b-1) = b⁻¹ * (1 - b⁻¹)⁻¹ by field_simp]
  exact h

private theorem expand {K : Type*} [Field K] (ι : K →+* ℝ) {b : ℝ}
    (hb : 1 < b) (q : ℕ) [NeZero q] (w : (ZMod q)ˣ → K) :
    ∑ u, ι (w u) * classValue b q u =
      ∑' n, ι (w (coprimePrimeUnit q n)) / b^(n+1) := by
  have hb₀ : 0 < b := by linarith
  have h (u : (ZMod q)ˣ) :
      Summable (fun n ↦ (if coprimePrimeUnit q n = u then (1 : ℝ) else 0) / b^(n+1)) := by
    apply Summable.of_norm_bounded (geom hb).summable
    intro n
    split
    · rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1 / b^(n+1))]
    · rw [zero_div,norm_zero]
      positivity
  simp only [classValue, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun u _ ↦ (h u).mul_left (ι (w u))]
  refine tsum_congr fun n ↦ ?_
  rw [sum_eq_single (coprimePrimeUnit q n) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp [div_eq_mul_inv]

theorem relationLaw_of_prime {K : Type*} [Field K] {ι : K →+* ℝ} {β : K}
    (hb : 1 < ι β) (hp : primeLaw ι β) : relationLaw ι β := by
  intro q _ a w
  rw [expand ι hb]
  have hc (t : K) : ∑' n : ℕ, ι t / (ι β)^(n+1) = ι (t / (β-1)) := by
    simpa [div_eq_mul_inv] using ((geom hb).mul_left (ι t)).tsum_eq
  constructor
  · intro he
    have hw := (hp q w).mp ⟨-a,by rw [map_neg]; linarith⟩
    refine ⟨w 1,fun u ↦ hw u 1,?_⟩
    let t := w 1
    have hs : w = fun _ ↦ t := funext fun u ↦ hw u 1
    change a = -t / (β-1)
    rw [hs,hc] at he
    apply ι.injective
    rw [neg_div,map_neg]
    linarith
  · rintro ⟨t,hw,rfl⟩
    rw [show w = fun _ ↦ t from funext hw,hc,neg_div,map_neg,neg_add_cancel]

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.relationLaw_of_prime
