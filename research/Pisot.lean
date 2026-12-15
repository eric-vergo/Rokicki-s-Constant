/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotFinite
import research.PisotRuns

/-! # Field membership for prescribed finite weights in Pisot bases -/

namespace RokickiConstant.Pisot

variable {α : Type} [Fintype α] {K : Type*} [Field K] [NumberField K]
  {ι : K →+* ℝ} {β : K}

private theorem remainders {b : ℝ} (hb : 1 < b) (s : ℕ → α) (w : α → ℝ) :
    let t (n : ℕ) := ∑' i : ℕ, w (s (n+i)) / b^(i+1)
    (∃ C : ℝ, ∀ n, ‖t n‖ ≤ C) ∧ ∀ n, t (n+1) = b * t n - w (s n) := by
  intro t
  have hb₀ : 0 < b := by linarith
  obtain ⟨B,hB⟩ := (Set.finite_range fun a ↦ |w a|).bddAbove
  let f (n i : ℕ) := w (s (n+i)) / b^(i+1)
  let g (i : ℕ) := B / b * (b⁻¹)^i
  have hg : Summable g :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)).mul_left _
  have h (n i : ℕ) : ‖f n i‖ ≤ g i := by
    have h₁ : |w (s (n+i))| ≤ B := hB (Set.mem_range_self _)
    unfold f g
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < b^(i+1)),
      pow_succ',inv_pow, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have hf (n) : Summable (f n) := Summable.of_norm_bounded hg (h n)
  refine ⟨⟨∑' i, g i,fun n ↦ ?_⟩,fun n ↦ ?_⟩
  · exact (norm_tsum_le_tsum_norm (hf n).norm).trans ((hf n).norm.tsum_le_tsum (h n) hg)
  · change (∑' i, f (n+1) i) = b * (∑' i, f n i) - _
    rw [(hf n).tsum_eq_zero_add,mul_add,← tsum_mul_left]
    have h₀ : b * f n 0 = w (s n) := by simp [f]; field_simp
    rw [h₀,add_sub_cancel_left]
    apply tsum_congr
    intro i
    unfold f
    rw [show n+1+i = n+(i+1) by omega, pow_succ b (i+1)]
    field_simp

theorem runLaw_proof (hb : contracts ι β) : runLaw ι β := by
  intro α _ s hs w
  let t (n : ℕ) := ∑' i : ℕ, ι (w (s (n+i))) / (ι β)^(i+1)
  obtain ⟨hr,ht⟩ := remainders hb.2.1 s (fun a ↦ ι (w a))
  constructor
  · rintro ⟨x,hx⟩
    let T : ℕ → K := Nat.rec x (fun n a ↦ β * a - w (s n))
    have hT (n : ℕ) : T (n+1) = β * T n - w (s n) := rfl
    have he (n : ℕ) : t n = ι (T n) := by
      induction n with
      | zero => simpa [t,T] using hx
      | succ n ih =>
        rw [hT,map_sub,map_mul,← ih]
        exact ht n
    have hfin := finite_range hb w s T hT (by simp_rw [← he]; exact hr)
    have hft : (Set.range t).Finite := by
      rw [show t = ι ∘ T from funext he,Set.range_comp]
      exact hfin.image _
    intro u v
    exact ι.injective (constant_of_finite hb.2.1 s hs (fun a ↦ ι (w a)) t ht hft u v)
  · intro hw
    refine ⟨w (s 0) / (β-1), ?_⟩
    have he : t 1 = t 0 := tsum_congr fun i ↦ by rw [hw (s (1+i)) (s (0+i))]
    have h := ht 0
    change t 1 = ι β * t 0 - ι (w (s 0)) at h
    rw [map_div₀,map_sub,map_one,eq_div_iff (sub_ne_zero.mpr hb.2.1.ne')]
    suffices t 0 * (ι β - 1) = ι (w (s 0)) by simpa [t] using this
    linarith

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.runLaw_proof
