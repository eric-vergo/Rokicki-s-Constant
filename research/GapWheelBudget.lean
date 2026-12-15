/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWheelPosterior

/-! # Conditional finite wheel benchmarks at the empirical budget -/

open Filter Finset
namespace RokickiConstant.GapCarry

/-- For gaps 2(1+u), 2(1+v), the innovation is 6+4j+2b exactly when
2u+v=2j+b. Reversing u gives u=j-i and v=2i+b. -/
theorem geometricPair_convolution (x : ℝ) (j b : ℕ) (hb : b < 2) :
    geometricPair x (6+4*j+2*b) =
    ∑ i ∈ range (j+1), ((2/x)*(1-2/x)^(j-i))*((2/x)*(1-2/x)^(2*i+b)) := by
  let r := 1-2/x
  have ht (i) (hi : i ∈ range (j+1)) :
      ((2/x)*r^(j-i))*((2/x)*r^(2*i+b)) =
      (1-r)*r^(b+j)*(r^i-r^(i+1)) := by
    rw [show 2/x = 1-r by unfold r; ring,mul_mul_mul_comm,← pow_add,
      show j-i+(2*i+b) = b+j+i by have := mem_range.mp hi; omega, pow_add r (b+j), pow_succ]
    ring
  rw [sum_congr rfl ht,← mul_sum,sum_range_sub',geometric_pair_eval _ _ _ hb]
  change (1-r)*r^b*(r^j-r^(2*j+1)) = _
  rw [show 2*j+1=j+(j+1) by omega,pow_add r j, pow_add r b]
  ring

theorem posterior_model {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    {x : ℝ} (hx : 300*(wheelSize P:ℝ) ≤ x) :
    ∀ᶠ K : ℕ in atTop, ∀ π : ℕ → WheelState P → ℝ,
      (∀ b z, 0 ≤ π b z) → (∀ b, ∑ z, π b z = 1) →
      let m := modelLaw x K (fun b ↦ posteriorWeight hP (π b))
      (∀ k b, b < 2 → ∀ a, 0 ≤ m k b a) ∧
      (∑ k ∈ range K, ∑ b ∈ range 2, ∑ a, m k b a) = 1 ∧
      (∑ k ∈ range K, ∑ b ∈ range 2, ∑ a : Fin (wheelSize P),
        (m k b a)^2 / geometricPair x (modelValue (wheelSize P) k b a.val)) ≤ 5/4 := by
  have hw : 0 < wheelSize P := prod_pos fun p _ ↦ (hP _ p.property).1.pos
  filter_upwards [wheelModelLaw_proof _ hw x hx] with K hk π hp hm
  have hc (b) := posteriorLaw_proof P hP (π b) (hp b) (hm b)
  exact hk _ (fun b ↦ (hc b).1) (fun b ↦ (hc b).2.1) (fun b ↦ (hc b).2.2)

end RokickiConstant.GapCarry
