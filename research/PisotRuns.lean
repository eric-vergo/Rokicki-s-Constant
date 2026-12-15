/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotTargets

/-! # Finite real remainders and runs of a minimizing letter -/

namespace RokickiConstant.Pisot

variable {α : Type} [Fintype α]

theorem constant_of_finite {b : ℝ} (hb : 1 < b) (s : ℕ → α)
    (hs : ∀ a L, ∃ n, ∀ i < L, s (n+i) = a) (w : α → ℝ) (t : ℕ → ℝ)
    (ht : ∀ n, t (n+1) = b * t n - w (s n))
    (hf : (Set.range t).Finite) : ∀ u v, w u = w v := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ w ⟨s 0,Finset.mem_univ _⟩
  let F := hf.toFinset
  have hF (n : ℕ) : t n ∈ F := hf.mem_toFinset.mpr (Set.mem_range_self _)
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image F id ⟨_,hF 0⟩
  obtain ⟨m,rfl⟩ := hf.mem_toFinset.mp hy
  have hlow (n : ℕ) : t m ≤ t n := hmin _ (hF n)
  have he : b * t m - w a = t m := by
    have hl : t m ≤ b * t m - w a := by
      linarith [ht m, hlow (m+1), ha (s m) (Finset.mem_univ _)]
    by_contra hn
    have hlt := lt_of_le_of_ne hl (Ne.symm hn)
    obtain ⟨n,hr⟩ := hs a F.card
    let f (i : Fin (F.card+1)) : ↥F := ⟨t (n+i.val),hF _⟩
    have hm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      change t (n+i.val) < t (n+i.val+1)
      rw [ht,hr i.val i.isLt]
      nlinarith [hlow (n+i.val)]
    have := Fintype.card_le_of_injective f hm.injective
    simp at this
  have hnext (k : ℕ) (h : t k = t m) :
      t (k+1) = t m ∧ w (s k) = w a := by
    have hk := ht k
    rw [h] at hk
    constructor <;> linarith [hk, hlow (k+1), ha (s k) (Finset.mem_univ _)]
  have heq (k : ℕ) : t (m+k) = t m := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hnext _ ih).1
  have hall (u : α) : w u = w a := by
    obtain ⟨n,hn⟩ := hs u (m+1)
    rw [← hn m (by omega), Nat.add_comm n m]
    exact (hnext _ (heq n)).2
  exact fun u v ↦ (hall u).trans (hall v).symm

end RokickiConstant.Pisot
