/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPair

/-! # Two finite packets with common signature six and disjoint terminal enclosures -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit GapTailWitness

private theorem window_packet (n L p d a : ℕ)
    (hp : p.Prime ∧ (p+d).Prime ∧ Nat.count Nat.Prime p = n ∧
      Nat.count Nat.Prime (p+d) = n+L ∧ (primeWindow p d).1 = L ∧
      (primeWindow p d).2 + (p+d) = a + 2^L*p) : blockNumerator n L = a := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
  have h := primeWindow_spec p d
  rw [h₅,h₃,h₄] at h
  have hm := blockNumerator_add_gapTail n L
  have hn : Nat.nth Nat.Prime n = p := h₃ ▸ Nat.nth_count h₁
  have hn' : Nat.nth Nat.Prime (n+L) = p+d := by rw [← h₄, Nat.nth_count h₂]
  rw [gapTail_eq, gapTail_eq, hn, hn'] at hm
  have hu : ((primeWindow p d).2 : ℝ) + (↑(p+d : ℕ)) = a + 2^L * (p : ℝ) := by
    exact_mod_cast h₆
  exact_mod_cast (show (blockNumerator n L : ℝ) = a by linarith)

set_option maxRecDepth 4096 in
theorem pair_41 : pairWitness 41 11 13 4 17 := by
  have h₁ := window_packet 11 4 37 16 54 (by decide +kernel)
  have h₂ := window_packet 13 4 43 18 70 (by decide +kernel)
  have h₃ := window_packet 15 17 53 84 620422 (by decide +kernel)
  have h₄ := window_packet 17 17 61 88 646694 (by decide +kernel)
  unfold pairWitness signature futureUpper
  rw [h₁,h₂,show 11+4 = 15 by decide,show 13+4 = 17 by decide,h₃,h₄]
  decide +kernel

end RokickiConstant.GapCarry
