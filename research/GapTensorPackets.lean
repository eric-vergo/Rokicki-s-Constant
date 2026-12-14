/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ErdosResidueTargets
import research.GapCarryTargets

/-! # Exact finite and eventual modular gap-packet data in a rational prime-like model -/

open Filter
namespace RokickiConstant.GapTensor
open ErdosResidueTargets GapCarry

/-- Apply the discounted-gap numerator recurrence to an arbitrary integer walk. -/
def packetFor (x : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => 2 * packetFor x n L + (x (n+L+1) - x (n+L))

/-- One rational completion matches every packet inside the prescribed prime prefix.
At each fixed modulus, all sufficiently late starts match for *every* packet length,
with a cutoff independent of length. -/
theorem exists_rational_packet_model (N : ℕ) {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) :
    ∃ (q : ℚ) (x : ℕ → ℕ), respects x 4 N h ∧ hasValue x q ∧
      (∀ n L, n+L < N → packetFor x n L = blockNumerator n L) ∧
      ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, ∀ L, packetFor x n L ≡ blockNumerator n L [MOD m] := by
  obtain ⟨q,x,hx,hq⟩ := exists_rational_translate (N := N) (by decide : 0 < 4) hh 0
  refine ⟨q,x,hx,by simpa using hq,?_,?_⟩
  · intro n L
    induction L with
    | zero => intro _; rfl
    | succ L ih =>
      intro hL
      rw [packetFor,blockNumerator,ih (by omega),hx.1.2.1 _ (by omega),hx.1.2.1 _ (by omega)]
  · intro m hm
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hx.2.2 m hm)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    intro L
    induction L with
    | zero => rfl
    | succ L ih =>
      apply (ih.mul_left 2).add
      exact Nat.ModEq.sub (hx.1.1.monotone (by omega))
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega))
        (hn₀ _ (by omega)) (hn₀ _ (by omega))

end RokickiConstant.GapTensor
