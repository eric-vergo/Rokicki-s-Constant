/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCoordinateTargets

/-! # Preserving any finite family of coordinates in a rational model -/

open Filter Finset
namespace RokickiConstant.GapModel

theorem bit_le_one (x : ℕ → ℕ) (j k : ℕ) : bit x j k ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)

theorem bit_eq {x : ℕ → ℕ} {j k : ℕ}
    (h : x (k+1) ≡ primes (k+1) [MOD 2^(j+1)]) : bit x j k = primeBit j k := by
  unfold bit primeBit
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, h, pow_succ, Nat.mod_mul_right_div_self]
  rfl

theorem agrees_bit {x : ℕ → ℕ} (hx : agrees x) (j : ℕ) :
    ∀ᶠ k in atTop, bit x j k = primeBit j k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx (j+1))
  exact eventually_atTop.mpr ⟨N, fun k hk ↦ bit_eq (hN (k+1) (by omega))⟩

def bitPrefix (d : ℕ → ℕ) (N : ℕ) : ℕ := ∑ k ∈ range N, d k * 2^(N-1-k)

theorem coordinate_diff {x y : ℕ → ℕ} {j N : ℕ}
    (h : ∀ k ≥ N, bit x j k = bit y j k) :
    2^N * coordinate x j - 2^N * coordinate y j =
      (bitPrefix (bit x j) N : ℝ) - bitPrefix (bit y j) N := by
  have ht : binaryTail (bit x j) N = binaryTail (bit y j) N :=
    tsum_congr fun k ↦ by rw [h _ (by omega)]
  rw [coordinate, coordinate, two_pow_mul_tsum_eq (bit_le_one x j),
    two_pow_mul_tsum_eq (bit_le_one y j), ht, add_sub_add_right_eq_sub]
  rfl

theorem coordinate_shift {x : ℕ → ℕ} (hx : agrees x) (j : ℕ) :
    ∃ (z : ℤ) (d : ℕ), coordinate x j = Real.primeBitCoordinate j + (z : ℝ) / 2^d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (agrees_bit hx j)
  have he := coordinate_diff (y := primes) (x := x) (j := j) (N := N) hN
  refine ⟨(bitPrefix (bit x j) N : ℤ) - bitPrefix (bit primes j) N, N, ?_⟩
  change coordinate x j = coordinate primes j + _
  push_cast
  field_simp
  linarith

theorem coordinateLaw_proof : coordinateLaw := by
  intro K N h hh
  obtain ⟨q, x, hx, _⟩ := rationalReadingLaw_proof (2^K) (N+1) h (by positivity) hh
  have ⟨_, hp, hm, _, he, _⟩ := hx
  refine ⟨q, x, hx, (hp 0 (by omega)).trans Nat.nth_prime_zero_eq_two,
    fun j hj ↦ ?_, coordinate_shift fun k ↦ he (2^k) (by positivity)⟩
  refine tsum_congr fun n ↦ ?_
  have ha := bit_eq (x := x) (k := n) (j := j)
    ((hm (n+1)).of_dvd (pow_dvd_pow 2 (by omega)))
  rw [ha]

end RokickiConstant.GapModel
