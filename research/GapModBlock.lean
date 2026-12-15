/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModOrder
import research.GapLiftCover

/-! # A local divisor and a short prime span force a small alphabet of words -/

open Finset Real
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

lemma quotient_window {x p q r k : ℕ} (hq : 0 < q) {a : ℝ}
    (hl : (p:ℝ)-a ≤ x) (hr : (x:ℝ) ≤ r+a)
    (hs : 8*((r:ℝ)-p+2*a+q) ≤ (q:ℝ)*k) :
    let b := ⌊((p:ℝ)-a)/q⌋₊
    b ≤ x/q ∧ x/q ≤ b+k/8 := by
  let b := ⌊((p:ℝ)-a)/q⌋₊
  have h₁ : (q:ℝ) > 0 := by positivity
  constructor
  · apply (Nat.le_div_iff_mul_le hq).mpr
    have hh := Nat.floor_mono ((div_le_div_of_nonneg_right hl h₁.le))
    have hh' := (Nat.cast_le (α := ℝ)).mpr hh
    have hu := hh'.trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ h₁] at hu
    exact_mod_cast hu
  have ht := (div_lt_iff₀ h₁).mp (Nat.lt_floor_add_one (((p:ℝ)-a)/q))
  have hv : (↑(x/q):ℝ)*q ≤ x := by exact_mod_cast Nat.div_mul_le_self x q
  have hx : 8*(x/q) ≤ 8*b+k := by
    have : 8*(↑(x/q):ℝ) ≤ 8*b+k := by
      apply le_of_mul_le_mul_right _ h₁
      unfold b
      linarith
    exact_mod_cast this
  change x/q ≤ b+k/8
  omega

theorem short_words {n k q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) {A : ℝ} (ha : 0 < A)
    (hs : 8*((primes (n+k):ℝ)-primes n+2*A*log (n+(k:ℝ))+q) ≤ (q:ℝ)*k) :
    ∃ W : Finset (Fin k → ℕ), (W.card:ℝ) ≤ (5/3:ℝ)^k ∧
      ∀ x, StrictMono x → (∀ i : Fin k, near A x (n+i) ∧ x (n+i) ≡ primes (n+i) [MOD q]) →
        (fun i : Fin k ↦ x (n+i)) ∈ W := by
  let b := ⌊((primes n:ℝ)-A*log (n+(k:ℝ)))/q⌋₊
  let f (v : Fin k → ℕ) (i : Fin k) := primes (n+i) % q + q*(v i+b)
  refine ⟨(ordered k).image f,(Nat.cast_le.mpr card_image_le).trans (ordered_bound k),?_⟩
  intro x hx hg
  have hh (i : Fin k) : b ≤ x (n+i)/q ∧ x (n+i)/q ≤ b+k/8 := by
    have hl : (primes n:ℝ) ≤ primes (n+i) := Nat.cast_le.mpr (primes_mono.monotone (by omega))
    have hu : (primes (n+i):ℝ) ≤ primes (n+k) := Nat.cast_le.mpr
      (primes_mono.monotone (by omega))
    have hd := mul_le_mul_of_nonneg_left (log_le_log
      (by positivity : (0:ℝ) < ((n+i.val:ℕ):ℝ))
      (show ((n+i.val:ℕ):ℝ) ≤ n+(k:ℝ) by exact_mod_cast (by omega : n+i.val ≤ n+k))) ha.le
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((hg i).1.trans hd)
    exact quotient_window (p := primes n) (r := primes (n+k)) (a := A*log (n+(k:ℝ)))
      hq (by linarith) (by linarith) (by linarith)
  refine mem_image.mpr ⟨fun i ↦ x (n+i)/q-b,mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr ?_,?_⟩,?_⟩
  · have := hh i; omega
  · intro i j hij
    exact Nat.sub_le_sub_right (Nat.div_le_div_right
      (hx.monotone (Nat.add_le_add_left hij n))) _
  · funext i
    dsimp only [f]
    rw [Nat.sub_add_cancel (hh i).1,← show x (n+i) % q = primes (n+i) % q from (hg i).2,
      Nat.mod_add_div]

end MovingMod

end RokickiConstant.GapModel
