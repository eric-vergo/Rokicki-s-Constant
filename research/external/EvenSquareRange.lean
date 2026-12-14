/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCollisions

/-! # The range of class-three probabilities across even-power populations -/

open Finset
namespace RokickiConstant.EvenSquares

private theorem select_primes (A : ℕ → Prop) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ i, (e i).Prime ∧ 2 < e i ∧ (e i % 4 = 3 ↔ A i) := by
  have H (i n : ℕ) : ∃ p, n < p ∧ p.Prime ∧ 2 < p ∧ (p % 4 = 3 ↔ A i) := by
    by_cases h : A i
    · obtain ⟨p, hp, hq, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (n + 2)
        (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4)
      exact ⟨p, by omega, hq, by omega, iff_of_true hm h⟩
    · obtain ⟨p, hp, hq, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (n + 2)
        (by decide : 4 ≠ 0) (by decide : Nat.Coprime 1 4)
      have he : p % 4 = 1 := hm
      exact ⟨p, by omega, hq, by omega, iff_of_false (by omega) h⟩
  choose f hf using H
  let e : ℕ → ℕ := Nat.rec (f 0 0) (fun i x ↦ f (i + 1) x)
  refine ⟨e, strictMono_nat_of_lt_succ (fun i ↦ (hf (i + 1) (e i)).1), ?_⟩
  rintro (_ | i)
  · exact (hf 0 0).2
  · exact (hf (i + 1) (e i)).2

/-- Prescribe a finite initial word by keeping its selected primes and making the radix
divisible by four and by all the intervening odd primes. -/
theorem prescribe (A : ℕ → Prop) (N : ℕ) :
    ∃ b : ℕ, 4 ∣ b ∧ 2 ≤ b ∧ ∀ i < N, (Nat.nth (fresh b) i % 4 = 3 ↔ A i) := by
  classical
  obtain ⟨e, he, hp⟩ := select_primes A
  let S := (range (e N)).filter (fun q ↦ q.Prime ∧ q ≠ 2 ∧ q ∉ Set.range e)
  let b := 4 * ∏ q ∈ S, q
  have hb : 4 ∣ b := dvd_mul_right _ _
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq ↦ (mem_filter.mp hq).2.1.pos
  have hkeep (i : ℕ) : fresh b (e i) := by
    obtain ⟨hq, h2, _⟩ := hp i
    rw [fresh_of_four_dvd hb]
    refine ⟨hq, by omega, ?_⟩
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · have := hq.dvd_of_dvd_pow (show e i ∣ 2 ^ 2 from h)
      exact Nat.not_dvd_of_pos_of_lt (by decide) h2 this
    obtain ⟨r, hr, hdr⟩ := (hq.prime.dvd_finsetProd_iff id).mp h
    obtain ⟨_, hrp, _, he'⟩ := mem_filter.mp hr
    exact he' ⟨i, (Nat.prime_dvd_prime_iff_eq hq hrp).mp hdr⟩
  refine ⟨b, hb, by unfold b; omega, ?_⟩
  intro i hi
  have hs : (range (e i)).filter (fresh b) = (range i).image e := by
    ext r
    rw [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hr, hf⟩
      rw [fresh_of_four_dvd hb] at hf
      obtain ⟨hrp, hr2, hrd⟩ := hf
      have hr' : r ∈ Set.range e := by
        by_contra hn
        have hmem : r ∈ S := mem_filter.mpr ⟨mem_range.mpr (hr.trans (he hi)), hrp, hr2, hn⟩
        exact hrd (dvd_mul_of_dvd_right (dvd_prod_of_mem id hmem) _)
      obtain ⟨j, rfl⟩ := hr'
      exact ⟨j, mem_range.mpr (he.lt_iff_lt.mp hr), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨he (mem_range.mp hj), hkeep j⟩
  have hc : Nat.count (fresh b) (e i) = i := by
    rw [Nat.count_eq_card_filter_range, hs, card_image_of_injective _ he.injective, card_range]
  have ht := Nat.nth_count (hkeep i)
  rw [hc] at ht
  rw [ht]
  exact (hp i).2.2

private noncomputable def remnant (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 => 2 * remnant z n - if 1 / 2 ≤ remnant z n then 1 else 0

private theorem remnant_mem {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    remnant z n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [remnant]
    split <;> constructor <;> linarith [ih.1, ih.2]

/-- Every open subinterval of the unit interval contains a probability realized by
a separate eligible-prime population with radix divisible by four. -/
theorem dense_probabilities (x y : ℝ) (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) :
    ∃ b : ℕ, 4 ∣ b ∧ 2 ≤ b ∧ x < classMass b ∧ classMass b < y := by
  let z := (x + y) / 2
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := by unfold z; constructor <;> linarith
  obtain ⟨N, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (y - x) / 2)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨b, hb, hb2, hbit⟩ := prescribe (fun n ↦ 1 / 2 ≤ remnant z n) N
  have H (n : ℕ) (hle : n ≤ N) :
      binaryTail (bit b) n - remnant z n = 2 ^ n * (classMass b - z) := by
    induction n with
    | zero => rw [← classMass_eq, remnant, pow_zero, one_mul]
    | succ n ih =>
      have hm : (bit b n : ℝ) = if 1 / 2 ≤ remnant z n then 1 else 0 := by
        by_cases e : 1 / 2 ≤ remnant z n <;> simp [bit, hbit n hle, e]
      rw [binaryTail_succ (bit_le b), remnant, hm, pow_succ, mul_right_comm, ← ih (by omega)]
      ring
  have he : classMass b - z =
      (binaryTail (bit b) N - remnant z N) * (2 : ℝ)⁻¹ ^ N := by
    rw [H N le_rfl, inv_pow]; field_simp
  have hT := binaryTail_mem_Icc (bit_le b) N
  have hR := remnant_mem hz N
  have hp : 0 < (2 : ℝ)⁻¹ ^ N := by positivity
  have hu := mul_le_mul_of_nonneg_right (by linarith [hT.2, hR.1] :
    binaryTail (bit b) N - remnant z N ≤ 1) hp.le
  have hl := mul_le_mul_of_nonneg_right (by linarith [hT.1, hR.2] :
    -1 ≤ binaryTail (bit b) N - remnant z N) hp.le
  rw [← he] at hu hl
  refine ⟨b, hb, hb2, ?_, ?_⟩ <;> unfold z at hu hl <;> linarith

/-- The global range, irrationality and finite equality criterion. -/
theorem globalLaw_proof : globalLaw :=
  ⟨fun _ hb _ ↦ biasLaw_proof hb, dense_probabilities,
    fun _ _ hb _ hc _ ↦ collision_iff hb hc⟩

end RokickiConstant.EvenSquares
