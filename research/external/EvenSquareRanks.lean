/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareFresh

/-! # Natural densities of the genuine first failures, for all even radices -/

open Filter Finset Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.EvenSquares

private def survives (b n P : ℕ) : Prop :=
  ∀ i < n, IsSquare (Nat.nth (fresh b) i : ZMod P)

private theorem survives_mono {b r t P : ℕ} (hrt : r ≤ t) (ht : survives b t P) :
    survives b r P := fun i hi ↦ ht i (hi.trans_le hrt)

private theorem tail_density {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (n : ℕ) :
    HasDensity (eligible b) (survives b n) ((1 / 2 : ℝ) ^ n) := by
  let S := (range n).image (Nat.nth (fresh b))
  have hS : S.card = n := (card_image_of_injective _ (Nat.nth_injective
    (fresh_infinite hb))).trans (card_range n)
  have ht : ∀ q ∈ S, fresh b q := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact Nat.nth_mem_of_infinite (fresh_infinite hb) i
  have H := fresh_density hb hev S ht
  rw [hS] at H
  exact density_transfer H fun _ _ ↦ by simp [S, survives]

private theorem least_rank_iff {b P n : ℕ} (hb : 2 ≤ b) (hev : Even b) (h : eligible b P) :
    survives b n P ∧ ¬ survives b (n + 1) P ↔
      leastKthPowerNonresidue 2 P = Nat.nth (fresh b) n := by
  classical
  let t := Nat.count (fresh b) (leastKthPowerNonresidue 2 P)
  have he : Nat.nth (fresh b) t = leastKthPowerNonresidue 2 P := Nat.nth_count
    (least_fresh hb hev h)
  have hs (m : ℕ) : survives b m P ↔ m ≤ t := by
    constructor
    · intro hpre
      by_contra! hlt
      have ht := hpre t hlt
      rw [he] at ht
      exact least_nonsquare hb hev h ht
    · intro hle i hi
      exact before_least hb hev h (Nat.nth_lt_of_lt_count (hi.trans_le hle))
  rw [hs, hs, ← he, (Nat.nth_injective (fresh_infinite hb)).eq_iff]
  omega

/-- The mass of the nth surviving test is geometric, starting at one half for n = 0. -/
theorem least_rank_density {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (n : ℕ) :
    HasDensity (eligible b) (fun P ↦ leastKthPowerNonresidue 2 P = Nat.nth (fresh b) n)
      ((1 / 2 : ℝ) ^ (n + 1)) := by
  have H := density_diff (eligible b) (fun _ ↦ survives_mono (Nat.le_succ n))
    (tail_density hb hev n) (tail_density hb hev (n + 1))
  rw [show (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) by
    rw [pow_succ]; ring] at H
  exact density_transfer H fun _ h ↦ least_rank_iff hb hev h

/-- On the actual eligible primes the class-three probability is the binary series
obtained by retaining only the fresh tests. -/
theorem class_density {b : ℕ} (hb : 2 ≤ b) (hev : Even b) :
    HasDensity (eligible b) DyadicNonresidue.classThree (classMass b) := by
  classical
  let atom := fun n P ↦ eligible b P ∧ leastKthPowerNonresidue 2 P = Nat.nth (fresh b) n
  have hatom (n : ℕ) : HasDensity (eligible b) (atom n) ((1 / 2 : ℝ) ^ (n + 1)) :=
    density_transfer (least_rank_density hb hev n) fun _ h ↦ by simp [atom, h]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hd := density_rank_union (eligible b) (atom := atom) (survivor := survives b)
    (fun hr ht hlt ↦ (Nat.nth_strictMono (fresh_infinite hb) hlt).ne (hr.2.symm.trans ht.2))
    (fun hle ht ↦ survives_mono hle ((least_rank_iff hb hev ht.1).mpr ht.2).1)
    hatom (tail_density hb hev) hlim (fun _ ↦ by positivity) hsum
    (fun n ↦ Nat.nth (fresh b) n % 4 = 3)
  apply density_transfer hd
  intro P h
  constructor
  · rintro ⟨n, hn, _, he⟩
    rwa [DyadicNonresidue.classThree, he]
  · intro hc
    have he := Nat.nth_count (least_fresh hb hev h)
    exact ⟨_, by rwa [he], h, he.symm⟩

end RokickiConstant.EvenSquares
