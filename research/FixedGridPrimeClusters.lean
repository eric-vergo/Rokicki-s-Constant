/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShortPeriodRateTargets

/-! # Approximation on every fixed binary denominator grid from prime clusters -/

open Real Filter Topology
namespace RokickiConstant.ThirdGrid

/-- Short-interval prime clusters of a specified positive size. The selected candidates
are enumerated in increasing order of their intercepts. -/
def ClusterSize (r : ℕ) : Prop :=
  ClusterSizeAt r (2 / 3)

/-- Waiting for the first digit in a fixed constant run is sublinear in the index. -/
def NearbyRun (r c : ℕ) : Prop :=
  ∃ W : ℕ → ℕ, Tendsto (fun N : ℕ ↦ (W N : ℝ) / N) atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∃ s ≤ W N, ∀ i < r, rokickiDigit (N + s + i) = c

private theorem run_in_window {m a N B H r : ℕ} (hstart : oddPrime N < B)
    (p : Fin (r + 1) → ℕ) (hp : StrictMono p) (hprime : ∀ i, (p i).Prime)
    (hrange : ∀ i, B ≤ p i ∧ p i ≤ B + H)
    (hc : ∀ x ≤ H, (B + x).Prime → B + x ≡ a [MOD m]) :
    ∃ s, s + oddPrime N ≤ B + H ∧
      ∀ i < r + 1, oddPrime (N + s + i) ≡ a [MOD m] := by
  have he (i) := exists_oddPrime_add_eq (hprime i) (hstart.trans_le (hrange i).1)
  choose u _ hu _ using he
  have hmono : StrictMono u := by
    intro i j hij
    have hh : oddPrime (N + u i) < oddPrime (N + u j) := by rw [hu, hu]; exact hp hij
    have := oddPrime_strictMono.lt_iff_lt.mp hh
    omega
  have hstep (i : Fin (r + 1)) : u 0 + i.val ≤ u i := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hh := hmono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      change u 0 + j.val ≤ u j.castSucc at ih
      change u 0 + (j.val + 1) ≤ u j.succ
      omega
  refine ⟨u 0, ?_, ?_⟩
  · have hh := oddPrime_strictMono.add_le_nat (u 0) N
    rw [Nat.add_comm (u 0) N, hu] at hh
    exact hh.trans (hrange 0).2
  · intro i hi
    have hb' : B ≤ oddPrime (N + u 0 + i) := (hrange 0).1.trans
      ((hu 0) ▸ oddPrime_strictMono.monotone (Nat.le_add_right _ i))
    have hhi : oddPrime (N + u 0 + i) ≤ B + H := by
      apply le_trans _ (hrange ⟨i,hi⟩).2
      rw [← hu]
      exact oddPrime_strictMono.monotone (by have := hstep ⟨i,hi⟩; dsimp at this; omega)
    let z := oddPrime (N + u 0 + i)
    have hz : B + (z - B) = z := Nat.add_sub_of_le hb'
    exact (hz ▸ hc (z - B) (by dsimp [z]; omega) (by rw [hz]; exact Nat.prime_nth_prime _)
      : z ≡ a [MOD m])

/-- A cluster of r prime values in a masked window gives r actual consecutive digits
of either prescribed binary value. -/
theorem boundedRun_of_clusterSizeAt {r bit : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : 0 < r) (hb : bit ≤ 1) (hc : ClusterSizeAt r θ) :
    ∃ W C : ℕ, ∀ᶠ N : ℕ in atTop, ∃ s ≤ W * ⌈(oddPrime N : ℝ)^θ⌉₊ + C,
      ∀ i < r, rokickiDigit (N+s+i) = bit := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let a := if bit = 0 then 1 else 3
  have ha : a.Coprime 4 := by dsimp [a]; split <;> decide
  obtain ⟨k, _, hcl⟩ := hc
  obtain ⟨W, c, H, b, hW, hbi, hH, had, hmask⟩ := exists_masked_tuple_modEq k 4 a (by decide) ha
  have hcl' := hcl W (fun i ↦ c + b i) (by omega)
    (fun i j he ↦ hbi (Nat.add_left_cancel he)) had
  let X := fun N ↦ oddPrime N / W + 1
  have hX : Tendsto X atTop atTop :=
    (tendsto_add_atTop_nat 1).comp ((Nat.tendsto_div_const_atTop (by omega : W ≠ 0)).comp
      oddPrime_strictMono.tendsto_atTop)
  refine ⟨W, W+c+H, ?_⟩
  filter_upwards [hX hcl', hX (eventually_ge_atTop 2)] with N hN hX₂
  obtain ⟨t, ht, ht', v, hv, hp⟩ := hN
  obtain ⟨hs, he⟩ := cluster_window_bounds (c := c) (H := H) hW ht ht' hθ
  obtain ⟨s, hst, hrun⟩ := run_in_window hs (fun i ↦ W * t + (c + b (v i)))
    (fun _ _ hij ↦ Nat.add_lt_add_left (hv hij) _) hp
    (fun i ↦ ⟨by omega, by have := hH (v i); omega⟩) (hmask t (hX₂.trans ht))
  refine ⟨s, by omega, fun i hi ↦ ?_⟩
  have hh := hrun i hi
  rcases (show bit = 0 ∨ bit = 1 by omega) with hbit | hbit
  · rw [hbit]
    exact rokickiDigit_eq_zero_iff.mpr (by simpa [a, hbit, Nat.ModEq, oddPrime] using hh)
  · rw [hbit]
    exact rokickiDigit_eq_one_iff.mpr (by simpa [a, hbit, Nat.ModEq, oddPrime] using hh)

/-- The two-thirds window gives sublinear index waiting for either prime digit. -/
theorem nearbyRun_of_clusterSize {r bit : ℕ} (hr : 0 < r) (hb : bit ≤ 1) (hc : ClusterSize r) :
    NearbyRun r bit := by
  obtain ⟨W,C,h⟩ := boundedRun_of_clusterSizeAt (by norm_num : (0:ℝ)≤2/3) hr hb hc
  exact ⟨_,tendsto_window_div W C,h⟩

private theorem end_zero_run {N u L v : ℕ} (hz : ∀ i < L, rokickiDigit (N + u + i) = 0)
    (h1 : rokickiDigit (N + u + v) = 1) :
    ∃ s ≤ u + v, (∀ i < L, rokickiDigit (N + s + i) = 0) ∧ rokickiDigit (N + s + L) = 1 := by
  classical
  have he : ∃ t, rokickiDigit (N + u + t) = 1 := ⟨v, h1⟩
  let t := Nat.find he
  have ht : rokickiDigit (N + u + t) = 1 := Nat.find_spec he
  have htv : t ≤ v := Nat.find_min' he h1
  have hLt : L ≤ t := by by_contra! hh; have := hz t hh; omega
  refine ⟨u + (t - L), by omega, ?_, ?_⟩
  · intro i hi
    have hn := Nat.find_min he (show t - L + i < t by omega)
    rw [show N + (u + (t - L)) + i = N + u + (t - L + i) by omega]
    have := rokickiDigit_le_one (N + u + (t - L + i))
    omega
  · rwa [show N + (u + (t - L)) + L = N + u + t by omega]

/-- Sublinear waiting for a fixed zero run and one later one supplies the word used
by the grid lower bound. -/
theorem grid_rate_of_nearby_runs {q L : ℕ} (hq : 0 < q) (hL : 2 * q ≤ 2 ^ L)
    (h₀ : NearbyRun L 0) (h₁ : NearbyRun 1 1) :
    Tendsto (fun N : ℕ ↦ |rokickiConstant - round (q * 2 ^ N * rokickiConstant) /
      (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨U, hU, hu⟩ := h₀
  obtain ⟨V, hV, hv⟩ := h₁
  let T := fun N ↦ N + U N + L
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono (fun N ↦ by dsimp [T]; omega) tendsto_id
  have hratio : Tendsto (fun N : ℕ ↦ (T N : ℝ) / N) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hU).add
      (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    dsimp [T]
    push_cast
    field_simp
  have hcomp : Tendsto (fun N : ℕ ↦ (V (T N) : ℝ) / N) atTop (𝓝 0) := by
    have h := (hV.comp hT).mul hratio
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (0 : ℝ) < T N := by exact_mod_cast (show 0 < T N by dsimp [T]; omega)
    simp [div_mul_div_cancel₀, hpos.ne']
  apply tendsto_grid_error_rpow_of_nearby_words (W := fun N ↦ U N + L + V (T N)) hq hL
  · simpa [Nat.cast_add, add_div] using (hU.add (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))).add hcomp
  · filter_upwards [hu, hT hv] with N ⟨u, hu, hz⟩ ⟨v, hv, h1⟩
    have ho := h1 0 (by decide)
    simp only [Nat.add_zero] at ho
    let t := U N + L + v - u
    have he : N + u + t = T N + v := by dsimp [T,t]; omega
    obtain ⟨s, hs, hsz, hso⟩ := end_zero_run hz (he ▸ ho : rokickiDigit (N + u + t) = 1)
    exact ⟨s, by dsimp [t] at hs; omega, hsz, hso⟩

/-- One fixed cluster size L suffices for every q with 2q ≤ 2ᴸ. -/
theorem grid_rate_of_clusterSize {L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (hqL : 2 * q ≤ 2 ^ L) (h : ClusterSize L) :
    Tendsto (fun N : ℕ ↦ |rokickiConstant - round (q * 2 ^ N * rokickiConstant) /
      (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  apply grid_rate_of_nearby_runs hq hqL (nearbyRun_of_clusterSize hL (by decide) h)
  obtain ⟨V, hV, hv⟩ := nearbyRun_of_clusterSize (bit := 1) hL (by decide) h
  refine ⟨V, hV, ?_⟩
  filter_upwards [hv] with N ⟨s, hs, hrun⟩
  exact ⟨s, hs, fun i hi ↦ hrun i (by omega)⟩

/-- For each fixed positive integer q the nearest error on denominators q·2ᴺ has
Nth-root limit one half, assuming the short-interval cluster theorem for each fixed size. -/
theorem grid_rate_of_shortIntervalClusters (h : ∀ r, 0 < r → ClusterSize r) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun N : ℕ ↦ |rokickiConstant - round (q * 2 ^ N * rokickiConstant) /
      (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  let L := 2 * q
  have hL : 0 < L := Nat.mul_pos (by decide) hq
  exact grid_rate_of_clusterSize hL hq (show L < 2 ^ L from Nat.lt_two_pow_self).le (h L hL)

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.grid_rate_of_shortIntervalClusters
