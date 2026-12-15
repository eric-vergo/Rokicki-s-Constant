/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets
import research.CrossBaseDeepPredecessor

/-! # Restoring unique targets on a compressed grid -/

namespace RokickiConstant.CrossBase.CoprimeGrid

/-- Multiplication by an integer is injective modulo one on this grid when the
integer is coprime to the grid denominator. -/
theorem congr_of_coprime_mul {M q : ℕ} (hcop : q.Coprime M) {x y : ℝ}
    (hx : ∃ a : ℤ, M * x = a) (hy : ∃ a : ℤ, M * y = a)
    (h : IntCongr (q * x) (q * y)) : IntCongr x y := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  obtain ⟨z, hz⟩ := h
  obtain ⟨u, v, hbez⟩ := hcop.isCoprime
  have hb : (u : ℝ) * q + (v : ℝ) * M = 1 := by exact_mod_cast hbez
  refine ⟨u * z + v * (m - n), ?_⟩
  push_cast
  linear_combination (u : ℝ) * hz + (v : ℝ) * (hm - hn) - (x - y) * hb

/-- Shift a signed relation to the aligned binary and sparse tails modulo integers. -/
theorem weighted_tail_eq {d : ℕ → ℕ} {k q : ℕ} {r : ℚ} {s : ℤ}
    (hd : ∀ j, d j ≤ 1) (hk : 2 ≤ 2 ^ k)
    (hr : (q : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) (n : ℕ) :
    IntCongr (q * binaryTail d (k * n)) (2 ^ (k * n) * r + s * expansionTail (2 ^ k) d n) := by
  have h₁ := two_pow_mul_tsum_sub_binaryTail hd (k * n)
  have h₂ := pow_mul_tsum_sub_expansionTail hk (fun j ↦ (hd j).trans_lt hk) n
  rw [← binaryTail_zero] at h₁
  rw [← expansionTail_zero] at h₂
  let P (b l : ℕ) : ℤ := ∑ j ∈ Finset.range l, (d j : ℤ) * b ^ (l - 1 - j)
  refine ⟨s * P (2 ^ k) n - q * P 2 (k * n), ?_⟩
  dsimp [P]
  push_cast at *
  rw [← pow_mul] at h₂
  linear_combination (s : ℝ) * h₂ - (q : ℝ) * h₁ + (2 : ℝ) ^ (k * n) * hr

private theorem weighted_witnesses {d : ℕ → ℕ} {k H q : ℕ} {r : ℚ} {s : ℤ} {c : ℝ}
    (hd : ∀ j, d j ≤ 1) (hb : 2 ≤ 2 ^ k)
    (hr : (q : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) :
    (fun z : ℝ ↦ q * z) '' phaseTails d (k * H) H ⊆
      {z | ∃ m : ℤ, z - m ∈ (fun y : ℝ ↦ c + s * y) ''
        (expansionTail (2 ^ k) d '' positivePhase H)} := by
  rintro _ ⟨_, ⟨i, hi, ⟨j, hj⟩, t, rfl⟩, rfl⟩
  let n := H * j
  have hin : i = k * n := by dsimp [n]; rw [hj]; ring
  have hn : n ∈ positivePhase H := by
    refine ⟨?_, ⟨j, rfl⟩⟩
    dsimp [n]
    by_cases hj' : j = 0
    · simp [hj'] at hj; omega
    · exact Nat.le_mul_of_pos_right H (Nat.pos_of_ne_zero hj')
  obtain ⟨v, hv⟩ := hc i (dvd_trans (dvd_mul_left _ _) ⟨j, hj⟩) hi
  obtain ⟨u, hu⟩ := weighted_tail_eq hd hb hr n
  rw [← hin] at hu
  refine ⟨q * t + u + v, _, ⟨n, hn, rfl⟩, ?_⟩
  push_cast
  linear_combination -hu - hv

private theorem Bilateral.pos_mul {S : Set ℝ} {q x : ℝ} (hq : 0 < q) (h : Bilateral S x) :
    Bilateral ((fun z : ℝ ↦ q * z) '' S) (q * x) := by
  intro e he
  obtain ⟨⟨l, hl, h₁, h₂⟩, ⟨r, hr, h₃, h₄⟩⟩ := h (e / q) (div_pos he hq)
  have heq : e / q * q = e := div_mul_cancel₀ _ hq.ne'
  refine ⟨⟨_, ⟨l, hl, rfl⟩, ?_, mul_lt_mul_of_pos_left h₂ hq⟩,
    ⟨_, ⟨r, hr, rfl⟩, mul_lt_mul_of_pos_left h₃ hq, ?_⟩⟩
  · nlinarith [mul_lt_mul_of_pos_right h₁ hq]
  · nlinarith [mul_lt_mul_of_pos_right h₄ hq]

/-- A positive binary coefficient preserves both sides at the target, and a signed
unit sparse interval has a unique translate for those witnesses. -/
theorem weighted_predecessor {d : ℕ → ℕ} {k q H : ℕ} {r : ℚ} {s : ℤ} {c x : ℝ}
    (hd : ∀ j, d j ≤ 1) (hk : 2 ≤ k) (hq : 0 < q) (hs : s = 1 ∨ s = -1)
    (hr : (q : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : ∃ a : ℤ, (2 ^ H - 1) * x = a) (hb : Bilateral (phaseTails d H H) x) :
    ∃ y : ℝ, IntCongr (q * x) (c + s * y) ∧
      Bilateral (expansionTail (2 ^ k) d '' positivePhase H) y := by
  let S := expansionTail (2 ^ k) d '' positivePhase H
  have hb₀ : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hS {y : ℝ} (hy : y ∈ S) : y ∈ Set.Icc 0 (1 / 3) := by
    obtain ⟨n, -, rfl⟩ := hy
    obtain ⟨h₁, h₂⟩ := expansionTail_binary_mem_Icc (by omega : 2 ≤ 2 ^ k) hd n
    refine ⟨h₁, h₂.trans (one_div_le_one_div_of_le (by norm_num) ?_)⟩
    have : (4 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hb₀
    linarith
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbil := bilateral_phase_refinement (by omega : 0 < k) hd hx hb
  have hb' := (Bilateral.pos_mul hpos hbil).mono (weighted_witnesses hd (by omega) hr hc)
  let T := (fun y : ℝ ↦ c + s * y) '' S
  have hshort : ∃ a b : ℝ, T ⊆ Set.Icc a b ∧ b - a < 1 := by
    rcases hs with rfl | rfl
    · refine ⟨c, c + 1 / 3, ?_, by linarith⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hl, hu⟩ := hS hy
      constructor <;> push_cast <;> linarith
    · refine ⟨c - 1 / 3, c, ?_, by linarith⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hl, hu⟩ := hS hy
      constructor <;> push_cast <;> linarith
  obtain ⟨a, b, hT, hw⟩ := hshort
  obtain ⟨n, ⟨-, hn⟩, -⟩ := bilateralLift_proof T a b _ hT hw hb'
  have hs' : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let y := (q * x - n - c) / s
  have hxy : c + s * y = q * x - n := by dsimp [y]; field_simp [hs']; ring
  refine ⟨y, ⟨n, by rw [hxy]; ring⟩, bilateral_affine_inverse hs' (c := c) ?_⟩
  rwa [hxy]

/-- A rational on a power-of-two multiple of a repunit grid has a compatible
index phase after its finite binary preperiod. -/
theorem fixed_phase {r : ℚ} {P t : ℕ} (hP : 0 < P)
    (hgrid : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ P - 1) * r = A) :
    ∃ D > 0, P ∣ D ∧ ∃ c : ℝ, (∃ a : ℤ, (2 ^ P - 1) * c = a) ∧
      ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c := by
  let D := P * (t + 1)
  have hD : 0 < D := Nat.mul_pos hP (by omega)
  have ht : t ≤ D := by dsimp [D]; nlinarith
  let c := (2 : ℝ) ^ D * r
  obtain ⟨A, hA⟩ := hgrid
  have hg : (2 ^ P - 1) * c = ((2 : ℤ) ^ (D - t) * A : ℤ) := by
    push_cast
    dsimp [c]
    have hf : (2 : ℝ) ^ t * 2 ^ (D - t) = 2 ^ D := by rw [← pow_add, Nat.add_sub_of_le ht]
    linear_combination (2 : ℝ) ^ (D - t) * hA - ((2 : ℝ) ^ P - 1) * (r : ℝ) * hf
  refine ⟨D, hD, dvd_mul_right _ _, c, ⟨_, hg⟩, ?_⟩
  rintro i ⟨j, rfl⟩ hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by intro he; simp [he] at hj; omega)
  obtain ⟨z, hz⟩ := grid_mul_period hg ((t + 1) * j)
  refine ⟨z, ?_⟩
  rw [← Nat.mul_assoc] at hz
  change (2 ^ (D * j) - 1) * c = z at hz
  rw [Nat.mul_succ, pow_add]
  dsimp [c] at *
  linear_combination hz

/-- Binary grid points approached from both sides at a fixed phase. -/
def State (d : ℕ → ℕ) (D L : ℕ) : Set ℝ := {x | x ∈ Set.Ico 0 1 ∧
  (∃ a : ℤ, (2 ^ L - 1) * x = a) ∧ Bilateral (phaseTails d D D) x}

theorem finite_states {d : ℕ → ℕ} {D L : ℕ} (hL : 0 < L) : (State d D L).Finite := by
  have hp : (1 : ℝ) < 2 ^ L := one_lt_pow₀ (by norm_num) hL.ne'
  refine ((Set.finite_Icc (0 : ℤ) (2 ^ L)).image (fun a : ℤ ↦ (a : ℝ) / (2 ^ L - 1))).subset ?_
  rintro x ⟨⟨hx₀, hx₁⟩, ⟨a, ha⟩, -⟩
  refine ⟨a, ⟨?_, ?_⟩, (div_eq_iff (by linarith)).mpr (by linarith)⟩
  · exact_mod_cast (show (0 : ℝ) ≤ a by rw [← ha]; positivity)
  · exact_mod_cast (show (a : ℝ) ≤ 2 ^ L by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hx₁)])

/-- A periodic word reading as `v` in binary satisfies the phase relation at target `x`. -/
def Edge (b L q : ℕ) (s : ℤ) (c v x : ℝ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Function.Periodic w L ∧ binaryTail w 0 = v ∧
    IntCongr (q * x) (c + s * expansionTail b w 0)

/-- Each state has a strictly interior predecessor on the same binary grid. -/
theorem predecessor_in_grid {d : ℕ → ℕ} {k D L q : ℕ} {s : ℤ} {r : ℚ} {c x : ℝ}
    (hd : ∀ j, d j ≤ 1) (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1) (hk : 2 ≤ k) (hq : 0 < q)
    (hL : 0 < L) (hLD : L ∣ D) (hs : s = 1 ∨ s = -1)
    (hr : (q : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hg : ∃ a : ℤ, (2 ^ (k * L) - 1) * c = a)
    (hc : ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c) (hx : x ∈ State d D L) :
    ∃ v ∈ State d D L, v ∈ Set.Ioo 0 1 ∧ Edge (2 ^ k) L q s c v x := by
  have hb : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨_, ⟨z, hz⟩, hbil⟩ := hx
  have hgridD : ∃ a : ℤ, (2 ^ D - 1) * x = a := by
    obtain ⟨u, rfl⟩ := hLD
    exact grid_mul_period hz u
  obtain ⟨y, ⟨n, hn⟩, hy⟩ := weighted_predecessor hd hk hq hs hr hc hgridD hbil
  obtain ⟨a, ha⟩ := grid_mul_period hz k
  rw [Nat.mul_comm L k] at ha
  obtain ⟨u, hu⟩ := hg
  have hsy : (2 ^ (k * L) - 1) * ((s : ℝ) * y) =
      (q * a - u - ((2 : ℤ) ^ (k * L) - 1) * n : ℤ) := by
    push_cast
    linear_combination (q : ℝ) * ha - hu - ((2 : ℝ) ^ (k * L) - 1) * hn
  let A := (q : ℤ) * a - u - ((2 : ℤ) ^ (k * L) - 1) * n
  have hY : (((2 ^ k : ℕ) : ℝ) ^ L - 1) * y = (s * A : ℤ) := by
    change (2 ^ (k * L) - 1) * ((s : ℝ) * y) = A at hsy
    push_cast
    rw [← pow_mul]
    rcases hs with rfl | rfl <;> push_cast at * <;> linarith
  obtain ⟨w, hw, hp, he, v, hv⟩ := exists_periodic_sparseWord_of_grid hb hL hd hy.mem_closure hY
  rw [← he] at hy
  have hbin := bilateral_binaryTail_image_of_sparseTail_image hb hd hw hi _ hy
  obtain ⟨⟨_, ⟨l, -, rfl⟩, -, hl⟩, ⟨_, ⟨j, -, rfl⟩, hj, -⟩⟩ := hbin 1 one_pos
  have hin : binaryTail w 0 ∈ Set.Ioo 0 1 := ⟨(hi l).1.trans hl, hj.trans (hi j).2⟩
  refine ⟨_, ⟨⟨hin.1.le, hin.2⟩, ⟨v, by exact_mod_cast hv⟩, hbin.mono ?_⟩,
    hin, w, hw, hp, rfl, n, by rwa [he]⟩
  rintro _ ⟨j, ⟨hj, hdvd⟩, rfl⟩
  exact ⟨j, hj, hdvd, 0, by simp⟩

private theorem edge_functional {d : ℕ → ℕ} {D L q b : ℕ} {s : ℤ} {c v x x' : ℝ}
    (hb : 3 ≤ b) (hL : 0 < L) (hcop : q.Coprime (2 ^ L - 1)) (hv : v ∈ Set.Ioo 0 1)
    (hx : x ∈ State d D L) (hx' : x' ∈ State d D L)
    (h : Edge b L q s c v x) (h' : Edge b L q s c v x') : x = x' := by
  obtain ⟨w, hw, hp, he, n, hn⟩ := h
  obtain ⟨w', hw', -, he', n', hn'⟩ := h'
  have hsame := sparseTail_eq_of_binaryTail_eq_of_periodic hb hL hw hw' hp
    (he ▸ hv) (he.trans he'.symm)
  rw [hsame] at hn
  have hg {a : ℝ} (h : a ∈ State d D L) : ∃ z : ℤ, ((2 ^ L - 1 : ℕ) : ℝ) * a = z := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simpa using h.2.1
  obtain ⟨z, hz⟩ := congr_of_coprime_mul hcop (hg hx) (hg hx') ⟨n - n', by push_cast; linarith⟩
  have h₀ : (-1 : ℤ) < z := by
    exact_mod_cast (show (-1 : ℝ) < z by linarith [hx.1.1, hx'.1.2])
  have h₁ : z < 1 := by
    exact_mod_cast (show (z : ℝ) < 1 by linarith [hx.1.2, hx'.1.1])
  have : z = 0 := by omega
  simpa [this, sub_eq_zero] using hz

private theorem no_relation {d : ℕ → ℕ} {k D L q : ℕ} {s : ℤ} {r : ℚ} {c : ℝ}
    (hd : ∀ j, d j ≤ 1) (h₀ : ∀ N, ∃ n, ∀ j < N, d (n + j) = 0)
    (h₁ : ∀ N, ∃ n, ∀ j < N, d (n + j) = 1) (hk : 2 ≤ k) (hq : 0 < q)
    (hL : 0 < L) (hD : 0 < D) (hLD : L ∣ D) (hcop : q.Coprime (2 ^ L - 1))
    (hs : s = 1 ∨ s = -1) (hg : ∃ a : ℤ, (2 ^ (k * L) - 1) * c = a)
    (hc : ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c)
    (hr : (q : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) : False := by
  classical
  let S := State d D L
  let U := S ∩ Set.Ioo 0 1
  have hz : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  have hproper : U ⊂ S := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, by
    intro he
    have hu : (0 : ℝ) ∈ U := he ▸ hz
    exact lt_irrefl _ hu.2.1⟩
  let f (v : ℝ) := if h : ∃ x ∈ S, Edge (2 ^ k) L q s c v x then h.choose else 0
  apply not_subset_image_of_ssubset (finite_states hL) hproper f
  intro x hx
  obtain ⟨v, hv, hvin, he⟩ := predecessor_in_grid hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
    hk hq hL hLD hs hr hg hc hx
  have hh : ∃ x ∈ S, Edge (2 ^ k) L q s c v x := ⟨x, hx, he⟩
  refine ⟨v, ⟨hv, hvin⟩, ?_⟩
  dsimp only [f]
  simp only [hh, ↓reduceDIte]
  have hb : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  exact edge_functional hb hL hcop hvin hh.choose_spec.1 hx hh.choose_spec.2 he

/-- Both signed unit sparse relations are impossible when the binary coefficient is
invertible on the compressed grid and the intercept has the prescribed odd denominator. -/
theorem coprimeGridObstruction_proof : coprimeGridObstruction := by
  intro d k L q t r hk hL hq hcop hd h₀ h₁ h
  obtain ⟨D, hD, hdvd, c, hg, hc⟩ := fixed_phase (Nat.mul_pos (by omega : 0 < k) hL) h
  have hLD : L ∣ D := (dvd_mul_left L k).trans hdvd
  constructor
  · intro hh
    apply no_relation hd h₀ h₁ hk hq hL hD hLD hcop (s := -1) (Or.inr rfl) hg hc
    push_cast
    linarith
  · intro hh
    apply no_relation hd h₀ h₁ hk hq hL hD hLD hcop (s := 1) (Or.inl rfl) hg hc
    push_cast
    linarith

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.coprimeGridObstruction_proof
