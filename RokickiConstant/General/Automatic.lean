/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.ResidueRuns

/-!
# Long zero runs and positive density exclude every finite automaton

A sequence `a : ℕ → α` is `b`-automatic if a deterministic finite automaton with output reads the
base-`b` digits of `n` and outputs `a n`. This file proves that a sequence of natural numbers with
zero runs of every length and a positive mean is not `b`-automatic in any base `b ≥ 2`, whether the
automaton reads the most significant digit first or last. It then applies this to the binary
digits of Rokicki's constant `ρ` and to the coefficient sequence of
`F(z) = ∑ₖ rokickiDigit k · z ^ (k + 1)`, with Shiu's theorem modulo `4` and the asymptotic mean
`1 / 2` of the digits as explicit hypotheses.

## Automata

The automaton has a finite set of states `σ`, an initial state `s₀`, a transition function
`δ : σ → ℕ → σ` and an output function `τ : σ → α`. On input `n` it reads the canonical digit
string `Nat.digits b n` (without leading zeros; the empty string for `n = 0`) and outputs `τ` of
the final state. In `RokickiConstant.IsAutomatic` the most significant digit is read first, in
`RokickiConstant.IsAutomaticReverse` the least significant digit is read first. Only the values
of `δ` at digits `d < b` are used, so a transition table on the digit alphabet `Fin b`, extended
arbitrarily to larger natural numbers, gives the same notion. The state type lies in `Type`,
which loses nothing since every finite type is equivalent to some `Fin k`.

Automata that accept leading zeros are covered as well: the theorem
`RokickiConstant.not_exists_state_of_runs_of_tendsto_mean` excludes every map `s : ℕ → σ` into a
finite set with `s (b * n + i) = δ (s n) i` and `τ (s n) = a n` for all `n > 0` and `i < b`,
which is the recursive description of reading digits most significant first, whatever happens at
`n = 0`.

## The argument

If an automaton reading the most significant digit first reaches the same state after reading
`j` and `j'`, it produces the same outputs on all continuations. Thus the block
`a (j * b ^ m + r)`, `r < b ^ m`, depends only on the state reached at `j` (induction on `m`). When
the least significant digit is read first, the block depends only on the map on states induced by
the digits of `j`. Either way the blocks at every scale `b ^ m` are indexed by a finite set, with
representatives `j' ≤ C` independent of `m` (`RokickiConstant.HasBlockTransport`).

A zero run of length `2 * b ^ m` contains an aligned block `[j * b ^ m, (j + 1) * b ^ m)` with
`j ≥ 1`, which is therefore a zero block at some `j' ≤ C`. With positive mean `δ`, the sum is
`δ * b ^ m + o(b ^ m)` in each block `[j' * b ^ m, (j' + 1) * b ^ m)`, so for all
large `m` the finitely many blocks at `j' ≤ C` all contain a nonzero term, a contradiction.

## Main statements

* `RokickiConstant.IsAutomatic`, `RokickiConstant.IsAutomaticReverse`: `b`-automatic sequences,
  reading the most or the least significant digit first.
* `RokickiConstant.not_hasBlockTransport`: the block argument, for a sequence in any type.
* `RokickiConstant.not_isAutomatic_of_runs_of_tendsto_mean`,
  `RokickiConstant.not_isAutomaticReverse_of_runs_of_tendsto_mean`,
  `RokickiConstant.not_exists_state_of_runs_of_tendsto_mean`: zero runs of every length and a
  positive mean exclude all three kinds of automaton, in every base `b ≥ 2`.
* `RokickiConstant.ShiuHypothesis.not_isAutomatic_rokickiDigit`,
  `RokickiConstant.ShiuHypothesis.not_isAutomatic_rokickiCoeff` and their reverse-reading
  versions: the digits of `ρ`, indexed from `0`, and the coefficients of `F`, indexed from
  `0` with `rokickiCoeff 0 = 0`, are not automatic, given Shiu's theorem modulo `4` and the
  mean `1 / 2` of the digits.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  Chapter 5 (definitions, and the equivalence of the two reading directions).
* J.-C. Schlage-Puchta, *A criterion for non-automaticity of sequences*, J. Integer Sequences 6
  (2003), Article 03.3.8, Theorem 3 (long runs in automatic sequences).
* D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. (2) 61 (2000), 359–373.

## Tags

automatic sequence, finite automaton, Cobham, Shiu, consecutive primes, natural density
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Finset Topology

namespace RokickiConstant

section Automata

variable {α : Type*}

/-- A sequence `a` is `b`-automatic if a deterministic finite automaton with output, reading the
canonical base-`b` digits of `n` from the most significant to the least significant, outputs
`a n`. The automaton has finitely many states `σ`, an initial state `s₀`, transitions `δ` and an
output map `τ`; `Nat.digits b n` lists the digits least significant first, so the right fold
reads them most significant first. -/
def IsAutomatic (b : ℕ) (a : ℕ → α) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (s₀ : σ) (δ : σ → ℕ → σ) (τ : σ → α),
    ∀ n, τ ((Nat.digits b n).foldr (fun d s ↦ δ s d) s₀) = a n

/-- A sequence `a` is `b`-automatic in reverse reading if a deterministic finite automaton with
output, reading the canonical base-`b` digits of `n` from the least significant to the most
significant, outputs `a n`. -/
def IsAutomaticReverse (b : ℕ) (a : ℕ → α) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (s₀ : σ) (δ : σ → ℕ → σ) (τ : σ → α),
    ∀ n, τ ((Nat.digits b n).foldl δ s₀) = a n

/-- **Block transport.** There is a finite set `κ` and a labelling `f` of the positive integers
such that equal labels at `j` and `j'` give equal blocks `a (j * b ^ m + r)`, `r < b ^ m`, at
every scale `m`. -/
def HasBlockTransport (b : ℕ) (a : ℕ → α) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : ℕ → κ), ∀ m j j', 0 < j → 0 < j' → f j = f j' →
    ∀ r < b ^ m, a (j * b ^ m + r) = a (j' * b ^ m + r)

/-- **The block argument.** A sequence with runs of a value `z` of every length cannot have block
transport if, for every `j ≥ 1`, all sufficiently large blocks `[j * b ^ m, (j + 1) * b ^ m)`
contain a term different from `z`. -/
theorem not_hasBlockTransport {b : ℕ} {a : ℕ → α} {z : α}
    (hrun : ∀ L, ∃ s, ∀ i < L, a (s + i) = z)
    (hblock : ∀ j, 0 < j → ∀ᶠ m in atTop, ∃ r < b ^ m, a (j * b ^ m + r) ≠ z) :
    ¬ HasBlockTransport b a := by
  classical
  rintro ⟨κ, _, f, hf⟩
  -- A positive representative of each label that occurs at a positive integer.
  let g : κ → ℕ := fun k ↦ if h : ∃ j, 0 < j ∧ f j = k then h.choose else 1
  have hg_pos (k : κ) : 0 < g k := by
    simp only [g]
    split_ifs with h
    exacts [h.choose_spec.1, one_pos]
  have hg (j : ℕ) (hj : 0 < j) : f (g (f j)) = f j := by
    have h : ∃ j', 0 < j' ∧ f j' = f j := ⟨j, hj, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec.2
  obtain ⟨m, hm⟩ := (eventually_all.2 fun k ↦ hblock (g k) (hg_pos k)).exists
  obtain ⟨s, hs⟩ := hrun (2 * b ^ m)
  -- The aligned block `[j * b ^ m, (j + 1) * b ^ m)` lies inside the run.
  have hj : 0 < s / b ^ m + 1 := Nat.succ_pos _
  obtain ⟨r, hr, hne⟩ := hm (f (s / b ^ m + 1))
  have hB : 0 < b ^ m := Nat.zero_lt_of_lt hr
  refine hne ?_
  rw [hf m _ _ (hg_pos _) hj (hg _ hj) r hr]
  have h₁ := Nat.div_mul_le_self s (b ^ m)
  have h₂ := Nat.lt_div_mul_add (a := s) hB
  have h₃ : (s / b ^ m + 1) * b ^ m = s / b ^ m * b ^ m + b ^ m := by ring
  have h₄ := hs ((s / b ^ m + 1) * b ^ m + r - s) (by omega)
  rwa [show s + ((s / b ^ m + 1) * b ^ m + r - s) = (s / b ^ m + 1) * b ^ m + r by omega] at h₄

/-- The recursive form of an automaton reading the most significant digit first has block
transport: the label of `j` is its state. -/
theorem hasBlockTransport_of_state {b : ℕ} {a : ℕ → α} {σ : Type} [Finite σ] {s : ℕ → σ}
    {δ : σ → ℕ → σ} {τ : σ → α} (hs : ∀ n, 0 < n → ∀ i < b, s (b * n + i) = δ (s n) i)
    (ht : ∀ n, 0 < n → τ (s n) = a n) : HasBlockTransport b a := by
  refine ⟨σ, inferInstance, s, fun m j j' hj hj' he r hr ↦ ?_⟩
  have hB : 0 < b ^ m := Nat.zero_lt_of_lt hr
  -- Equal states at `j` and `j'` stay equal along every continuation of length `m`.
  have key : ∀ m, ∀ r < b ^ m, s (j * b ^ m + r) = s (j' * b ^ m + r) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      obtain rfl : r = 0 := by simpa using hr
      simpa using he
    | succ m ih =>
      intro r hr
      have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
      have hq : r / b < b ^ m := (Nat.div_lt_iff_lt_mul hb).2 (by rwa [← pow_succ])
      have hsplit (i : ℕ) : i * b ^ (m + 1) + r = b * (i * b ^ m + r / b) + r % b := by
        rw [pow_succ]
        calc i * (b ^ m * b) + r = b * (i * b ^ m) + (b * (r / b) + r % b) := by
              rw [Nat.div_add_mod]; ring
          _ = _ := by ring
      have hpos (i : ℕ) (hi : 0 < i) : 0 < i * b ^ m + r / b :=
        Nat.add_pos_left (Nat.mul_pos hi (pow_pos hb m)) _
      rw [hsplit, hsplit, hs _ (hpos j hj) _ (Nat.mod_lt _ hb),
        hs _ (hpos j' hj') _ (Nat.mod_lt _ hb), ih _ hq]
  rw [← ht _ (Nat.add_pos_left (Nat.mul_pos hj hB) _),
    ← ht _ (Nat.add_pos_left (Nat.mul_pos hj' hB) _), key m r hr]

/-- A `b`-automatic sequence has block transport. -/
theorem IsAutomatic.hasBlockTransport {b : ℕ} (hb : 2 ≤ b) {a : ℕ → α} (h : IsAutomatic b a) :
    HasBlockTransport b a := by
  obtain ⟨σ, _, s₀, δ, τ, h⟩ := h
  refine hasBlockTransport_of_state (s := fun n ↦ (Nat.digits b n).foldr (fun d s ↦ δ s d) s₀)
    (δ := δ) (τ := τ) (fun n hn i hi ↦ ?_) fun n _ ↦ h n
  rw [add_comm, Nat.digits_add b (by omega) i n hi (Or.inr hn.ne'), List.foldr_cons]

/-- A sequence that is `b`-automatic in reverse reading has block transport: the label of `j` is
the map on states induced by its digits. -/
theorem IsAutomaticReverse.hasBlockTransport {b : ℕ} (hb : 2 ≤ b) {a : ℕ → α}
    (h : IsAutomaticReverse b a) : HasBlockTransport b a := by
  obtain ⟨σ, _, s₀, δ, τ, h⟩ := h
  refine ⟨σ → σ, inferInstance, fun j x ↦ (Nat.digits b j).foldl δ x,
    fun m j j' hj hj' he r hr ↦ ?_⟩
  -- The digits of `j * b ^ m + r` are those of `r`, padded with zeros to length `m`, then those
  -- of `j`.
  have hlen : (Nat.digits b r).length ≤ m := (Nat.digits_length_le_iff (by omega) r).2 hr
  have hd (i : ℕ) (hi : 0 < i) : Nat.digits b (i * b ^ m + r) =
      Nat.digits b r ++ List.replicate (m - (Nat.digits b r).length) 0 ++ Nat.digits b i := by
    rw [Nat.digits_append_zeroes_append_digits (by omega) hi, Nat.add_sub_cancel' hlen]
    ring_nf
  rw [← h, ← h, hd j hj, hd j' hj']
  simp only [List.foldl_append]
  exact congrArg τ (congrFun he _)

end Automata

section Density

/-- A positive mean puts a nonzero term in every block `[j * b ^ m, (j + 1) * b ^ m)`, `j ≥ 1`,
for all sufficiently large `m`. -/
theorem eventually_exists_ne_zero_of_tendsto_mean {a : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, (a k : ℝ)) / N) atTop (𝓝 δ)) {b : ℕ} (hb : 2 ≤ b)
    {j : ℕ} (hj : 0 < j) : ∀ᶠ m in atTop, ∃ r < b ^ m, a (j * b ^ m + r) ≠ 0 := by
  set S : ℕ → ℝ := fun N ↦ ∑ k ∈ range N, (a k : ℝ)
  -- `S (c * N) / N → c * δ` for every positive integer `c`.
  have hscale (c : ℕ) (hc : 0 < c) : Tendsto (fun N : ℕ ↦ S (c * N) / N) atTop (𝓝 (c * δ)) := by
    have hcN : Tendsto (fun N : ℕ ↦ c * N) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N hc) tendsto_id
    refine ((h.comp hcN).const_mul (c : ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Function.comp_apply, Nat.cast_mul]
    field_simp
    rfl
  have hdiff : Tendsto (fun N : ℕ ↦ (S ((j + 1) * N) - S (j * N)) / N) atTop (𝓝 δ) := by
    have := (hscale (j + 1) (Nat.succ_pos j)).sub (hscale j hj)
    rw [Nat.cast_add, Nat.cast_one, add_one_mul, add_sub_cancel_left] at this
    exact this.congr fun N ↦ by rw [sub_div]
  have hpow : Tendsto (fun m : ℕ ↦ b ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  filter_upwards [hpow.eventually (hdiff.eventually (lt_mem_nhds hδ))] with m hm
  by_contra hall
  simp only [not_exists, not_and, ne_eq, not_not] at hall
  have hS : S ((j + 1) * b ^ m) = S (j * b ^ m) := by
    simp only [S]
    have h0 : ∑ r ∈ range (b ^ m), (a (j * b ^ m + r) : ℝ) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [hall r (Finset.mem_range.mp hr)]
    rw [add_one_mul, Finset.sum_range_add, h0, add_zero]
  simp [hS] at hm

variable {a : ℕ → ℕ} {δ : ℝ} {b : ℕ}

/-- **Zero runs and a positive mean exclude automata**, reading the most significant digit
first, in every base `b ≥ 2`. -/
theorem not_isAutomatic_of_runs_of_tendsto_mean (hrun : ∀ L, ∃ s, ∀ i < L, a (s + i) = 0)
    (hδ : 0 < δ) (h : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, (a k : ℝ)) / N) atTop (𝓝 δ))
    (hb : 2 ≤ b) : ¬ IsAutomatic b a := fun ha ↦
  not_hasBlockTransport hrun (fun _ hj ↦ eventually_exists_ne_zero_of_tendsto_mean hδ h hb hj)
    (ha.hasBlockTransport hb)

/-- **Zero runs and a positive mean exclude automata**, reading the least significant digit
first, in every base `b ≥ 2`. -/
theorem not_isAutomaticReverse_of_runs_of_tendsto_mean (hrun : ∀ L, ∃ s, ∀ i < L, a (s + i) = 0)
    (hδ : 0 < δ) (h : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, (a k : ℝ)) / N) atTop (𝓝 δ))
    (hb : 2 ≤ b) : ¬ IsAutomaticReverse b a := fun ha ↦
  not_hasBlockTransport hrun (fun _ hj ↦ eventually_exists_ne_zero_of_tendsto_mean hδ h hb hj)
    (ha.hasBlockTransport hb)

/-- **Zero runs and a positive mean exclude the recursive form** `s (b * n + i) = t (s n) i`,
`τ (s n) = a n` for `n > 0` and `i < b`, in every base `b ≥ 2`. Nothing is assumed at `n = 0`,
so this covers every convention for leading zeros. -/
theorem not_exists_state_of_runs_of_tendsto_mean (hrun : ∀ L, ∃ s, ∀ i < L, a (s + i) = 0)
    (hδ : 0 < δ) (h : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, (a k : ℝ)) / N) atTop (𝓝 δ))
    (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧ ∀ n, 0 < n → τ (s n) = a n := by
  rintro ⟨σ, _, s, t, τ, hs, ht⟩
  exact not_hasBlockTransport hrun
    (fun _ hj ↦ eventually_exists_ne_zero_of_tendsto_mean hδ h hb hj)
    (hasBlockTransport_of_state hs ht)

end Density

section Rokicki

/-- The coefficients of `F(z) = ∑ₖ rokickiDigit k · z ^ (k + 1)`: `rokickiCoeff 0 = 0` and
`rokickiCoeff (k + 1) = rokickiDigit k`. -/
noncomputable def rokickiCoeff : ℕ → ℕ
  | 0 => 0
  | n + 1 => Real.rokickiDigit n

/-- The coefficients of `F` have the same mean as the digits of `ρ`. -/
theorem tendsto_rokickiCoeff_mean
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (rokickiCoeff k : ℝ)) / n) atTop (𝓝 (1 / 2)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim := h.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_range_succ']
  simp only [rokickiCoeff, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Shiu's theorem modulo `4` gives zero runs of every length among the digits of `ρ`. -/
theorem ShiuHypothesis.exists_forall_lt_rokickiDigit_eq_zero (h : ShiuHypothesis 4) (L : ℕ) :
    ∃ s, ∀ i < L, Real.rokickiDigit (s + i) = 0 := by
  have hruns : ConsecutivePrimesRuns 4 1 := fun L ↦ by
    obtain ⟨k, hk⟩ := h 1 (by norm_num) L
    exact ⟨k, fun i hi ↦ hk i hi⟩
  exact hruns.exists_forall_lt_rokickiDigit_eq (fun _ ↦ Real.rokickiDigit_eq_zero_iff) L

/-- Shiu's theorem modulo `4` gives zero runs of every length among the coefficients of `F`. -/
theorem ShiuHypothesis.exists_forall_lt_rokickiCoeff_eq_zero (h : ShiuHypothesis 4) (L : ℕ) :
    ∃ s, ∀ i < L, rokickiCoeff (s + i) = 0 := by
  obtain ⟨s, hs⟩ := h.exists_forall_lt_rokickiDigit_eq_zero L
  exact ⟨s + 1, fun i hi ↦ by rw [show s + 1 + i = s + i + 1 by omega]; exact hs i hi⟩

variable {b : ℕ}

/-- **The digits of `ρ` are not automatic** in any base `b ≥ 2`, given Shiu's theorem modulo `4`
and the mean `1 / 2` of the digits. -/
theorem ShiuHypothesis.not_isAutomatic_rokickiDigit (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop
      (𝓝 (1 / 2))) (hb : 2 ≤ b) : ¬ IsAutomatic b Real.rokickiDigit :=
  not_isAutomatic_of_runs_of_tendsto_mean h.exists_forall_lt_rokickiDigit_eq_zero
    one_half_pos hmean hb

/-- The digits of `ρ` are not automatic in reverse reading. -/
theorem ShiuHypothesis.not_isAutomaticReverse_rokickiDigit (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop
      (𝓝 (1 / 2))) (hb : 2 ≤ b) : ¬ IsAutomaticReverse b Real.rokickiDigit :=
  not_isAutomaticReverse_of_runs_of_tendsto_mean h.exists_forall_lt_rokickiDigit_eq_zero
    one_half_pos hmean hb

/-- **The coefficients of `F` are not automatic** in any base `b ≥ 2`, given Shiu's theorem
modulo `4` and the mean `1 / 2` of the digits. -/
theorem ShiuHypothesis.not_isAutomatic_rokickiCoeff (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop
      (𝓝 (1 / 2))) (hb : 2 ≤ b) : ¬ IsAutomatic b rokickiCoeff :=
  not_isAutomatic_of_runs_of_tendsto_mean h.exists_forall_lt_rokickiCoeff_eq_zero
    one_half_pos (tendsto_rokickiCoeff_mean hmean) hb

/-- The coefficients of `F` are not automatic in reverse reading. -/
theorem ShiuHypothesis.not_isAutomaticReverse_rokickiCoeff (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop
      (𝓝 (1 / 2))) (hb : 2 ≤ b) : ¬ IsAutomaticReverse b rokickiCoeff :=
  not_isAutomaticReverse_of_runs_of_tendsto_mean h.exists_forall_lt_rokickiCoeff_eq_zero
    one_half_pos (tendsto_rokickiCoeff_mean hmean) hb

/-- The coefficients of `F` admit no recursive finite-state description
`s (b * n + i) = t (s n) i`, `τ (s n) = rokickiCoeff n` for `n > 0` and `i < b`. -/
theorem ShiuHypothesis.not_exists_state_rokickiCoeff (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop
      (𝓝 (1 / 2))) (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧
        ∀ n, 0 < n → τ (s n) = rokickiCoeff n :=
  not_exists_state_of_runs_of_tendsto_mean h.exists_forall_lt_rokickiCoeff_eq_zero
    one_half_pos (tendsto_rokickiCoeff_mean hmean) hb

/-- The digits of `ρ` admit no recursive finite-state description
`s (b * n + i) = t (s n) i`, `τ (s n) = rokickiDigit n` for `n > 0` and `i < b`. -/
theorem ShiuHypothesis.not_exists_state_rokickiDigit (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop
      (𝓝 (1 / 2))) (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧
        ∀ n, 0 < n → τ (s n) = Real.rokickiDigit n :=
  not_exists_state_of_runs_of_tendsto_mean h.exists_forall_lt_rokickiDigit_eq_zero
    one_half_pos hmean hb

end Rokicki

end RokickiConstant
