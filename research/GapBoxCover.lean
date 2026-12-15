/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxTargets
import research.GapLiftCover
import research.GapLiftAmplitude

/-! # Counting joint prefixes once for both bases -/

open Filter Finset Real Topology
namespace RokickiConstant.GapModel
namespace Box.Cover

open LiftCount

noncomputable def diff (b : ℕ) (x : ℕ → ℕ) (i : ℕ) := entry b x i - entry b primes i

noncomputable def part (b : ℕ) (x : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, diff b x i

lemma part_rat (b : ℕ) (x : ℕ → ℕ) (n : ℕ) : ∃ q : ℚ, part b x n = q := by
  refine ⟨∑ i ∈ range n, ((x i:ℚ) - primes i)/(b:ℚ)^(i+1),?_⟩
  simp [part,diff,entry,sub_div]

noncomputable def center (b : ℕ) := ∑' i, entry b primes i

lemma tail {b n : ℕ} {x : ℕ → ℕ} {A y : ℝ} (hb : 2 ≤ b) (ha : 0 ≤ A)
    (h : ∀ i ≥ n, near A x i) (hx : HasSum (entry b x) y) :
    |y - center b - part b x n| ≤ A*(n+1)/(b:ℝ)^n := by
  have hp : HasSum (entry b primes) (center b) :=
    (Switch.base_summable (z := primes) ErdosPrimeSeries.summable_primeSeries
      (by exact_mod_cast hb : 2 ≤ (b:ℝ))).hasSum
  have ht : Tendsto (part b x) atTop (𝓝 (y-center b)) :=
    (hx.sub hp).tendsto_sum_nat
  apply le_of_tendsto ((ht.sub_const (part b x n)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  change |part b x m - part b x n| ≤ _
  unfold part
  rw [← sum_Ico_eq_sub _ hm]
  apply (abs_sum_le_sum_abs ..).trans
  let f (i : ℕ) := A*(i+1)/(b:ℝ)^i
  have hh : ∑ i ∈ Ico n m, |diff b x i| ≤ ∑ i ∈ Ico n m, (f i - f (i+1)) := by
    refine sum_le_sum fun i hi ↦ ?_
    rw [diff,entry,entry,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^(i+1))]
    refine (div_le_div_of_nonneg_right
      ((h i (mem_Ico.mp hi).1).trans (mul_le_mul_of_nonneg_left (log_le_self
        (Nat.cast_nonneg i)) ha)) (by positivity)).trans ?_
    simp only [f,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ b by exact_mod_cast hb)
      (show 0 ≤ A*(i+1) by positivity)]
  rw [sum_Ico_eq_sub (fun i ↦ f i - f (i+1)) hm,sum_range_sub',sum_range_sub',
    sub_sub_sub_cancel_left] at hh
  exact hh.trans (sub_le_self _ (by unfold f; positivity))

/-- Only the right half of a doubled prefix is needed to update both sums. -/
noncomputable def increment {n : ℕ} (b : ℕ) (w : Fin n → ℕ) :=
  ∑ i : Fin n, ((w i:ℝ)/(b:ℝ)^(n+i.val+1) - entry b primes (n+i.val))

lemma extend (b : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    part b x n + increment b (fun i : Fin n ↦ x (n+i)) = part b x (2*n) := by
  have hh : increment b (fun i : Fin n ↦ x (n+i)) = ∑ i ∈ Ico n (2*n), diff b x i := by
    rw [sum_Ico_eq_sum_range,show 2*n-n=n by omega,← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hh]
  exact sum_range_add_sum_Ico _ (by omega)

def good (b c : ℕ) (A r : ℝ) (m : ℕ) (q : ℚ × ℚ) (x : ℕ → ℕ) :=
  (part b x m,part c x m) = ((q.1:ℝ),(q.2:ℝ)) ∧
    ∀ i ≥ m, near A x i ∧ few r x i

def slice (b c : ℕ) (A r : ℝ) (m : ℕ) (q : ℚ × ℚ) : Set (ℝ × ℝ) :=
  {p | ∃ x, good b c A r m q x ∧ HasSum (entry b x) p.1 ∧ HasSum (entry c x) p.2}

lemma prefixes (b c : ℕ) {A r u : ℝ} {m : ℕ} (hu : 0 ≤ u)
    (h : ∀ i ≥ m, shellBound A r u i) (q : ℚ × ℚ) (j : ℕ) :
    let n := 2^j*m
    ∃ S : Finset (ℝ × ℝ), (S.card:ℝ) ≤ exp (u*n) ∧
      ∀ x, good b c A r m q x → (part b x n,part c x n) ∈ S := by
  classical
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨{((q.1:ℝ),(q.2:ℝ))},by simpa using one_le_exp (show 0 ≤ u*m by positivity),?_⟩
    exact fun x hx ↦ mem_singleton.mpr hx.1
  | succ j ih =>
    let n := 2^j*m
    have hm : m ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨W,hw,hv⟩ := h n hm
    obtain ⟨S,hS,hg⟩ := ih
    rw [pow_succ',mul_assoc]
    refine ⟨(S ×ˢ W).image fun p ↦ (p.1.1 + increment b p.2,p.1.2 + increment c p.2),?_,?_⟩
    · refine (Nat.cast_le.mpr card_image_le).trans ?_
      rw [card_product,Nat.cast_mul]
      refine (mul_le_mul hS hw (by positivity) (by positivity)).trans_eq ?_
      rw [← exp_add]
      unfold n
      push_cast; congr 1; ring
    intro x hx
    have hw' := hv x (fun i hi ↦ (hx.2 i (hm.trans hi)).1) (hx.2 n hm).2
    exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hg x hx,hw'⟩,Prod.ext
      (extend b x n) (extend c x n)⟩

end Box.Cover

end RokickiConstant.GapModel
