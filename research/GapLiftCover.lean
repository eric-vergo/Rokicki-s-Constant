/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftShell

/-! # Dyadic covers of possible readings with a common start of regularity -/

open Filter Finset Real Topology
namespace RokickiConstant.GapModel.LiftCount
open ErdosPrimeSeries

noncomputable def delta (x : ℕ → ℕ) (i : ℕ) := term x i - term primes i
noncomputable def partialRead (x : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, delta x i

theorem prefix_rat (x : ℕ → ℕ) (n : ℕ) : ∃ r : ℚ, partialRead x n = r := by
  refine ⟨∑ i ∈ range n, ((x i : ℚ) - primes i) / 2^(i+1),?_⟩
  simp [partialRead,delta,term,sub_div]

private theorem term_bound {A : ℝ} {x : ℕ → ℕ} {i : ℕ} (ha : 0 ≤ A)
    (h : near A x i) : |delta x i| ≤ A * (i+1)/2^i - A * (i+1+1)/2^(i+1) := by
  rw [delta,term,term,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(i+1))]
  refine (div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg i)) ha))
    (by positivity)).trans_eq ?_
  rw [pow_succ]; field_simp; ring

theorem tail_bound {A : ℝ} {x : ℕ → ℕ} {n : ℕ} {y : ℝ} (ha : 0 ≤ A)
    (h : ∀ i ≥ n, near A x i) (hx : HasSum (term x) y) :
    |y - primeSeries - partialRead x n| ≤ A * (n+1)/2^n := by
  have hp : HasSum (term primes) primeSeries := summable_primeSeries.hasSum
  have ht : Tendsto (partialRead x) atTop (𝓝 (y-primeSeries)) :=
    (hx.sub hp).tendsto_sum_nat
  apply le_of_tendsto ((ht.sub_const (partialRead x n)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  change |partialRead x m - partialRead x n| ≤ _
  unfold partialRead
  rw [← sum_Ico_eq_sub _ hm]
  apply (abs_sum_le_sum_abs ..).trans
  let f (i : ℕ) := A * (i+1)/2^i
  have hb : ∑ i ∈ Ico n m, |delta x i| ≤ ∑ i ∈ Ico n m, (f i - f (i+1)) := by
    refine sum_le_sum fun i hi ↦ ?_
    simpa only [f,Nat.cast_add,Nat.cast_one] using term_bound ha (h i (mem_Ico.mp hi).1)
  rw [sum_Ico_eq_sub (fun i ↦ f i - f (i+1)) hm, sum_range_sub' f, sum_range_sub' f, sub_sub_sub_cancel_left] at hb
  exact hb.trans (sub_le_self _ (by unfold f; positivity))

def regular (A c : ℝ) (m : ℕ) (q : ℚ) (x : ℕ → ℕ) : Prop :=
  partialRead x m = q ∧ ∀ i ≥ m, near A x i ∧ few c x i

def slice (A c : ℝ) (m : ℕ) (q : ℚ) :=
  {y | ∃ x, regular A c m q x ∧ HasSum (term x) y}

def shellBound (A c b : ℝ) (n : ℕ) : Prop :=
  ∃ W : Finset (Fin n → ℕ), (W.card:ℝ) ≤ exp (b*n) ∧
    ∀ x, (∀ i ≥ n, near A x i) → few c x n → (fun i : Fin n ↦ x (n+i)) ∈ W

private theorem double_prefix {A c b : ℝ} {m n : ℕ} {q : ℚ} (hm : m ≤ n)
    (hs : shellBound A c b n) (S : Finset ℝ) (hc : (S.card:ℝ) ≤ exp (b*n))
    (hu : ∀ x, regular A c m q x → partialRead x n ∈ S) :
    ∃ T : Finset ℝ, (T.card:ℝ) ≤ exp (b*((2*n:ℕ):ℝ)) ∧
      ∀ x, regular A c m q x → partialRead x (2*n) ∈ T := by
  classical
  obtain ⟨W,hw,hv⟩ := hs
  let F (v : Fin n → ℕ) :=
    ∑ i : Fin n, ((v i : ℝ) / 2^(n+i.val+1) - term primes (n+i))
  refine ⟨(S ×ˢ W).image fun p ↦ p.1 + F p.2,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    refine (mul_le_mul hc hw (by positivity) (by positivity)).trans_eq ?_
    rw [← exp_add]; push_cast; congr 1; ring
  intro x hx
  have hw' := hv x (fun i hi ↦ (hx.2 i (hm.trans hi)).1) (hx.2 n hm).2
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hu x hx,hw'⟩,?_⟩
  have hF : F (fun i ↦ x (n+i.val)) = ∑ i ∈ Ico n (2*n), delta x i := by
    rw [sum_Ico_eq_sum_range,show 2*n-n=n by omega,← Fin.sum_univ_eq_sum_range]
    rfl
  change partialRead x n + F _ = _
  rw [hF]
  exact sum_range_add_sum_Ico _ (by omega)

theorem prefixes {A c b : ℝ} {m : ℕ} (hb : 0 ≤ b)
    (h : ∀ i ≥ m, shellBound A c b i) (q : ℚ) (j : ℕ) :
    let n := 2^j*m
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ exp (b*n) ∧
      ∀ x, regular A c m q x → partialRead x n ∈ S := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨{(q:ℝ)},by simpa using one_le_exp (show 0 ≤ b*m by positivity),?_⟩
    exact fun x hx ↦ mem_singleton.mpr hx.1
  | succ j ih =>
    have hm : m ≤ 2^j*m := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc]
    obtain ⟨S,hc,hu⟩ := ih
    exact double_prefix hm (h _ hm) S hc hu

end RokickiConstant.GapModel.LiftCount
