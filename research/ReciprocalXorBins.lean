/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ReciprocalXorTargets

/-! # A lower bound on squared sign correlations in one physical partition -/

open Finset
namespace RokickiConstant.ReciprocalXor

noncomputable def gram (v : ℕ → ℕ → ℝ) (L m n : ℕ) : ℝ :=
  (∑ i ∈ range L, v m i * v n i) ^ 2

private theorem transpose (v : ℕ → ℕ → ℝ) (F : Finset ℕ) (L : ℕ) :
    (∑ n ∈ F, ∑ m ∈ F, gram v L m n) =
      ∑ i ∈ range L, ∑ j ∈ range L, (∑ m ∈ F, v m i * v m j) ^ 2 := by
  simp only [gram,sq,sum_mul,mul_sum]
  rw [sum_comm (s := F) (t := F)]
  simp_rw [sum_comm (s := F) (t := range L)]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ by ring

private theorem gram_lower (v : ℕ → ℕ → ℝ) (F : Finset ℕ) (L : ℕ)
    (hv : ∀ m ∈ F, ∀ i < L, v m i ^ 2 = 1) :
    (L:ℝ) * F.card ^ 2 ≤ ∑ n ∈ F, ∑ m ∈ F, gram v L m n := by
  rw [transpose]
  have e (i : ℕ) (hi : i ∈ range L) : ∑ m ∈ F, v m i * v m i = (F.card:ℝ) := by
    simpa using sum_congr (f := fun m ↦ v m i * v m i) (g := fun _ ↦ (1:ℝ))
      (rfl : F = F) fun m hm ↦ by rw [← sq, hv m hm i (mem_range.mp hi)]
  suffices ∑ _i ∈ range L, (F.card:ℝ)^2 ≤
      ∑ i ∈ range L, ∑ j ∈ range L, (∑ m ∈ F, v m i * v m j) ^ 2 by simpa using this
  refine sum_le_sum fun i hi ↦ ?_
  rw [← e i hi]
  exact single_le_sum (f := fun j ↦ (∑ m ∈ F, v m i * v m j)^2)
    (fun _ _ ↦ sq_nonneg _) hi

private theorem order_pairs (f : ℕ → ℕ → ℝ) (hs : ∀ m n, f m n = f n m) (N : ℕ) :
    (∑ n ∈ range N, ∑ m ∈ range N, f m n) =
      2*(∑ n ∈ range N, ∑ m ∈ range n, f m n) + ∑ m ∈ range N, f m m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ (f := fun n ↦ ∑ m ∈ range n, f m n),
      sum_range_succ (f := fun m ↦ f m m)]
    simp only [sum_range_succ,sum_add_distrib]
    rw [ih,show ∑ n ∈ range N, f N n = ∑ n ∈ range N, f n N from
      sum_congr rfl fun n _ ↦ hs N n]
    ring

noncomputable def together (v : ℕ → ℕ → ℝ) (L : ℕ) (b : ℕ → ℕ) (m n : ℕ) : ℝ :=
  if b m = b n then gram v L m n else 0

private theorem bins_lower (v : ℕ → ℕ → ℝ) (L N K : ℕ) (b : ℕ → ℕ)
    (hb : ∀ m < N, b m < K) (hv : ∀ m < N, ∀ i < L, v m i ^ 2 = 1) :
    (N:ℝ)^2 * L ≤ K * (2*(∑ n ∈ range N, ∑ m ∈ range n, together v L b m n) + N * (L:ℝ)^2) := by
  let F j := (range N).filter (fun m ↦ b m = j)
  have hc : ∑ j ∈ range K, ((F j).card:ℝ) = N := by
    simp only [F,← sum_boole]
    rw [sum_comm]
    have he (m : ℕ) (hm : m ∈ range N) :
        (∑ j ∈ range K, if b m = j then (1:ℝ) else 0) = 1 := by
      simp [hb m (mem_range.mp hm)]
    simpa using sum_congr rfl he
  have ht := sq_sum_le_card_mul_sum_sq (s := range K) (f := fun j ↦ ((F j).card:ℝ))
  rw [hc,card_range] at ht
  have hu : (∑ j ∈ range K, ∑ n ∈ F j, ∑ m ∈ F j, gram v L m n) =
      ∑ n ∈ range N, ∑ m ∈ range N, together v L b m n := by
    simp only [F,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [sum_ite_eq_of_mem _ _ _ (mem_range.mpr (hb n (mem_range.mp hn)))]
    rfl
  have hs (m n : ℕ) : together v L b m n = together v L b n m := by
    simp only [together,gram,eq_comm (a := b m) (b := b n)]
    simp_rw [mul_comm (v n _)]
  have hd : (∑ m ∈ range N, together v L b m m) = N * (L:ℝ)^2 := by
    suffices (∑ m ∈ range N, together v L b m m) = ∑ _m ∈ range N, (L:ℝ)^2 by simpa
    refine sum_congr rfl fun m hm ↦ ?_
    simp only [together,ite_true,gram,← sq]
    have e := sum_congr (s₁ := range L) (f := fun i ↦ v m i ^ 2) (g := fun _ ↦ (1:ℝ))
      rfl fun i hi ↦ hv m (mem_range.mp hm) i (mem_range.mp hi)
    rw [e]
    simp
  rw [order_pairs _ hs,hd] at hu
  refine (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L)).trans ?_
  rw [mul_assoc,mul_comm _ (L:ℝ),mul_sum,← hu]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ gram_lower v (F j) L
    (fun m hm ↦ hv m (mem_range.mp (mem_filter.mp hm).1))) (by positivity)

def bin (p : ℕ → ℕ) (L M m : ℕ) : ℕ := p m / (32*M*L)

/-- Use bins of width 32ML, then remove the known diagonal. -/
theorem scale_lower (p : ℕ → ℕ) (v : ℕ → ℕ → ℝ) {N L M : ℕ}
    (hl : 0 < L) (hm : 4 * L ≤ M) (hn : M ≤ N)
    (hp : ∀ m < N, p m ≤ 32 * N * L) (hv : ∀ m < N, ∀ i < L, v m i ^ 2 = 1) :
    (N:ℝ) * L / 8 ≤
      (∑ n ∈ range N, ∑ m ∈ range n, together v L (bin p L M) m n) / M := by
  let K := N/M+1
  have hm' : 0 < M := by omega
  have hn' : 0 < N := by omega
  have hk : K*M ≤ 2*N := by
    unfold K
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self N M
    omega
  have hb (m : ℕ) (h : m < N) : bin p L M m < K := by
    rw [bin,Nat.div_lt_iff_lt_mul (by positivity)]
    have hw : N < K*M := (Nat.div_lt_iff_lt_mul hm').mp (Nat.lt_succ_self _)
    exact (hp m h).trans_lt ((Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hw (by decide : 0 < 32)) hl).trans_eq (by ring))
  let A := ∑ n ∈ range N, ∑ m ∈ range n, together v L (bin p L M) m n
  have ha : 0 ≤ A := by
    apply sum_nonneg
    intro n _
    apply sum_nonneg
    intro m _
    unfold together gram
    split <;> positivity
  have h₁ := mul_le_mul_of_nonneg_left (bins_lower v L N K _ hb hv) (Nat.cast_nonneg M)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (M:ℝ) * K ≤ 2*N by rw [mul_comm]; exact_mod_cast hk)
    (show 0 ≤ 2*A + N*(L:ℝ)^2 by positivity)
  rw [← mul_assoc (M:ℝ) (K:ℝ)] at h₁
  have h₃ : (M:ℝ)*(N*L) ≤ 2*(2*A+N*(L:ℝ)^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    change _ ≤ (M:ℝ)*K*(2*A+N*(L:ℝ)^2) at h₁
    linarith only [h₁,h₂]
  rw [le_div_iff₀ (by positivity)]
  have h₄ := mul_le_mul_of_nonneg_right (show 4*(L:ℝ) ≤ M by exact_mod_cast hm)
    (show 0 ≤ (N:ℝ)*L by positivity)
  change (N:ℝ) * L / 8 * M ≤ A
  linarith only [h₃,h₄]

end RokickiConstant.ReciprocalXor

#print axioms RokickiConstant.ReciprocalXor.scale_lower
