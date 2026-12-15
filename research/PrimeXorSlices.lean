/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorExpansion
import research.PrimeXorMoving

/-! # Separating the prime XOR score by lag and word length -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor

noncomputable def mass (N k : ℕ) : ℝ :=
  (∑ m ∈ range (N-(k+1)), weight N m (m+(k+1))) / N

noncomputable def part (N k r : ℕ) : ℝ :=
  (∑ m ∈ range (N-(k+1)), weight N m (m+(k+1)) *
    (collision (depth N) m (m+(k+1)) r - (1/2:ℝ)^r)) / N

noncomputable def slice (N k : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (depth N), (1/2:ℝ)^r * part N k r

private theorem diagonals (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ k ∈ range N, ∑ m ∈ range (N-(k+1)), g m (m+(k+1)) =
    ∑ n ∈ range N, ∑ m ∈ range n, g m n := by
  rw [sum_sigma' (σ := fun _ ↦ ℕ),sum_sigma' (σ := fun _ ↦ ℕ)]
  refine sum_bij (fun x _ ↦ ⟨x.2+(x.1+1),x.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k,m⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨k,m⟩ _ ⟨l,n⟩ _ he
    obtain rfl : m = n := congrArg (fun x ↦ x.2) he
    have h : m+(k+1)=m+(l+1) := congrArg Sigma.fst he
    rw [show k=l by omega]
  · rintro ⟨n,m⟩ h
    simp only [mem_sigma,mem_range] at h
    refine ⟨⟨n-m-1,m⟩,by simp only [mem_sigma,mem_range]; omega,?_⟩
    change (⟨m+(n-m-1+1),m⟩ : Σ _ : ℕ, ℕ) = _
    rw [show m+(n-m-1+1)=n by omega]

theorem score_eq (N : ℕ) : score N = ∑ k ∈ range N, slice N k := by
  let g (m n : ℕ) := weight N m n *
    ∑ r ∈ Ioc 0 (depth N), (1/2:ℝ)^r * (collision (depth N) m n r - (1/2:ℝ)^r)
  change (∑ n ∈ range N, ∑ m ∈ range n, g m n) / N = _
  rw [← diagonals, sum_div]
  apply sum_congr rfl
  intro k _
  simp only [slice,part,g,mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun r _ ↦ sum_congr rfl fun m _ ↦ by ring

theorem weight_pos (N m n : ℕ) : 0 < weight N m n := by unfold weight; positivity

theorem weight_le_one (N m n : ℕ) : weight N m n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem mass_le_one (N k : ℕ) : mass N k ≤ 1 := by
  have hs : ∑ m ∈ range (N-(k+1)), weight N m (m+(k+1)) ≤ N :=
    (sum_le_sum fun m _ ↦ weight_le_one N m (m+(k+1))).trans (by
      simp)
  exact (div_le_div_of_nonneg_right hs (by positivity)).trans (div_self_le_one _)

theorem part_nonneg (N k r : ℕ) : 0 ≤ part N k r := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro m _
  rw [signExpansion_proof _ _ _ _ (depth_pos N)]
  exact mul_nonneg (weight_pos _ _ _).le (by positivity)

private theorem collision_le_one (m n L r : ℕ) (hl : 0 < L) : collision L m n r ≤ 1 := by
  rw [collision,div_le_iff₀ (by positivity),one_mul]
  have h (i j : ℕ) : (if word m n i r = word m n j r then (1:ℝ) else 0) ≤ 1 := by
    split <;> norm_num
  exact (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i j).trans_eq (by simp [sq])

theorem part_le_mass (N k r : ℕ) : part N k r ≤ mass N k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro m _
  exact mul_le_of_le_one_right (weight_pos _ _ _).le
    ((sub_le_self _ (by positivity)).trans (collision_le_one _ _ _ _ (depth_pos N)))

theorem slice_nonneg (N k : ℕ) : 0 ≤ slice N k :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (part_nonneg _ _ _)

theorem geom_interval (a b : ℕ) (h : a ≤ b) :
    (∑ r ∈ Ioc a b, (1/2:ℝ)^r) ≤ (1/2:ℝ)^a := by
  have he : ∑ r ∈ Ioc a b, (1/2:ℝ)^r = (1/2:ℝ)^a - (1/2:ℝ)^b := by
    induction b,h using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [sum_Ioc_succ_top h,ih,pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem slice_le_mass (N k : ℕ) : slice N k ≤ mass N k := by
  have hh := (part_nonneg N k 1).trans (part_le_mass N k 1)
  refine (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (part_le_mass N k r)
    (show 0 ≤ (1/2:ℝ)^r by positivity)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hh ((geom_interval 0 _ (Nat.zero_le _)).trans_eq (pow_zero _))

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.score_eq
