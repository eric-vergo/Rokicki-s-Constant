/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BaseGridEscapeTargets
import research.FixedGridLoss
import research.CrossBaseRunGrowth

/-! # Separating integer-base prime-digit readings from fixed grids -/

open Filter Real Topology
namespace RokickiConstant.Stammer

private theorem normalized_digit_lt {B d : ℕ} (hb : 2 ≤ B) (hd : d ≤ 1) : (B-1)*d < B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;> simp <;> omega

private theorem base_word_bound {B : ℕ} (hb : 2≤B) {d : ℕ → ℕ} (hd : ∀ k, d k < B)
    {q N s L : ℕ} (hq : 0<q) (hL : 2*q ≤ B^L) (hz : ∀ i<L, d (N+s+i)=0)
    (ho : 1≤d (N+s+L)) (a : ℤ) :
    1/(B:ℝ)^(N+s+L+1) ≤ |(∑' k, (d k:ℝ)/(B:ℝ)^(k+1))-a/((q:ℝ)*(B:ℝ)^N)| := by
  let x := ∑' k, (d k:ℝ)/(B:ℝ)^(k+1)
  let u := expansionTail B d (N+s)
  let P : ℤ := ∑ j ∈ Finset.range (N+s), (d j:ℤ)*(B:ℤ)^(N+s-1-j)
  have hprefix : (B:ℝ)^(N+s)*x-u=P := by
    dsimp [x,u,P]
    push_cast
    exact pow_mul_tsum_sub_expansionTail hb hd _
  have hB : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have hBnat : 0<B := by omega
  have hu : 1/(B:ℝ)^(L+1) ≤ u := by
    have ht := (summable_expansionTail hb hd (N+s)).le_tsum L (fun i _ ↦ by positivity)
    exact (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr ho) (by positivity)).trans ht
  have hv : u ≤ 1/(B:ℝ)^L := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, ← CrossBase.expansionTail_add_of_forall_eq_zero hb hd hz]
    exact (expansionTail_mem_Icc hb hd _).2
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hL' : 2 * (q : ℝ) ≤ (B:ℝ) ^ L := by exact_mod_cast hL
  have hsmall : u ≤ 1 / (2 * (q : ℝ)) :=
    hv.trans (one_div_le_one_div_of_le (by positivity) hL')
  let k : ℤ := q * P - (B:ℤ) ^ s * a
  have hsep : u ≤ |(k : ℝ) / q + u| := by
    rcases le_or_gt 0 k with hk | hk
    · have hk' : 0 ≤ (k : ℝ) / q := div_nonneg (by exact_mod_cast hk) hqr.le
      exact (by linarith : u ≤ (k : ℝ) / q + u).trans (le_abs_self _)
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have h' := div_le_div_of_nonneg_right hk' hqr.le
      rw [neg_div] at h'
      have h2 : 2 * (1 / (2 * (q : ℝ))) = 1 / q := by field_simp
      exact (by linarith : u ≤ -((k : ℝ) / q + u)).trans (neg_le_abs _)
  have he : x - a / (q * (B:ℝ) ^ N) = ((k : ℝ) / q + u) / (B:ℝ) ^ (N + s) := by
    apply (eq_div_iff (by positivity)).2
    dsimp [k]
    push_cast
    rw [sub_mul, ← hprefix, pow_add]
    field_simp
    ring
  change _ ≤ |x - a / (q * (B:ℝ) ^ N)|
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B:ℝ) ^ (N + s))]
  calc
    _ = (1 / (B:ℝ) ^ (L + 1)) / (B:ℝ) ^ (N + s) := by
      rw [div_div, ← pow_add]
      congr 2
      omega
    _ ≤ _ := div_le_div_of_nonneg_right (hu.trans hsep) (by positivity)


private theorem base_ordered_bound {B : ℕ} (hb : 2≤B) {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1)
    {n u v L q : ℕ} (hq : 0<q) (hL : 2*q ≤ B^L) (huv : u ≤ v)
    (hz : ∀ i < L, d (n+u+i) = 0) (ho : d (n+v) = 1) (a : ℤ) :
    1 / (B:ℝ)^(n+v+1) ≤ |(∑' k, (((B-1)*d k:ℕ):ℝ)/(B:ℝ)^(k+1)) - a/((q:ℝ)*(B:ℝ)^n)| := by
  classical
  have he : ∃ j, d (n+u+j) = 1 := ⟨v-u,by rwa [show n+u+(v-u)=n+v by omega]⟩
  let j := Nat.find he
  have hj : d (n+u+j) = 1 := Nat.find_spec he
  have hjv : j ≤ v-u := Nat.find_min' he (by rwa [show n+u+(v-u)=n+v by omega])
  have hjL : L ≤ j := by by_contra! h; have := hz j h; omega
  let s := u+(j-L)
  have hs : n+s+L = n+u+j := by dsimp [s]; omega
  have hzero (i) (hi : i < L) : d (n+s+i) = 0 := by
    have hm := Nat.find_min he (show j-L+i < j by omega)
    have hi' : n+s+i = n+u+(j-L+i) := by dsimp [s]; omega
    rw [hi']
    have := hd (n+u+(j-L+i))
    omega
  exact (one_div_pow_le_one_div_pow_of_le (show (1:ℝ)≤B by exact_mod_cast (show 1≤B by omega))
    (by omega : n+s+L+1 ≤ n+v+1)).trans (base_word_bound hb (fun j ↦ normalized_digit_lt hb (hd j)) hq hL (fun i hi ↦ by simp [hzero i hi]) (by rw [hs,hj]; simp; omega) a)


private noncomputable def normalizedReading (B : ℕ) (d : ℕ → ℕ) : ℝ :=
  ∑' k, (((B-1)*d k:ℕ):ℝ)/(B:ℝ)^(k+1)

private theorem normalized_complement {B : ℕ} (hb : 2≤B) {d : ℕ → ℕ} (hd : ∀ j, d j≤1) :
    normalizedReading B d + normalizedReading B (fun i ↦ 1-d i) = 1 := by
  have hs (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) := summable_expansionTail hb
    (fun i ↦ normalized_digit_lt hb (hf i)) 0
  have h := (hs d hd).tsum_add (hs (fun i ↦ 1-d i) (fun i ↦ Nat.sub_le _ _))
  simp only [Nat.zero_add] at h
  rw [normalizedReading,normalizedReading,← h]
  have hc := (expansionTail_eq_one_iff (b:=B) (d:=fun _ ↦ B-1) hb (by intro i; omega)
    (n:=0)).2 (fun _ ↦ rfl)
  rw [← hc,expansionTail]
  apply tsum_congr fun i ↦ ?_
  rw [← add_div,← Nat.cast_add,← Nat.mul_add,Nat.add_sub_of_le (hd i),Nat.mul_one]

/-- Two opposite runs bound the error uniformly after scaling the reading by b−1,
which sends the complement stream to one minus the original reading. -/
theorem base_grid_bound_of_two_runs {B n s t L q : ℕ} (hb : 2 ≤ B) (hq : 0 < q)
    (hL : 2*q ≤ B^L) (hpos : 0<L) (hz : ∀ i<L, rokickiDigit (n+s+i)=0)
    (ho : ∀ i<L, rokickiDigit (n+t+i)=1) (a : ℤ) :
    1/(B:ℝ)^(n+max s t+1) ≤ ((B:ℝ)-1)*|rokickiConstantBase B-a/((q:ℝ)*(B:ℝ)^n)| := by
  have hB : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  let A := ((B:ℤ)-1)*a
  let Q := (q:ℝ)*(B:ℝ)^n
  have hnorm : normalizedReading B rokickiDigit = ((B:ℝ)-1)*rokickiConstantBase B := by
    rw [normalizedReading,rokickiConstantBase,← tsum_mul_left]
    apply tsum_congr fun i ↦ ?_
    simp [Nat.cast_sub (by omega : 1≤B),mul_div_assoc]
  have hEq : |normalizedReading B rokickiDigit - (A:ℝ)/Q| =
      ((B:ℝ)-1)*|rokickiConstantBase B-a/Q| := by
    rw [hnorm]
    dsimp [A]
    push_cast
    rw [mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (by exact_mod_cast (show 0≤(B:ℤ)-1 by omega))]
  change _ ≤ ((B:ℝ)-1)*|rokickiConstantBase B-a/Q|
  rw [← hEq]
  rcases le_total s t with h | h
  · rw [max_eq_right h]
    exact base_ordered_bound hb rokickiDigit_le_one hq hL h hz (by simpa using ho 0 hpos) A
  · rw [max_eq_left h]
    let d := fun i ↦ 1-rokickiDigit i
    have hh := base_ordered_bound (n:=n) (d:=d) hb (fun i ↦ Nat.sub_le _ _) hq hL h
      (fun i hi ↦ by simp [d,ho i hi]) (by simp [d,show rokickiDigit (n+s)=0 by simpa using hz 0 hpos])
      ((q:ℤ)*(B:ℤ)^n-A)
    change _ ≤ |normalizedReading B d - (((q:ℤ)*(B:ℤ)^n-A : ℤ):ℝ)/Q| at hh
    have hc := normalized_complement hb rokickiDigit_le_one
    have hd : normalizedReading B d - (((q:ℤ)*(B:ℤ)^n-A : ℤ):ℝ)/Q =
        -(normalizedReading B rokickiDigit - (A:ℝ)/Q) := by
      dsimp only [Q,d]
      push_cast
      field_simp
      linear_combination ((q:ℝ)*(B:ℝ)^n)*hc
    rwa [hd,abs_neg] at hh

/-- The analytic input is used only to locate the two opposite runs. -/
theorem eventually_base_grid_bound_primeCounting (hr : dyadicPrimeRunLaw) {B q L : ℕ} (hb : 2≤B)
    (hq : 0<q) (hL : 2*q ≤ B^L) (hp : 0<L) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, 1 / (B:ℝ)^((2*oddPrime n).primeCounting) ≤
      ((B:ℝ)-1)*|rokickiConstantBase B - a/((q:ℝ)*(B:ℝ)^n)| := by
  obtain ⟨C,h⟩ := hr L hp
  filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually (h 4 (by decide) 1 (by decide)),
    oddPrime_strictMono.tendsto_atTop.eventually (h 4 (by decide) 3 (by decide))] with n hz ho a
  obtain ⟨rz,hz⟩ := hz
  obtain ⟨ro,ho⟩ := ho
  obtain ⟨s,hs,hs₀⟩ := run_indices_of_prime_window hp (by decide : 0≤1) ⟨rz,fun j hj ↦
    ⟨(hz j hj).1,(hz j hj).2.1,(hz j hj).2.2.2⟩⟩
  obtain ⟨t,ht,ht₁⟩ := run_indices_of_prime_window hp (by decide : 1≤1) ⟨ro,fun j hj ↦
    ⟨(ho j hj).1,(ho j hj).2.1,(ho j hj).2.2.2⟩⟩
  exact (one_div_pow_le_one_div_pow_of_le (by exact_mod_cast (show 1≤B by omega) : (1:ℝ)≤B) (by omega :
    n+max s t+1 ≤ (2*oddPrime n).primeCounting)).trans (base_grid_bound_of_two_runs hb hq hL hp hs₀ ht₁ a)

/-- No fixed multiple of the base-power grids admits late quadratic-quality approximants. -/
theorem baseGridQuadraticLaw_of_deficit {B : ℕ} (hb : 2≤B) (hr : dyadicPrimeRunLaw)
    (hd : Tendsto (fun x : ℕ ↦ 2*(x.primeCounting:ℝ)-(2*x).primeCounting) atTop atTop) :
    baseGridQuadraticLaw B := by
  intro q hq K hK
  have hb' : (1:ℝ)<B := by exact_mod_cast (show 1<B by omega)
  have hp : 0<(B:ℝ)-1 := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hb').eventually_gt_atTop (((B:ℝ)-1)*K))
  have hcut := (hd.comp oddPrime_strictMono.tendsto_atTop).eventually_ge_atTop ((M:ℝ)+4)
  have hsize : 2*q ≤ B^(2*q) := (show 2*q < 2^(2*q) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left hb _)
  filter_upwards [hcut,eventually_base_grid_bound_primeCounting hr hb hq hsize (by omega)] with n hn he a
  let c := (2*oddPrime n).primeCounting
  change (M:ℝ)+4 ≤ 2*((oddPrime n).primeCounting:ℝ)-(c:ℝ) at hn
  rw [primeCounting_oddPrime,Nat.cast_add,Nat.cast_ofNat] at hn
  have hle : M+c ≤ n+n := by exact_mod_cast (show (M:ℝ)+c ≤ n+n by linarith)
  have hpow := pow_le_pow_right₀ hb'.le hle
  rw [pow_add,pow_add] at hpow
  have hpre := (mul_lt_mul_of_pos_right (hM M le_rfl) (pow_pos (by linarith : (0:ℝ)<B) c)).trans_le hpow
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hden : (B:ℝ)^n ≤ (q:ℝ)*(B:ℝ)^n := le_mul_of_one_le_left (by positivity) hq'
  have hsmall : ((B:ℝ)-1)*K/((q:ℝ)*(B:ℝ)^n)^2 < 1/(B:ℝ)^c := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_left (mul_pos hp hK).le
      (by positivity) (pow_le_pow_left₀ (by positivity) hden 2))
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    simpa [pow_two] using hpre
  rw [mul_div_assoc] at hsmall
  exact (mul_lt_mul_iff_right₀ hp).mp (hsmall.trans_le (he a))

end RokickiConstant.Stammer
