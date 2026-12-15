/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftFilterTargets

/-! # Enumeration before and after removing nonunits -/

open Filter
namespace RokickiConstant.GapModel

variable {x : ℕ → ℕ} {m k : ℕ} [NeZero m]

lemma late_prime_unit {i : ℕ} (hi : m ≤ i) : (primes i).Coprime m := by
  refine (Nat.prime_nth_prime i).coprime_iff_not_dvd.mpr fun h ↦ ?_
  have := Nat.le_of_dvd (NeZero.pos m) h
  have := Nat.add_two_le_nth_prime i
  omega

lemma exists_alignment {M N : ℕ} {y : ℝ} (hx : wheelOutput M N x y) :
    ∃ k, aligned x m k := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hx.2.2.2.1 m (NeZero.pos _))
  exact ⟨max a m,fun i hi ↦ ⟨ha i (by omega), late_prime_unit (by omega)⟩⟩

omit [NeZero m] in
lemma unit_of_aligned (h : aligned x m k) (i : ℕ) (hi : k ≤ i) : (x i).Coprime m :=
  ((h i hi).1.gcd_eq).trans (h i hi).2

lemma letter_cast (h : ∀ i ≥ k, (x i).Coprime m) (n : ℕ) :
    (letter x m n : ZMod m) = ↑(x (Nat.nth (fun i ↦ (x i).Coprime m) n)) := by
  have hi : (Set.ofPred fun i ↦ (x i).Coprime m).Infinite :=
    Set.infinite_of_forall_exists_gt fun a ↦ ⟨k+a+1,h _ (by omega),by omega⟩
  have hu := Nat.nth_mem_of_infinite hi n
  unfold letter
  dsimp only
  rw [dite_eq_left hu]
  rfl

private lemma le_enumeration {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ n, ∃ j, g j = f n) (n : ℕ) : g n ≤ f n := by
  induction n with
  | zero =>
    obtain ⟨j,hj⟩ := h 0
    exact (hg.monotone (Nat.zero_le j)).trans_eq hj
  | succ n ih =>
    obtain ⟨j,hj⟩ := h (n+1)
    have hj' : n < j := hg.lt_iff_lt.mp (by rw [hj]; exact ih.trans_lt (hf n.lt_succ_self))
    exact (hg.monotone hj').trans_eq hj

lemma prime_letter (n : ℕ) : letter primes m n = coprimePrimeUnit m n := by
  let p := fun i ↦ (primes i).Coprime m
  have hi : (Set.ofPred p).Infinite :=
    Set.infinite_of_forall_exists_gt fun a ↦ ⟨m+a+1,late_prime_unit (m := m) (by omega),by omega⟩
  have hf := primes_mono.comp (Nat.nth_strictMono hi)
  have hg := coprimePrime_strictMono (NeZero.ne m)
  have hfg : ∀ i, ∃ j, coprimePrime m j = primes (Nat.nth p i) := by
    intro i
    let r := primes (Nat.nth p i)
    have hr : r.Prime ∧ r.Coprime m := ⟨Nat.prime_nth_prime _,Nat.nth_mem_of_infinite hi i⟩
    exact ⟨Nat.count (fun t ↦ t.Prime ∧ t.Coprime m) r,
      Nat.nth_count (p := fun t ↦ t.Prime ∧ t.Coprime m) hr⟩
  have hgf : ∀ i, ∃ j, primes (Nat.nth p j) = coprimePrime m i := by
    intro i
    let r := Nat.count Nat.Prime (coprimePrime m i)
    have hr : primes r = coprimePrime m i := Nat.nth_count (prime_coprimePrime (NeZero.ne m) _)
    have hp : p r := by simpa only [p,hr] using coprime_coprimePrime (NeZero.ne m) i
    exact ⟨Nat.count p r,by rw [Nat.nth_count hp,hr]⟩
  apply Units.ext
  rw [letter_cast (k := m) (fun _ h ↦ late_prime_unit h),coe_coprimePrimeUnit]
  exact congrArg (Nat.cast : ℕ → ZMod m)
    (le_antisymm (le_enumeration hg hf hgf n) (le_enumeration hf hg hfg n))

lemma kept_succ (x : ℕ → ℕ) (m k : ℕ) :
    kept x m (k+1) = kept x m k + if (x k).Coprime m then 1 else 0 :=
  Nat.count_succ _ _

lemma letter_tail (h : ∀ i ≥ k, (x i).Coprime m) (n : ℕ) :
    (letter x m (n+kept x m k) : ZMod m) = ↑(x (n+k)) := by
  have he : n + kept x m k = kept x m (n+k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_right_comm n 1 k,kept_succ,ite_eq_left (h _ (by omega)),← ih]
      omega
  rw [letter_cast h,he]
  unfold kept
  rw [Nat.nth_count (p := fun i ↦ (x i).Coprime m) (h (n+k) (by omega))]

end RokickiConstant.GapModel
