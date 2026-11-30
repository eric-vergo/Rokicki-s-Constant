/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicPrimeRuns
import Util.MaynardTao.BFT.Result

/-! # Consecutive prime residues in every sufficiently late dyadic interval

The local BFT dependency supplies positive sieve excess on `[X,2X)`, and a modulus
which assigns a prime divisor to every undesired offset. We retain the upper endpoint
when passing from a successful sieve parameter to consecutive prime indices.
-/

open Filter Finset MaynardBFT BoundedGaps.Maynard Erdos6.Maynard

namespace RokickiConstant.Stammer

private theorem isolated_offsets {H : Finset ℕ} {q b M : ℕ} :
    ∀ᶠ X : ℕ in atTop, ∀ n v : ℕ, X ≤ n → n ≡ v [MOD progressionModulus q X] →
      ResidueData H q b M X v → ∀ i ∈ badOffsets H M, ¬ (n+i).Prime := by
  obtain ⟨K, hK⟩ := assignedPrime_le_cutoff_eventually H M
  filter_upwards [tendsto_shifted_tripleLogCutoff.eventually_ge_atTop K,
    eventually_gt_atTop ((badOffsets H M).sup (assignedPrime M))] with X hx hlarge
  intro n v hn hv hr i hi hp
  let l := assignedPrime M i
  have hl := assignedPrime_prime M i
  have hdiv : l ∣ progressionModulus q X :=
    (hl.dvd_primorial_iff.mpr (hK _ hx i hi)).trans (Nat.dvd_mul_left _ _)
  have hlp : l ∣ n+i := ((hv.add_right i).dvd_iff hdiv).mpr (hr.2.2 i hi)
  have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
  have hlt : l < n := (lt_of_le_of_lt (Finset.le_sup hi) hlarge).trans_le hn
  omega

private theorem admissible_translate {H : Finset ℕ} (hH : BoundedGaps.IsAdmissible H) (a : ℕ) :
    BoundedGaps.IsAdmissible (H.image (a+·)) := by
  rw [BoundedGaps.isAdmissible_iff_avoids_residue] at *
  intro p hp
  obtain ⟨r,hr,hrH⟩ := hH p hp
  refine ⟨(a+r)%p,Nat.mod_lt _ hp.pos,?_⟩
  intro i hi he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hm : a+j ≡ a+r [MOD p] := he
  have hjr := hm.add_left_cancel' a
  exact hrH j hj (Eq.trans hjr (Nat.mod_eq_of_lt hr))

/-- Closed specialization of the localized sieve and the isolation modulus. -/
theorem dyadicPrimeRunLaw_proof : dyadicPrimeRunLaw := by
  intro m hm
  let par : Sieve.Parameters := Sieve.parametersOfLength m hm
  let K := Sieve.largeK (P := par)
  refine ⟨2^K, fun q hq b hb ↦ ?_⟩
  let A := q * 2^K
  let H := (powerTuple K q).image (A+·)
  have hinj : Function.Injective (A+·) := fun _ _ he ↦ Nat.add_left_cancel he
  have hcard : H.card = K := by
    exact (card_image_of_injective _ hinj).trans (powerTuple_card K hq)
  let T : Sieve.ShiftTuple (P := par) := ⟨H,hcard⟩
  let M := 2*A
  let v := isolationResidue H q b M
  have hA : q ≤ A := Nat.le_mul_of_pos_right q (pow_pos (by decide) _)
  have hM : q ≤ M := by dsimp [M]; omega
  have hh {i} (hi : i ∈ H) : A ≤ i ∧ i ≤ M := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have ht : j ≤ A := powerTuple_le_span hj
    dsimp [M]
    omega
  have hd (i) (hi : i ∈ H) : q ∣ i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact dvd_add (dvd_mul_right q _) (powerTuple_divisible hj)
  have hres := eventually_isolationResidue_data hq hb
    (admissible_translate (powerTuple_admissible K q) A) hd (fun _ hi ↦ (hh hi).2) hM
  have hp := Sieve.eventually_progression_excess_pos (P := par) (T := T) hq v
    (hres.mono fun _ h ↦ h.2.1) (Nat.cast_nonneg (m-1))
    (show 1024*((m-1 : ℕ) : ℝ) ≤ 1024*(m : ℝ) by gcongr; exact_mod_cast Nat.sub_le m 1)
  have he := hp.and (hres.and (isolated_offsets (H := H) (q := q) (b := b) (M := M)))
  filter_upwards [(tendsto_sub_atTop_nat A).eventually he, eventually_ge_atTop A] with X hall hAX
  obtain ⟨hx,hdata,hiso⟩ := hall
  obtain ⟨n,hn,hcount,hmod⟩ := prime_shifts_in_residue_of_excess_pos hx
  obtain ⟨hX,hn₂⟩ := mem_Ico.mp hn
  have hcount' := interval_prime_count_ge_of_shiftCount (fun i hi ↦ lt_of_lt_of_le hq (hA.trans (hh hi).1)) (fun _ hi ↦ (hh hi).2) hcount
  let r := Nat.count Nat.Prime (n+1)
  have member (j : ℕ) (hj : j < m) : ∃ i ∈ H, Nat.nth Nat.Prime (r+j) = n+i := by
    let p := Nat.nth Nat.Prime (Nat.count Nat.Prime (n+1)+j)
    obtain ⟨hlo,hhi⟩ := nth_prime_mem_interval hcount' hj
    change n+1 ≤ p at hlo
    change p ≤ n+M at hhi
    have hs : n + (p-n) = p := by omega
    have hi : p-n ∈ H := by
      by_contra h
      have hbad : p-n ∈ badOffsets H M := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
      exact hiso n (v (X-A)) hX hmod hdata _ hbad (by rw [hs]; exact Nat.prime_nth_prime _)
    exact ⟨p-n,hi,hs.symm⟩
  have hbn : n ≡ b [MOD q] := (hmod.of_dvd (dvd_mul_right q _)).trans hdata.1
  obtain ⟨i₀,hi₀,he₀⟩ := member 0 hm
  rw [Nat.add_zero] at he₀
  refine ⟨r,fun j hj ↦ ?_⟩
  obtain ⟨i,hi,he⟩ := member j hj
  have h₀ := (hh hi₀).1
  obtain ⟨hlo,hhi⟩ := hh hi
  dsimp [M] at hhi
  dsimp only
  rw [he, he₀]
  refine ⟨by omega,by omega,by change n+i ≤ n+i₀+A; omega,?_⟩
  change (n+i)%q = b%q
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd i hi),add_zero,Nat.mod_mod]
  exact hbn


/-- Every fixed index class sees both digits on every sufficiently late dyadic prime window. -/
theorem dyadicPhaseLaw_proof : dyadicPhaseLaw := dyadicPhaseLaw_of_runs dyadicPrimeRunLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.dyadicPrimeRunLaw_proof

#print axioms RokickiConstant.Stammer.dyadicPhaseLaw_proof
