# Rational models with sparse edits

## Target

Write `p₀=2` and `gₙ=pₙ₊₁−pₙ`. Fix any finite prefix length, positive integer
modulus M and natural-number allowance h(n) tending to infinity. There exists an
integer ceiling H(n) ≤ h(n), nondecreasing and tending to infinity. For all sufficiently large n both
H(2n) ≤ 2H(n) and H(n) ≤ √log(n+2) hold. There is a nondegenerate closed
interval of values y such that **each** y in the interval equals
`Σ xₙ/2ⁿ⁺¹` for some strictly increasing integer sequence satisfying

* the prescribed prefix of primes and 0 ≤ xₙ−pₙ ≤ H(n) everywhere,
* xₙ ≡ pₙ modulo M everywhere and modulo each fixed positive integer eventually,
* at most O(N/log H(N)) changed entries and changed first gaps on [N,2N),
  uniformly in y,
* first gaps tending to infinity.

In particular one can choose y rational. The scale in the count is the chosen
H, which can grow much more slowly than h. The prime input beyond elementary
growth and congruences is density zero for each fixed positive pair offset.

## Proof on paper

**Prime inputs.** For fixed integer d > 0, the number of primes p < X with
p+d prime is O_d(X/log² X) by
[primeCount_tuple_log_bound](PrimeTupleUpperBound.lean#L131) on the nonempty
set {0,d}. The weaker o(X/log X) in
[pairDensityZero_proof](PrimeGapDensity.lean#L192) suffices. At X=pₘ there
are exactly m starting primes. By the prime number theorem and the union bound
over 1 ≤ d ≤ B, the number of n < m with gₙ ≤ B is o_B(m) for **each fixed**
positive integer B. No uniformity in B is assumed. The prime number theorem
also ensures convergence of the prime series. The rest uses elementary
packing and the greedy interval argument from the
[multiscale construction](../RokickiConstant/General/ErdosMultiscaleCountermodel.lean).

**Stages.** For every s ≥ 1 take μ(s)=M·s! and a positive period Q(s) with
4μ(s)φ(Q(s)) ≤ Q(s), by `exists_dilute` at 2μ(s). For sufficiently large j,
let sⱼ be the largest s ≤ j with μ(s) ≤ 2^⌊j/2⌋ and 2Q(s) ≤ 2ʲ. These
indices increase weakly to infinity since each fixed s eventually qualifies.
Write μⱼ=μ(sⱼ), Qⱼ=Q(sⱼ), Hⱼ=2ʲ and kⱼ=⌊j/2⌋.

Start at such a j₀ ≥ 4. Choose Nⱼ recursively past the prescribed prefix,
Nⱼ ≥ j², Nⱼ₊₁ ≥ 4Nⱼ. Require for every n ≥ Nⱼ that pₙ > Qⱼ and
Hⱼ ≤ min(h(n),√log(n+2)). Require for every m ≥ Nⱼ that at most m/j²
gaps indexed below m are ≤ 2Hⱼ. Finally choose the boundary itself with
g_{Nⱼ−1} > 2Hⱼ. The fixed-B input at B=2Hⱼ permits all conditions,
including arbitrarily late such boundaries. Set H(n)=Hⱼ on [Nⱼ,Nⱼ₊₁)
and zero before the first stage. A late doubling crosses at most one boundary.

**Binary options.** Keep the entire initial segment before N_{j₀} unchanged.
Within each stage join consecutive primes when their gap is ≤ 2Hⱼ. At
singleton components use the two options p and p+μⱼ. For each nonsingleton
component, subdivide its values into half-open windows of length Q=Qⱼ,
starting at the first prime in the component. In a window [c,c+Q) the primes
are distinct reduced residues modulo Q since all exceed Q. With μ=μⱼ, assign
the prime p of zero-based rank r in the window the options

    c + Q + 4μr + ((p−c−Q) mod μ) + εμ,     ε ∈ {0,1}.

The remainder is in [0,μ). Both options exceed p, are congruent to p modulo μ
and are below c+2Q−2μ since r < φ(Q). The displacement is at most 2Q ≤ Hⱼ.
The spacing exceeds 2μ both between ranks and across windows, including a
partly filled final window. Across components the prime gap exceeds 2Hⱼ.
At a stage change it exceeds twice the **new** ceiling. Thus even displacing
the last prime on the left by the full allowed amount leaves a gap greater
than the left ceiling. This also handles the initial seam.

**Interval and compression.** The sum of all lower options with weights
2^(−n−1) converges. The extra weights wₙ are zero on the initial segment and
μⱼ·2^(−n−1) on stage j. They are summable by the bound on H, and
wₙ ≤ Σ_{m>n} wₘ by monotonicity of the lift moduli and the geometric series.
By `exists_hasSum_indicator` the possible sums fill the closed interval from
the lower sum to the lower sum plus the strictly positive Σ wₙ. In particular there is
a rational in the interior even with the initial segment fixed.

Within each stage partition each maximal run of singleton components into
chunks of length kⱼ, except possibly a shorter last chunk. Replace the
displacements in a chunk of length t by zeros and a final displacement

    μⱼ Σ_{r=0}^{t−1} εᵣ 2^(t−1−r) ≤ μⱼ(2^kⱼ−1) ≤ Hⱼ.

For instance at μ=4 the bits 101 become displacements (0,0,20) in place
of (4,0,4). The weighted sum of each chunk is unchanged, hence the convergent
series agree by their partial sums at stage ends. Singleton neighbors and
both boundary cases retain the previous gap guarantee. Congruences hold
since μⱼ is a multiple of M and eventually of each fixed positive modulus.
All gaps tend to infinity since μⱼ tends to infinity. Consequently these
models lose actual bounded-gap recurrence, despite satisfying every fixed
positive pair-offset upper bound with even O_d(1) pairs.

**Counts.** A late [N,2N) meets at most two stages. For each intersected
stage j, each nonsingleton entry touches some gap ≤ 2Hⱼ at an index below
2N, so at most 4N/j² such entries occur. At most 1+4N/j² singleton runs
meet this stage portion. Each contributes at most its intersection length
divided by kⱼ plus two chunk ends, including a possible left overlap and a
short last chunk. Thus the total changed entry count is O(N/log H(N)).
Each changed gap has a changed endpoint, so the same bound holds for gaps,
including the one possible extra endpoint at 2N. These bounds hold uniformly
over the interval, since the partition never depends on the chosen bits.

## Preserving bounded pairs instead

**Variant on paper.** Fix D ≥ 1 and prescribe any disjoint collection of
adjacent index pairs (n,n+1) with gₙ ≤ D. One may replace the conclusion
that the model gaps tend to infinity by preservation of **every** prescribed
gap and divergence of the remaining gaps. In particular the fixed-offset
count for the model is still O_d(X/log² X) for each fixed d > 0. Infinite
preservation requires an infinite prescribed family as input.

Use 10μ(s)φ(Q(s)) ≤ Q(s), 3μ(s) ≤ 2^⌊j/2⌋ and start so late that
μⱼ ≥ D throughout. Replace the virtual binary lift everywhere by 3μⱼ,
including in singleton compression. No prescribed pair can straddle a stage
or component boundary. Inside a nonsingleton component regard each designated
pair as a single group and each remaining prime as its own group. Use the
same windows for **group starts** p, assigning a whole group to the window
of its start even if the second prime crosses the right endpoint. There are
still at most φ(Q) groups per window. Give rank r the base

    z = c + Q + 10μr + ((p−c−Q) mod μ).

An ordinary group takes z+3με. A pair (p,p+d) takes

    (z+t, z+d+t),    t = μ(2ε₀+ε₁).

All displacements are nonnegative multiples of μ bounded by 2Q, including
for the second member since its displacement equals that of the first.
The largest occupied value is less than c+Q+10μr+5μ. Thus distinct groups
are separated by more than 5μ within and across windows. In units of the
second member's weight the increment is 3t, exactly the virtual contribution
of the two independent 3μ lifts. Hence the interval proof and counts survive.
Prescribed pairs in the initial prefix are unchanged. For each fixed d all
sufficiently late pairs at distance d must be prescribed pairs, since the
gaps between groups tend to infinity. Each such pair with model start below
X comes from a genuine pair with prime start below X by nonnegative
displacement, proving the stated upper bound.

## Preserving every fixed bounded pattern

**Corollary on paper.** The pair variant extends to simultaneous eventual
preservation of all fixed bounded gaps. Precisely, for every fixed d ≥ 1,
eventually at every index where either gap is ≤ d the two gaps are equal.
The same follows for every fixed finite tuple of consecutive bounded gaps.

For each positive integer s choose Pₛ with sφ(Pₛ) < Pₛ by dilution. A chain
of primes above Pₛ joined by gaps ≤ s has at most Kₛ=φ(Pₛ) entries. Otherwise
the first Kₛ+1 span at most sKₛ < Pₛ and are distinct reduced residues modulo
Pₛ, impossible. Set

    Aₛ = lcm {2ᵏ−1 : 1 ≤ k ≤ Kₛ},
    λₛ = M·s!·Aₛ·(1+sKₛ).

Take Q(s) with 10λₛ φ(Q(s)) ≤ Q(s). At stage j choose the largest s ≤ j
with 2Q(s) ≤ 2ʲ and max_{i≤s} λᵢ ≤ 2^⌊j/2⌋, starting late enough for
existence. To ensure monotonicity of the lifts, take the Pₛ recursively
with φ(Pₛ) nondecreasing, for example by multiplying a dilute period by
sufficiently high powers of a prime already dividing it. This leaves the
totient ratio unchanged. Use Λⱼ=λₛ as the lift. Increase Nⱼ to require pₙ > Pₛ as
well as pₙ > Q(s) on stage j.

Inside each nonsingleton component group maximal chains joined by gaps ≤ s.
The stage seams and component seams have larger gaps. Use the preceding
window construction for group starts with μ replaced by Λⱼ throughout the
base formula. In a group of length k, give every prime its original offset
from the first, plus the same translation of the first prime to z+t, where

    t = Λⱼ (Σ_{r=0}^{k−1} εᵣ 2^(k−1−r)) / (2ᵏ−1).

This is a multiple of M·s! between zero and Λⱼ. The diameter is < Λⱼ,
so the window and displacement estimates hold. In last-bit units the shift
adds (2ᵏ−1)t, exactly the contribution of k virtual Λⱼ lifts. Use Λⱼ also
for singleton compression. The interval and sparsity arguments therefore
apply. At late stages the preserved internal gaps are exact, and between
groups both gaps exceed any previously fixed d since s and Λⱼ diverge.
This conclusion concerns fixed bounded patterns. It gives no agreement
on a prescribed growing scale.

## Exact residue stream and rational weighted sum

Take M=4, or any positive multiple of four, in the bounded-pattern variant.
The congruence holds from index zero, so
`1[x_{k+1} ≡ 3 mod 4] = 1[p_{k+1} ≡ 3 mod 4]` for every k ≥ 0.
By the [definition of Rokicki’s constant](../RokickiConstant/Defs.lean#L58),
these model digits read exactly ρ, with no finite-prefix correction. The
weighted sum of the **entries**, starting with x₀=2, can nevertheless be
chosen rational. More generally the construction accepts any positive M,
and replacing it by lcm(M,4) imposes both congruences. Primality of the
model entries is not asserted. Even simultaneous knowledge of this entire
residue stream, asymptotic proximity and every fixed bounded gap pattern
does not alone force an irrational weighted sum for integer sequences.

## What the coordinates recover

With x₀=2 fixed, define $C_j(x)=\sum_{k≥0}(\lfloor x_{k+1}/2^j\rfloor
\bmod 2)2^{-k-1}$. Given **any** K and fixed prefix, set M=2ᴷ and
include index zero in the prefix. The model then preserves every one of
$C_0,\ldots,C_{K-1}$ exactly. For each higher fixed j there is an
integer z and a nonnegative integer d, depending on j and the model, with
$C_j(x)=C_j(p)+z/2^d$. Indeed the two digit streams agree after some
finite prefix by eventual congruence modulo $2^{j+1}$. This includes
coordinate zero even when K=0.

All the exact coordinate values taken together determine x in the class
of sequences that eventually agree with the primes modulo every fixed
power of two and have the same first entry. To see this, if two models
have equal coordinate j, take a common digit tail and subtract it.
Equality of the two finite binary integers forces each preceding digit
equal. This avoids ambiguity at dyadic values, including the all-ones
prime coordinate zero. Reassemble all bits of each xₖ for k ≥ 1 and
use the known x₀. Exact knowledge of a finite family plus agreement
modulo dyadic rationals for the rest therefore has different force from
knowing **all** coordinates exactly.

## Lean proof and a non-dyadic change

The [joint theorem](GapJointTargets.lean#L18-L31) combines the conclusions
in one sequence. For any K, prefix through index N, positive modulus M
and diverging allowance, choose the modulus $4M2^K$ in the
[bounded-pattern interval](GapSparseModel.lean). Every sum in that
interval is at least the prime sum S by termwise comparison. Take an
interior rational r and another interior rational $r+1/(3·2^t)$ for large
enough t. Their difference is not dyadic, so at least one choice q has
$q-S$ non-dyadic. In particular $q>S$. This uses no irrationality
assumption about S. [Grid argument](GapNondyadic.lean) · [Joint proof](GapJoint.lean)

If only finitely many entries differed then $q-S$ would be dyadic.
If all coordinates from some j onward were equal, finite binary
cancellation at each high coordinate would give exact agreement of all
high bits at **every** positive index. The single eventual congruence
modulo $2^j$ supplies the remaining low bits simultaneously. Thus the
entries would be eventually equal. Consequently infinitely many entries
and infinitely many coordinates change in this same model.
[High-bit argument](GapHighBits.lean)

The formal [schedule](GapSchedule.lean) uses an oversized factorial
multiple for all group lengths. The [group rule](GapGroupTargets.lean)
tries a full isolated chunk, then takes one maximal bounded chain when
the chunk does not fit. [Exact sums](GapVirtual.lean) agree at every
group boundary. For a shell starting at n with $J=\log_2 H(n)$,
[packed entries](GapEvents.lean) lie within J indices of a short gap
or a stage boundary. Isolated edits are ends of disjoint full chunks,
separated by at least $⌊J/2⌋$. The [count](GapCount.lean) gives at most
$81n/\log H(n)$ entry and gap edits combined for all sufficiently large n,
uniformly over the interval. The distinction between the two scales
matters here. The allowable displacement H can grow much more slowly
than the prescribed bound h.

Run `bash research/check-gap-sparse-model.sh` on the prepared Lean 4.36
checkout. At `7343525` the author elaborated the proof and checked sixteen
endpoints with only the three standard axioms. Independent kernel replay
of this stronger construction is pending. The paper construction has
independent review. The [rational reading](GapModelDigits.lean),
[coordinate comparison](GapCoordinate.lean) and [recovery](GapCoordinateRecovery.lean)
also have independent kernel replay via `bash research/check-gap-mean.sh`.
