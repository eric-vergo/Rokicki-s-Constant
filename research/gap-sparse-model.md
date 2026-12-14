# Rational models with sparse edits

## Target

Write `p₀=2` and `gₙ=pₙ₊₁−pₙ`. Fix any finite prefix length, positive integer
modulus M and natural-number allowance h(n) tending to infinity. There exists an
integer ceiling H(n) ≤ h(n), nondecreasing and tending to infinity, with
H(2n) ≤ 2H(n) and H(n) ≤ √log(n+2) eventually. There is a nondegenerate closed
interval of values y such that **each** y in the interval equals
`Σ xₙ/2ⁿ⁺¹` for some strictly increasing integer sequence satisfying

* the prescribed prefix of primes and 0 ≤ xₙ−pₙ ≤ H(n) everywhere,
* xₙ ≡ pₙ modulo M everywhere and modulo each fixed integer eventually,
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
