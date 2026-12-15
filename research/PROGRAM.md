# Rokicki’s constant research program

This is the program named in the active research goal. Its scope includes all six milestones below, followed by further research on the strongest open questions. Continue on `research/general-character`.

The active goal allows up to four GPT-6.3 Astra leads to work concurrently, each with one independent GPT-6.2 Sol reviewer (`gpt-6.2-sol`), for a maximum of eight delegated agents. The coordinator counts toward neither the four leads nor the eight delegated agents. If the client has fewer live slots, reserve one for the coordinator, queue the remaining leads and rotate the available review slots among the teams. Keep each review independent of the author. The teams share responsibility for all six milestones and follow-on research. They do all hands-on research, editing, building, searching and independent review. The top-level chat solely communicates with the user and coordinates the teams. When applicable, route research assignments through the [project research agent](../AGENTS.md#research-delegation).

Keep proofs, evidence and reproducible commands on this branch. Verification is local. The paper and blueprint are deferred.

On assignment or resumption use the [shared research context](AGENT-CONTEXT.md). Work in Lean first. Stage a compact statement about the intended objects, check dependencies and attempt the proof immediately. If blocked, identify the exact missing lemma or obstruction. Keep numerical diagnostics and notes short and tied to checked work.

## Transcendence of the original value

Target the real value $ρ=F(1/2)$. Its irrationality is proved. Transcendence
of the series over a function field leaves this value open. Pursue the
following tests alongside normality, Erdős #251 and all six milestones.
For each route identify the implication for this particular value, test
its hypotheses, and record a proof or the precise remaining obstacle.

1. **Rational approximations.** For reduced $a/D$ write $D=2^nq$ with
   $q$ odd. Seek a fixed $ε>0$ and infinitely many denominators with
   $|ρ-a/D|<D^{-2-ε}$ (Roth), or with error below $D^{-2}$ and either
   $q≤D^{1-ε}$ or $2^{v_2(a)}≥D^ε$ for $a≠0$ (Ridout). Test ordinary
   convergents and fixed integer translates. Compare [finite certificates
   and lower bounds](verified-program.md#approximations-to-the-original-value)
   against these existence conditions. The [native proofs](mixed-powers.md#rational-places-in-the-native-verification)
   supply the Diophantine theorems. Focus on infinite occurrence for
   this value, including the [binary–ternary test](MixedReturnTargets.lean).
2. **Digit repetitions and complexity.** Seek arbitrarily long periods
   $P$ with a repeated prefix after at most $CP$ digits, continuing at
   least $δP$ digits beyond one copy, for fixed $C,δ>0$. Alternatively
   bound $p(L)/L$ along infinitely many lengths, where $p(L)$ counts all
   distinct length-$L$ words. [Exact criteria and counterexamples](transcendence.md)
3. **Arithmetic tensor geometry.** Under algebraicity of $ρ$, test a
   construction tied to that same number at every place. Check the
   theorem’s rank gap, approximation errors, heights, place weights and
   uniform certificate together. Prove an obstruction to a proposed
   family when these requirements conflict. [Matrix tests](character-matrix.md)
4. **Bias distributions.** Investigate whether algebraicity of the input
   forces a restriction on the [even-exponent law](even-square-distribution.md#what-if-the-input-is-algebraic)
   contradicted by its proved properties. Test any proposed restriction
   on other inputs. Almost-everywhere transcendence of samples alone
   leaves the input undecided. For the actual prime race, pursue the
   [signed estimates](marked-prime-moments.md#the-short-prime-race)
   and distinguish a word-frequency conclusion from a value theorem.

### Choosing the next test

Start with the [evidence index](verified-program.md) and the actual theorem
hypotheses. Prefer a test that would settle a missing implication for
$ρ$ or rule out a proposed route. Specify the quantifiers and what
would falsify the proposal before extending a computation. Keep the original value, a
modified reading and the formal series separate.

1. Use the [uniform exponent-one theorem](prime-modulus-race.md#uniform-separation-and-root-limits)
   to discard small doubling orders on every proportional digit interval.
   The [signed-sum obstruction](mixed-powers.md#a-moving-grid-obstruction)
   also excludes boundedly many binary numerator terms charged for
   their odd parts on these grids. Test [mixed-power returns and leading products](mixed-powers.md)
   beyond the excluded range, always using the same real value. The existing lower
   bound $q\gg(\log D)^{1/6}/(\log\log D)^8$ still permits both outcomes
   of the Ridout test. Improving this lower bound alone cannot supply
   infinitely many small odd parts.
2. Then test whether actual prime words force a repeated prefix with the
   fixed proportions above or yield an infinite family of qualifying
   approximations. Include [two pairs of early words](block-sums.md)
   with close integer sums, even if no two words agree. For [deletion readings](deletion-patterns.md#actual-readings),
   seek a polynomial relation outside the ideal generated by the forced
   affine identities. Such a witness would imply transcendence of $ρ$.
   A finite height exclusion only limits the search.
3. Continue the tensor and bias tests with the same input at every
   step. For normality, isolate a signed cancellation estimate on
   actual consecutive primes. Keep the [gap test](#6-least-quadratic-nonresidues-and-erdős-problem-251)
   for Erdős #251 active in parallel.

## Six milestones

| Milestone | Required outcome |
|---|---|
| 1. Establish the baseline | Reproduce the inherited proofs on their original pin, port to Lean and Mathlib 4.36.0, check the original irrationality theorem, and inventory every claimed result with its hypotheses, source and proof dependencies. |
| 2. Determine what ρ encodes | Decode prime residues, race leads, gaps and prime-bit coordinates. Certify finite precision, recover primes with a size bound, and prove the normalized error's extrema, mean and exponential rate. |
| 3. Classify bases, weights and characters | Prove the rational-weight classification and all rational relations, bridge the prime enumerations, handle quadratic, cubic and higher characters including the complex quartic example, and determine the radius, rationality and natural boundary of F. Test rational relations between the actual values F(1/2) and F(2⁻ᵏ) using runs, coefficient residues and word complexity. Extend the prime-power obstruction to coefficients with several odd prime factors. Unbounded doubling of either all observed or arbitrarily recurring prime words implies rational independence. Superpolynomial complexity and binary normality also suffice. [Word-count theorem](CrossBaseWordComplexity.lean) At least 2L actual length-L prime words recur. Lau’s increasing-run example has exactly 1+L(L+1)/2 observed words and bounded doubling. Its finite factors show why the available lower bounds leave the unbounded-doubling test open. [Recurrent prime words](external/RecurrentPrimeWords.lean) · [Exact counterexample](IncreasingRunExact.lean) For all k ≥ 2 and nonzero signed dyadic coefficients c, ρ + c F(2⁻ᵏ) is irrational. Lean 4.36 proves the general criterion from arbitrarily long zero runs and a positive limiting digit mean. The Lean 4.33 prime adapter supplies both. Remaining rational slopes have an odd prime in their reduced denominator. For 3ρ ± F(1/4), [rationality is equivalent to a local periodicity test](external/CrossBaseLocal.lean). The [dyadic exponent](external/CrossBaseLocalPrefix.lean) must be at least 12283 for the sum and 12285 for the difference. A reduced odd denominator must be 15 or at least 9615 with three distinct prime factors and the multiplicative order of four divisible by sixteen. [Signed orbit bound](external/CrossBaseOrbitBound.lean) At 15 each sign admits only two possible scaled numerator classes. The periodic branches there have imbalance of absolute value one over each displayed period but contain long constant runs. [Eighth-period theorem](external/CrossBaseEighthPeriod.lean) · [All-period descent](CrossBaseDescent.lean) · [Periodic lift theorem](CrossBaseEscapeOrbit.lean) · [Intercept restrictions](external/CrossBaseCoprimeGrid.lean) · [Signed dyadic theorem](CrossBaseSignedDyadic.lean) · [Original-prime theorem](external/CrossBaseIrrationality.lean) · [Open rational slopes](cross-base-irrationality.md) |
| 4. Investigate the original ρ | Relate binary normality to prime words and error distribution. Measure biases on disjoint prime ranges and compare the quadratic and quartic predictions. Pursue transcendence via rational approximations, repeated words or complexity, and functional identities. The fixed-grid rates force the odd part of each reduced convergent denominator to tend to infinity. The Ridout route asks whether, for some ε > 0, infinitely many reduced convergents p/d satisfy 2^v₂(pd) ≥ d^ε. The [native Lean proof](external/MixedSubspace.lean) needs only this unproved occurrence statement. [Bounds and certified finite test](transcendence.md#a-two-adic-test-at-the-ordinary-convergents) For each open route record its strongest deduction, outstanding input and next test. |
| 5. Verify and hand off each result | Compare the theorem as stated with its mathematical claim, build locally, audit axioms, exercise numerical tools from the CLI against independent counts and exact intervals, and recheck the original irrationality theorem. Provide commands and hand checks. Update the evidence index and affected role context or links. Brief the coordinator and affected active workers on new results and corrections. Apply this gate to milestone 6 and subsequent work as well. |
| 6. Connect ρ to least quadratic nonresidues and Erdős problem 251 | Prove the density and forecasting results below, quantify the finite sections of the Erdős series, and actively investigate irrationality of the full prime series. The primorial wheel surplus has sharp logarithmic rate p²/(2 log p). Determine whether its reduced denominator permits sufficiently strong rational separation, or whether starts approach six from above. [Bounds and open arithmetic condition](gap-wheel.md#how-accurate-is-the-wheel-through-all-primes-below-p) |

The theorem and evidence index records which statements have passed these checks, which depend on explicit inputs, and which are numerical observations or open questions. [Theorem and evidence index](verified-program.md)

## Arithmetic tensor geometry and the companion RH results

These seven directions extend milestones 2–6 of the research goal. Items 2–3 use prime estimates from the companion RH and Dirichlet GRH results. Items 4–7 test whether the tensor theorems supply additional information. The conclusions below are research targets.

1. **Verify the inputs in stages.** Pin the OpenAI release at `0a7d702ba75db81ba09de7600adeefcd637588c1`. Compare its RH and primitive Dirichlet GRH proof bodies with the challenge statements, inspect the comparator’s permitted axioms and trace the transitive dependencies. Write down separately the prime-count or short-interval inequality each local theorem needs, including constants and endpoints. First prove the local implications with those analytic inequalities as explicit hypotheses. Seek independent verification of both the source match and the transfers. Compiling the upstream RH proof may take prohibitively long. Before any optional isolated replay, check its Lean 4.34.1 pin, available dependencies, disk, memory and build scope. Record the verification level reached. Keep the branch’s default build independent of this dependency. [ERH paper, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) · [Proof source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) · [Comparator](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json)
2. **Decode more prime-count markers.** For $M=2^k$ and all sufficiently large $k$, target `decodesThrough k h` for every $h≤⌊M/(100(\log M)^2)⌋$, with natural logarithm. Obtain an explicit RH short-interval **prime count** large enough for decoding: in each bin $((j+1)M,(j+2)M]$, for every $j≤h$, prove at least $k+4$ primes. Apply Carneiro–Milinovich–Soundararajan, Theorem 3, equation (1.13), with interval length $3√x\log x$ at $x=(j+1)M$. Check uniformly that this length is at most $(0.6+o(1))M$ and that the prime count exceeds $k+4$. [RH short-interval theorem](https://arxiv.org/pdf/1708.04122) · [Conditional square-log horizon](RHThreshold.lean) · [Bin-count implication](UniformThresholdDecoding.lean) · [Existing power-range theorem](PowerThresholdDecoding.lean)
3. **Bound unbalanced repetitions and rational approximations.** Transfer the fixed-modulus GRH estimate for $π(x;4,a)$ to the maximal absolute digit excess through index $N$, targeting $O(√N(\log N)^{3/2})$. If complete copies of a length-$P$ word of excess $B≠0$ cover at least $δN$ positions, deduce $P/|B|≫δ√N/(\log N)^{3/2}$ from the two endpoint counts. For a reduced $a/D$ with error below $D^{-2}$, $D=2^nq$ and $q>1$ odd, check the common binary prefix through $⌊2\log_2 D-\log_2 q⌋-1$. Test the resulting lower bound $q≫\sqrt{\log D}/(\log\log D)^{3/2}$ when the actual repetend has nonzero excess. This includes every $q$ for which the multiplicative order of 2 modulo $q$ is odd. Balanced repetends and periods comparable to $N$ with small excess remain open for this test. [Prime-count estimate](https://doi.org/10.1090/mcom/3691) · [Current repetition bound and stammering criterion](transcendence.md)
4. **Construct character-family tensors.** Begin with the four order-five traces modulo eleven, then test one trace basis per rational Galois orbit for a noncyclic unit group. Write an explicit tensor, placement, target cost and lower-cost certificate. Character embeddings act on the finite digit coefficients before summation. Test whether the tensor yields a numerical field exclusion beyond the existing linear rank. [Trace identity and order-five example](higher-order.md#traces-of-the-conjugate-power-values) · [Full-family targets](CharacterFullTraceTargets.lean)
5. **Test algebraicity of ρ directly.** Under the assumption that ρ is algebraic, seek a matrix over $ℚ(ρ)$ close to an identity matrix at the real embedding and close to a lower-rank family at another place, with the height, accuracy and uniform certificate of Theorems 16.4–16.5. A rational prefix matrix is identical at every embedding, and its distance from the identity plus its distance from any singular matrix is at least one in Frobenius norm. For Theorem 16.7 specify the finite-place parameter, the congruence and the complex-sheet bounds. The real series $Σ d_n2^{-n}$ diverges in $ℚ_2$; reversing the powers constructs a different value. [Arithmetic tensor geometry, §16](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) · [Existing transcendence tests](transcendence.md)
6. **Test a collective prime-gap obstruction for Erdős #251.** Put several consecutive gap-tail recurrences into one array under the hypothesized common rational denominator. Exhibit the shared indices, the exact divisibility and the real error bound needed for a tensor cost gap. Compare against the scalar carry certificate and its countermodels. A common denominator alone allows large terminal carries: identify a simultaneous constraint on actual prime gaps strong enough to exclude those carries. [Integral diagonal countermodel and modular packet test](gap-wheel.md#can-a-shared-diagonal-in-the-gap-tails-detect-irrationality) · [Scalar inequality and finite packets](gap-wheel.md)
7. **Explore binary normality.** Test joint frequencies of residue words on disjoint prime ranges, starting with the two-digit distribution. Specify which tensor statistic would control frequencies of every fixed word and how it relates to the folded normalized-error criterion. One-letter prime counts, matrix rank, or a finite census alone cannot establish the required limiting frequencies. [Prime-word and error-distribution targets](transcendence.md)

## 6. Least quadratic nonresidues and Erdős problem 251

Let ℓ(P) be the least positive nonsquare modulo the odd prime P. A modulus is *eligible* when 2 is a square modulo P. Write r₁ = 3, r₂ = 5, … for the odd primes and set r₀ = 2 as the initial cutoff. Every density here is a limiting proportion among the specified prime moduli ordered by size.

The link to problem 251 is an exact identity. If S₂ keeps the initial term 2/2 and replaces each odd prime in Erdős's series by its remainder modulo four, then S₂ = 3/2 + ρ. The same ρ is the limiting proportion of eligible prime moduli P for which ℓ(P) is 3 modulo 4. The goal covers both checked identities and the open step from all finite sections to the irrationality of the infinite sum. [Section identity and verification](verified-program.md#reassembling-the-coordinates-gives-an-erdős-prime-series) · [Density theorem](../RokickiConstantPNT/LeastNonresidue.lean)

**Goal checkpoint for problem 251.** The target for the original primes is `Irrational primeSeries`, where the sum begins 2/2 + 3/4 + 5/8 + 7/16. Lean proves that this target is equivalent to the discounted prime-gap tails having infinitely many distinct fractional parts. One sufficient condition is that for every ε > 0 some such tail lies strictly between 6 and 6 + ε. At the prime 196,447,033, the excess is strictly between 0.000004888356 and 0.000004888357, meeting the checkpoint below 0.000010. The proof target is the quantified condition for every ε, or another argument establishing infinitude for the actual primes. Keep that target open in the evidence index until an independently audited proof settles it. [Equivalence and sufficient condition](../RokickiConstant/General/ErdosTailOrbit.lean) · [Certified examples](gap-wheel.md)

1. **Prove the density interpretation of ρ.** Define the actual least nonsquare and prove it is prime. Formalize Erdős's fixed-rank law that ℓ(P) equals the t-th prime with limiting frequency 2⁻ᵗ for t ≥ 1. Derive the geometric distribution of ℓ(P) among eligible primes and justify summation over arbitrary sets of odd primes. Recover exactly ρ for the class 3 modulo 4 and ρⱼ for each bit j. Check the fixed-prime input via quadratic reciprocity, the Chinese remainder theorem and the prime number theorem in arithmetic progressions. [Erdős (1961), equation (7)](https://www.renyi.hu/~p_erdos/1961-23.pdf) · [Lean targets](LeastNonresidueTargets.lean)
2. **Identify every binary tail.** For each fixed N ≥ 0 prove that the proportion with ℓ(P) ≡ 3 (mod 4), conditional on ℓ(P) > r_N, tends to E_N = {2ᴺρ}. The conditioning event has relative density 2⁻ᴺ among eligible primes. Check N = 0 and the N = 2 identity E₂ = 4ρ−2. Derive the corresponding density statements from the verified mean, extrema and convergence results for E_N. [Tail deduction](verified-program.md#what-the-truncation-error-measures-among-prime-moduli)
3. **Determine the best possible congruence prediction.** Let Q_N = 8∏ᵢ₌₁ᴺrᵢ. Prove the conditional law separately inside each eligible invertible class on which the first N odd primes are all squares. Prove that the minimum limiting disagreement over all rules based on P mod Q_N is 2⁻ᴺ min(E_N,1−E_N), and exhibit an attaining rule. Test whether any adaptive choice of at most N odd-prime square tests can beat that rule, and formalize the decision-tree lower bound. Extend the lower bound to adaptive square tests of arbitrary nonzero rationals, including products of the previously tested primes. Classify the best prediction obtainable from any fixed modulus m and determine the least modulus attaining each new error rate. [Arbitrary-modulus targets](PredictionModulusTargets.lean) Include a reproducible CLI census using Euler's criterion and an independent check using quadratic reciprocity or explicit squares. The million-cutoff checks are 27,493 successes among 39,221 eligible primes, and 1,900 disagreements for the optimal rule modulo 120. [Counts and proof](verified-program.md#what-the-truncation-error-measures-among-prime-moduli)
   Determine all limiting disagreement rates as the modulus and rule vary. Give the exact multiplicity for each rate on the canonical moduli, and prove that the rational fractions in the range construction can be implemented by deterministic congruence rules on prime inputs. Determine whether every attainable rate already occurs at every sufficiently large canonical modulus, and characterize the first canonical level at which a specified rate occurs. [Spectrum and proof obligations](prediction-spectrum.md)
4. **Prove the identities for the whole prime series and its sections.** For S = ∑ₙ≥₁ pₙ/2ⁿ with p₁ = 2, keep the term 2/2 in every section Sₖ. Reassembly, S₂ = 3/2+ρ, finite-section irrationality and the leading error scale have Lean proofs. Close the triangular linear-independence argument for the sections and for the sections of a rational-sum replacement sequence that eventually agrees with the primes modulo every fixed modulus. Determine how close such rational counterexamples can be to S while preserving a prescribed prime prefix. Prove the positive and alternating series in π(m·2ᵏ), including their higher-order remainder estimates. On Lean 4.36, Erdős’s classical mean of the genuine least nonsquare ℓ(P) equals S over all odd prime moduli and 2(S−1) over those where two is a square. The proof establishes uniform first-moment tails unconditionally. Prime-weighted total variation tends to zero. This gives convergence of prime-dominated real and complex statistics and the conditional mean for the class 3 modulo 4. The second-moment law remains an external theorem. [Weighted distribution](LeastNonresidueWeightedLaw.lean) · [Conditional mean](LeastNonresidueClassMean.lean) [Full proof](LeastNonresidueFullMean.lean) · [Kernel replay](check-least-nonresidue-mean.sh) Include the finite-bit thresholds for prime powers and the generating function H(z) = ∑ₙ≥₁ 2⁻ⁿ z^(pₙ), for which H(i) records ρ and the derivative from inside at 1 gives S. [Reassembly](verified-program.md#reassembling-the-coordinates-gives-an-erdős-prime-series) · [Threshold formulas](verified-program.md#prime-counts-at-evenly-spaced-thresholds)
5. **Pursue irrationality of S itself.** Formalize the equivalence with infinitude of the fractional parts of the shifted tails ∑ⱼ≥₁ p_(N+j)2⁻ʲ. Investigate which estimates on consecutive prime gaps or carries can force that infinitude. For each proposed obstruction, check whether sequences retaining the same finite congruence information can have a rational sum, and identify the prime-specific ingredient. Include the sum-four example with the exact digits of ρ and test how closely a sequence can follow the primes while eventually preserving every fixed modulus. [Countermodel targets](ErdosResidueTargets.lean) Determine the sharp upper endpoint when the allowed displacement is the index. Test which lower-bit constraints and threshold asymptotics can hold together for a rational sum. [Displacement results and remaining targets](SectionDisplacementTargets.lean) Record exactly which denominators a computation excludes, with a rational error certificate. A resolution requires a proof for every candidate rational, independent review and a local Lean axiom audit. While it remains open, record the strongest proved obstruction, the missing input and the next falsifiable question. [Erdős problem 251](https://www.erdosproblems.com/251) · [Erdős (1988), p. 103](https://renyi.hu/~p_erdos/1988-22.pdf)

6. **Determine how often a prime gap can witness the irrationality criterion.** For the weighted gap tail Gₙ, bound the span of the next k primes when Gₙ is at most B. Use the upper-bound sieve for fixed prime tuples to quantify the rarity of such starts, with explicit dependence of the claim on fixed B and k. Seek a Lean certificate for an individual observed approach to six and a proof or disproof that approaches occur at arbitrarily fine scales. The normalized proportion among prime starts tends to zero unconditionally; Lean 4.36 proves the O(X/logᵏ⁺¹X) count unconditionally for each fixed B,k, including the fixed-tuple upper sieve. Arbitrarily fine approaches to six remain open. [Density at prime heights and indices](PrimeGapDensity.lean) · [Unconditional logarithmic rate](PrimeTupleUpperBound.lean) Use coprime residue classes to bound Gₙ from below and determine the contribution of the intervening composite integers. [Certified witnesses and residue filter](gap-wheel.md) · [Gap-tail evidence and sieve argument](verified-program.md#how-rare-can-the-prime-gap-witnesses-be)

7. **Test the mean over short gap blocks.** Index primes from $p_0=2$,
   put $g_n=p_{n+1}-p_n$, $D=2^L$ and $A_n=\sum_{j<L}2^{L-1-j}g_{n+j}$.
   For every fixed integer $b≥1$, seek $δ>0$ and $L=L(N)=o(N)$ with
   $\sum_{N≤n<2N}(D-((bA_n)\bmod D))>(1+δ)bN\log N$ for arbitrarily
   large $N$. A zero residue contributes $D$. Test
   $L≈(1+ε)\log_2\log N$ using only finite gaps.
   [Group starts by $A_n\bmod D$](gap-prediction.md#one-future-gap).
   Within each class C minimize $|C|t+(D/B)\#\{n∈C:g_{n+L}>2t\}$
   over $t≥0$. Seek a summed minimum above $(1+δ)N\log N$ with
   $B→∞$ on a subsequence. This tests all denominators through B with
   one future gap. Quantify how widely long gaps occur across classes.
   Pursue the [single weighted first count](gap-intensity.md#the-remaining-estimate).
   Each weight uses only preceding gaps. Seek an upper bound on its
   [correlation with future primes](gap-intensity.md#correlation-in-prime-positions)
   over shifts up to $(1-2^{1-k})\log N$ for arbitrarily large fixed $k$.
   The uniform prime-pair sieve and anti-concentration input are proved.
   Require any proposed prime-specific input to
   distinguish the [sparse rational models](gap-sparse-model.md#lean-proof-and-a-non-dyadic-change),
   which preserve ρ, any fixed finite initial family of coordinates,
   and every fixed bounded gap pattern eventually.
   [Exact criterion](GapCarryMeanTargets.lean) · [Short gap test](gap-mean.md#short-gap-test) · [Binary orbit comparison](gap-mean.md#binary-orbit-comparison)

Lean 4.36 proves the [logarithmic budget rate](PredictionBudgetLog.lean) and the [sharp adaptive bounds](AdaptivePrediction.lean) for both odd-prime tests and arbitrary signed rational square tests. Every admissible error occurs at all sufficiently large canonical levels, with a finite first-level test. [Proof](CanonicalEventual.lean) The exact budget frontier and least modulus at each strict improvement have a [Lean proof](PredictionBudget.lean). Both threshold expansions and every fixed-order remainder have independent kernel checks on 4.36 and 4.33. The same checks cover the first irrational bit depth of every positive prime power, H(i), and the inward radial derivative H′(1). [Theorems and hand checks](prime-count-thresholds.md) Every proportional displacement in [0,1] occurs in a rational countermodel on Lean 4.36. The dyadic threshold deficit has the prescribed second-order limit, conditional on a prime-window estimate on 4.36 and unconditional on the prepared 4.33 pin. Both headline proofs passed independent kernel replay. [Construction and endpoint checks](erdos-series-countermodels.md) · [Unconditional threshold law](external/ThresholdDisplacement.lean)

## Background on the four research directions

Where things stand. Rokicki's constant `ρ` is irrational (formalized), because the partial
sums `S(n) = Σ_{k<n} χ₄(p_k)` are neither bounded nor `c·n + O(1)`; the same holds for every
nonprincipal quadratic character (formalized); the digits read in any base, the Legendre
constants and the residue constants of every modulus `q ≥ 3` in integer bases `b > q` are irrational (formalized); `ρ` is
normal in base `2` if and only if all consecutive odd-prime residue words modulo four are equidistributed (formalized equivalence); transcendence is open and no known method applies (`transcendence.md`).

The question "is `ρ` transcendental" has four independent axes along which the framework can
still be pushed. Each is a separate line of work with its own deliverable.

The quartic least-nonresidue extension uses one shared prime population. The class-three probability for the first nonsquare falls below one half when the quadratic and quartic failures differ. Lean 4.36 proves the event transfer from finite splitting. The prepared 4.33 pin proves finite splitting and the genuine least-value density reversal unconditionally, with an exact rational interval. [Density, arithmetic input and census](quartic-nonresidues.md)

## Direction 1: the character. Characters of higher order

The two contradictions used `χ(p)² = 1`. For a character `χ` of order `m`, the logarithm of the
Euler product is `Σ_{j≥1} G_{χ^j}(js)/j` with `G_ψ(s) = Σ_p ψ(p) p^{-s}`. If `S_χ` is bounded then
`G_χ` and `G_{χ̄}` continue to `re s > 0`, and the `j = m` term `G_{χ^m}(ms) = Σ_{p∤q} p^{-ms}/m`
blows up as `s → 1/m⁺`. For `m = 3` the only other term, `j = 2`, is `G_{χ̄}(2s)/2`, also
continued; the identity theorem then applies on `re s > 1/3` and the blow-up at `1/3`
contradicts the entire `L(·, χ)`. So **the partial sums of a character of order 3 are
unbounded**, and for every order the linear case `S = c·n + O(1)`, `c ≠ 0` (now complex `c`), is
ruled out at `s → 1⁺` through both `|L|` and `arg L`. For `m ≥ 4` the method needs the
continuation of `G_{χ^j}` for `j` coprime to `m` other than `±1`, which bounded `S_χ` alone does
not give: a "simultaneous" statement remains. Deliverables: Lean formalization of the order-3
theorem and of the all-orders linear case; a note on `m ≥ 4`; corollary: the "cubic residue
constants" (digits recording the cubic character of `p_k` modulo a prime `≡ 1 (mod 3)`) are
irrational.

## Direction 2: the rate. Quantitative oscillation

The bounded case only used that the Abel series converges on `re s > 0`. If `|S(n)| ≤ C n^θ`
with `θ < 1/2`, the Abel series converges on `re s > θ`, the identity theorem still applies on
`re s > 1/2`, and the blow-up at `1/2` gives the same contradiction. So
**`S(n) ≠ O(n^{1/2-ε})` for every `ε > 0`**, i.e. `Σ_{p≤x} χ(p) = Ω(x^{1/2-ε})` for every
nonprincipal quadratic `χ`, without the prime number theorem. For `ρ` this says the imbalance
`#{1s} − #{0s}` among the first `n` digits is not `O(n^{1/2-ε})`. Deliverables: Lean
formalization (generalize `abelSeries` to polynomially bounded partial sums); a note placing
this against the classical `Ω(x^{1/2} log log log x / log x)` of Littlewood and the Chebyshev-bias
picture of Rubinstein–Sarnak; what a *lower* bound `S(n) = O(n^{1/2+ε})` would need (zeros of
`L(s, χ)`, i.e. GRH).

## Direction 3: the Diophantine side. Approximation exponent

Good rational approximations to `ρ` are periodic stretches in the binary digits, i.e. periodic
residue patterns over stretches of consecutive primes. The dyadic case is runs of congruent
primes: Breusch's Bertrand postulate for `4k+3` gives runs of length `O(position)` and hence
`|ρ − a/2^m| ≥ 2^{-Cm}` (no dyadic Liouville behaviour); short-interval results give
`m^{7/12+ε}`. For all reduced quadratic-quality approximations, the
[prime-modulus argument](prime-modulus-race.md) gives a power lower bound
on the doubling order and hence the odd part, with [closed proofs](external/PowerDenominator.lean)
on the prepared Lean 4.33 pin. These results
leave the approximation exponent open. Deliverables include certified statistics of
periodic stretches (all periods `P ≤ 64`) in `10^7` digits versus the random model, as evidence
for `μ(ρ) = 2`; a precise formulation of the run-length theorem with its exact inputs; an
assessment of what it would take to formalize Breusch (Mathlib has Bertrand's postulate but not
its arithmetic-progression version) and of Chebyshev bounds available in Mathlib; if feasible,
a Lean theorem *conditional on Breusch* giving the dyadic bound.

## Direction 4: the sequence. What replaces the primes

The method needs an `L`-function behind the sequence. Which other sequences `a_k` give
irrational, or transcendental, constants `Σ [a_k ≡ 3 (mod 4)] 2^{-k}`? Candidates: primes in an
arithmetic progression, prime ideals of a number field (Hecke characters), sums of two squares
(governed by `χ₄` through Landau), squarefree numbers (Möbius), Beatty sequences `⌊kα⌋` (Sturmian
digits: transcendental by Adamczewski–Bugeaud, but via the Subspace theorem), lacunary
placements. Mathlib's Liouville theory gives the one transcendental case within formal reach:
placing Rokicki's digits at factorial positions, `Σ b_k 2^{-k!}`, yields a Liouville number
(`Liouville.transcendental`), which shows that what blocks transcendence for `ρ` is the dense
placement, not the digits. Deliverables: a classification note; Lean formalization of the
Liouville variant; identification of the next sequence for which the character-sum method
transfers verbatim (primes in a progression, or Gaussian primes).

## How the four fit together

| Direction | Axis varied | Changes `ρ`? | Changes the method? | Formal target |
|---|---|---|---|---|
| 1 | the character | no (new constants) | yes: higher-order Euler product terms | order-3 theorem |
| 2 | the rate | no | yes: polynomial growth in the Abel series | `Ω(n^{1/2-ε})` |
| 3 | approximation | no | no: new input (Bertrand in APs) | conditional dyadic bound |
| 4 | the sequence | yes (new constants) | no: same method, new `L`-functions | Liouville variant |

These four directions explain the first-round outcomes below. For current
priorities see [Choosing the next test](#choosing-the-next-test).

## Outcomes (first round)

| Direction | Formalized (Lean, no sorry, standard axioms) | Note |
|---|---|---|
| 1 | `DirichletCharacter.not_exists_norm_sum_sub_mul_le` (linear case, every nonprincipal `χ`, complex slope); `not_exists_norm_sum_le_of_pow_three` (order 3: unbounded, even the real parts); `Real.irrational_cubicResidueConstant`; simultaneous theorem `not_forall_exists_norm_sum_pow_le` for order `m` | `higher-order.md`: why `m ≥ 4` needs zeros of `L(·, χ^j)`; conditional theorem for squarefree `m`; cancellation for `m = 4, 8, 9` |
| 2 | `IsQuadratic.not_isBigO_rpow_one_half_sub` and the `x`-scale `not_isBigO_primesBelow_rpow`; `RokickiConstant.not_isBigO_card_rokickiDigit_rpow` | `oscillation.md`: exponent `1/2` is the edge of absolute convergence of `χ²`; upper bounds are GRH; one-sided `Ω₋` would need Landau's theorem |
| 3 | `Nat.primeCounting_two_mul_le` (`π(2x) ≤ 28 π(x)`, unconditional); `one_div_two_pow_le_abs_tsum_sub_div_two_pow` (digits vs dyadic approximation); conditional on `BreuschFour`: `|ρ − a/2^m| ≥ 2^{-(28m+55)}` | `diophantine.md`: exact reduction approximations ⇔ periodic stretches; evidence for `μ(ρ) = 2` along `2^n(2^P − 1)`; Breusch formalization estimated at 2000–4000 lines |
| 4 | `liouville_tsum_div_pow_factorial`; `Real.transcendental_rokickiLacunary` (Rokicki's digits at factorial positions) | `sequences.md`: classification of fifteen Rokicki-type constants; the method transfers exactly to progressions cut out by quadratic characters (the prime-square term) and fails where no prime square lies in the class |

Second-round candidates, by direction: (1) formalize the conditional `m ≥ 4` theorem, and
`S_χ ≠ O(n^{1/3-ε})` for cubic `χ`; (2) the one-sided `Ω₋` via Landau's theorem on Dirichlet
series with nonnegative coefficients (not in Mathlib); (3) prove `BreuschFour` in Lean, or `P`
consecutive congruent primes in every `(x, 2x]`; (4) primes in a quadratic progression with the
existing Euler-product file, and Hecke characters once Mathlib has them.

## Outcomes (second round, Direction 2)

| Result | Lean |
|---|---|
| `Σ_{p<x} χ(p) ≠ O(√x/(log x)^A)` for `A > 1` (quadratic `χ`); index scale `A > 1/2`; digit imbalance of `ρ` likewise | `IsQuadratic.not_isBigO_primesBelow_rpow_div_log_rpow`, `not_isBigO_rpow_div_log_rpow`, `RokickiConstant.not_isBigO_card_rokickiDigit_rpow_div_log_rpow` |
| `S_χ ≠ O(n^{1/3-ε})` for `χ` of order 3, both scales; the bounded case is now the `θ = 0` instance of a `θ`-parametrized engine | `not_isBigO_rpow_one_third_sub_of_pow_three`, `not_isBigO_primesBelow_rpow_of_pow_three` |

Where Direction 2 stops: the dominating series diverges at `A = 1`, and `O(√x/log x)` cannot be
excluded by this method (the prime-square singularity is the Mellin transform of
`−½π(√x) ≈ −√x/log x`). The next step is sign-sensitive: `Ω₋(√x/(log x)^A)`, the Chebyshev-bias
direction, follows from Landau's theorem on Mellin transforms of nonnegative functions (not in
Mathlib; a self-contained formalization is the natural next task), while `Ω₊` needs a nonreal
zero of `L(s, χ)` with real part `≥ 1/2` and a twisted kernel (Ingham, Ch. V).

## Outcomes (third round, Direction 4)

| Result | Lean / note |
|---|---|
| **Single-class theorem**: for every `q ≥ 3` and every unit `a`, `[p_k ≡ a (mod q)]` is not eventually periodic, so `Σ [p_k ≡ a]/b^(k+1)` is irrational in every base; a third proof for `ρ` (`classConstant 4 3 2 = ρ/2`). New mechanism: zeros of `L(·,χ)` at `1/2` contribute an algebraic integer `Σ χ̄(a) m_χ` to the `log(σ − 1/2)` coefficient, while the prime squares demand `(1 − ν(a))/2` with `ν(a)` even. | `Nat.not_eventuallyPeriodic_nthPrime_modEq`, `Real.irrational_classConstant`; `single-class.md` |
| Beatty sequences: `[⌊kα⌋ ≡ a (mod m)]` non-periodic for irrational `α`, rational for rational `α`; the constants are irrational (and transcendental by Adamczewski–Bugeaud, not formalizable) | `Int.not_eventuallyPeriodic_floor_mul_emod`, `Real.irrational_beattyConstant`; `beatty.md` |
| Squarefree numbers: every residue word mod 4 occurs among consecutive squarefree numbers (CRT + union bound); every squarefree residue constant is irrational | `Nat.exists_squarefreeNth_mod_four_eq`, `Real.irrational_squarefreeConstant`; `two-squares-squarefree.md` |
| Sums of two squares give irrational constants for the square, prime and parity digits in every integer base at least two. The parity discrepancy is unbounded below at slope one half. | `Real.irrational_sumTwoSq{Square,Prime}Constant`, [unconditional parity proof](verified-program.md#parity-of-sums-of-two-squares), [every nonconstant digit reading of a truncated order of two](verified-program.md#dyadic-dilates-of-the-two-square-count) |
| Gaussian primes: the sector digit `[a ≡ 3 (mod 4)]` for `p = a² + b²` is `χ₈(p)·sgn(Re π₀)`, not a Dirichlet digit; its partial sums are biased positive with `S(x) ~ √x/(2π)` (two derivations), the race of Devin's Conjecture 1.2; irrationality open (needs infinitely many Hecke modes) | `gaussian-primes.md`, `scripts/gaussian_primes.py` |

Where the method transfers (now a theorem, not a heuristic): to any digit cut out by a *single
residue class* of the primes, by the integrality mechanism; to quadratic and cubic digits by the
prime-square and prime-cube terms; to rotation codings by Diophantine approximation; to
squarefree residues by sieve constructions. Where it does not: digits that are infinite
combinations of Hecke modes (the Gaussian sector digit), and unions of residue classes with
`ν(A) = |A|`.

## Round 4 (Claude's choice): sign, parity, rates, elliptic curves

The engine behind every result on this branch is the singularity that the prime squares create
at `s = 1/2`, together with integrality of the contribution of zeros at `1/2`. Four things it
has not yet been asked to do:

1. **Sign** (`General/Landau.lean`, `research/landau.md`). Landau's theorem: a Dirichlet series
   or Mellin transform with nonnegative coefficients has a singularity at its abscissa of
   convergence. With it, positivity plus the prime-square term gives the one-sided
   `Σ_{p<x} χ(p) = Ω₋(√x/(log x)^A)` for quadratic `χ`: the Chebyshev bias *direction*, with no
   zeros and no prime number theorem.
2. **Parity** (`General/Unions.lean`, `research/unions.md`). For a union `A` of unit classes
   modulo `q`, the single-class mechanism gives `x = (|A| − ν(A))/2` with `ν(A)` even. So
   `[p_k mod q ∈ A]` is non-periodic unconditionally when `|A|` is odd, and when `|A|` is even
   and `ν(A) ≠ |A|` the statement is equivalent to a constraint on central zeros: it holds if
   `L(1/2, χ) ≠ 0` for all `χ` mod `q` (Chowla's conjecture).
3. **Rates for a single class** (`General/SingleClassRate.lean`): `π(x; q, a) − π(x)/φ(q)` is
   not `O(√x/(log x)^A)`, `A > 1`, by crossing the flagship with the log-power Abel series.
4. **Elliptic curves** (`research/elliptic.md`, `scripts/elliptic.py`): the digit
   `[a_p(E) < 0]` for CM and non-CM curves, the biases of its partial sums (`√x/(2π)`-type for
   `y² = x³ + x`; Chebyshev-type expected otherwise), irrationality status, and a precise
   conjecture.

## Outcomes (round 4)

| Result | Lean / note |
|---|---|
| **Landau's theorem** (Laplace/Mellin and Dirichlet-series forms) and the **direction of the Chebyshev bias**: `Σ_{p<x} χ(p) < −C√x/(log x)^A` infinitely often for every `C`, `A > 1`, quadratic `χ`; no zeros used, Siegel zeros covered; for `ρ`, ones outnumber zeros by more than `C√n/(log n)^A` infinitely often | `exists_lt_integrable_exp_neg_mul`, `IsQuadratic.frequently_re_sum_primesBelow_lt_rpow_div_log_rpow`; `landau.md` |
| **Parity dichotomy** for unions `A`: the multiplicity relation `Σ c_χ m_χ = (|A| − ν(A))/2`; unconditional for odd `|A|` and by positivity for pairs `{1, a}`, `a` a square; under Chowla for even `|A|` with `ν(A) ≠ |A|`; silent iff `ν(A) = |A|` | `Nat.not_eventuallyPeriodic_nthPrime_mem_of_odd`, `…_of_chowla`; `unions.md` |
| **Rates**: `π(x; q, a) − π(x)/φ(q) ≠ O(√x/(log x)^β)` for `β > 1`, every class and every odd union; one-sided version only conditional (real zeros have mixed-sign weights for a single class) | `Nat.not_isBigO_card_primesBelow_modEq_sub_rpow_div_log_rpow`; `single-class-rate.md` |
| **Elliptic curves**: see `elliptic.md` | numerics and conjectures |

The cross-base boundary route now has an exact prime-word exclusion through dyadic exponent 134 and an all-pairs independence example for the increasing-run model. The prime-specific boundary hypothesis remains open in the checked sources. The pinned 4.36 proof of the logarithmic gap-tail count uses finite square-sieve correlations, CRT, and a sharp logarithmic denominator bound. [Proof index](verified-program.md) · [Gap sieve status](gap-wheel.md)

For each fixed discounted-tail bound, the reciprocals of all qualifying starting primes form a convergent series. All fixed real logarithmic weights also converge and the tail decays faster than every fixed inverse logarithmic power. At each fixed quadratic block length with a positive Hardy–Littlewood lower main term, bounded terminal tails have relative frequency zero among clean blocks. The checked bridge from factor-two Hardy–Littlewood estimates at heights $2^{m^6}$ gives a joint first-height bound. Those diagonal estimates and the Cramér-type terminal-gap input remain unproved. [Brun-type theorem](PrimeGapBrun.lean) · [Quadratic patterns and precise conditional route](gap-wheel.md#what-a-fixed-quadratic-block-can-establish)

The higher-character target has rational rank $1+φ(h)$ for one and the coefficient readings of a character of exact order $h>1$ in any rational basis of the cyclotomic field. The local 4.33 adapter supplies the original-prime run hypotheses. [Rank proof](CharacterCoordinateRank.lean) · [Original-prime theorem](external/CharacterCoordinateRank.lean)

The trace readings equal explicit weighted sums of conjugate character-power readings, and for the order-five character modulo eleven with $\chi(2)=\zeta_5$, at least one of the readings for $\chi$ and $\chi^2$ lies outside $\mathbf Q(\zeta_5)$ in every integer base $b\ge2$. [Closed trace and field-exclusion theorems](external/CharacterTraceRank.lean)

A follow-on to the least-nonresidue mean is the moment of order $1+ε$ for $0<ε<1/99$. The verified individual exponent gives $(33/100)(1+ε)<1/3$ in this range. Extending the three tail estimates to the weighted statistic remains a separate target.

Investigate least higher-power nonresidues among prime moduli splitting in a cyclotomic field. Start with fourth powers after conditioning on 2 being a fourth power, test the candidate class-three density $3F(1/4)$, and isolate the necessary finite Kummer splitting law. For radix eight Lean proves the absolute degree 16 and actual eligible density 1/16 on the prepared 4.33 pin. The [octic and higher dyadic target](DyadicSplittingTargets.lean) records the corrected denominator before conditioning. For other bases account for ramification, conditioning and deleted primes before identifying the series.

On Lean 4.33 the original generating series and its iterated dilates, together with 1, are independent over the rational function field in every integer radix at least two and every characteristic-zero coefficient field. [Actual prime theorem](external/MahlerAllBases.lean)


The genuine least eighth-power nonresidue law passed independent stock Lean 4.33
replay at 186e94c. Among primes $P\equiv1\pmod8$ for which 2 is an eighth
power, the least nonsquare has class-three density ρ. Among the fraction $3/7$
with $T_8<T_2$, the density is the irrational $D_8$, between 0.4470874 and
0.4470876. The quartic eligible population gives $D_4$ between 0.4835492 and
0.4835495. [Closed theorem](external/OcticLeastValues.lean) ·
[Exact intervals](CrossBaseBias.lean) · [Census and conventions](quartic-nonresidues.md).

The fixed-radix family for all k ≥ 2 has independent stock Lean 4.33 replay
at 516974e. The class-three strict-failure limit is $D_{2^k}$ on that
radix's own eligible prime population. The quartic case uses its separate
degree-eight eligible field. [Dyadic family](external/DyadicLeastValueFamily.lean).

For Erdős #251, a candidate rational value of the all-odd-prime mean on
reduced denominator b imposes a modular bound on *every* consecutive prime
block. The finite block 994471 to 995377 excludes b up to 560580.
Unbounded instances of the finite-packet inequality would prove irrationality.
The closed 4.33 Shiu adapter finds arbitrarily late exits from runs in one
residue class for every fixed dyadic modulus and matching length. Terminal
gap-tail control at appropriate exits remains open. [Criterion and fixtures](gap-wheel.md).

The least-sixth-power nonresidue comparison has independent stock 4.33 replay.
Its class-three conditional density is between 0.4604596 and 0.4604598.
Irrationality of the sextic conditional density remains open.

On the tenth-power eligible primes the automatic square test at 5 changes the
baseline to $2\rho-1/2$ and the probability conditioned on distinct first
failures to $(45/11)(\rho-5F(1/10))$. The strict conditional probability
lies above one half and below the baseline. The 4.33 proof supplies the
finite splitting theorem and both genuine least-value events. Irrationality
of the corrected conditional value remains open.
[Closed theorem](external/TenthLeastValuesClosed.lean) · [Exact bounds and census](quartic-nonresidues.md#the-ramified-test-at-five-for-tenth-powers).

[Joint theorem and scope](quartic-nonresidues.md).

For #251, disjoint height boxes with a fixed congruent string and a later
outside-class prime supply distinct right exits. The remaining arithmetic
input is simultaneous control of the discounted tail at such an exit.
[Exit counts, source hypotheses and countermodel](gap-wheel.md#counting-exits-and-controlling-their-following-gaps).

The unbounded generating series of the actual odd primes is transcendental
and satisfies no linear Mahler equation in any radix. Its value at one half
is exactly four times the full Erdős mean minus four. The natural boundary
follows from the unrestricted Pólya–Carlson theorem on paper.
[Precise formal and analytic statements](gap-wheel.md#the-generating-series-of-the-full-primes).

The actual normalized truncation error reveals a growing prefix of prime-count
positions, with an unconditional square-root exponential range on the prepared
4.33 pin. At bit depth three its maximal initial matching prefix has 24 markers.
[Formal statements and finite checks](prime-count-thresholds.md#binary-positions-in-the-omitted-value).

The two ramified signs at three and seven coincide on the 42nd-power
eligible population. Both signs occur with relative natural density
one half. [Joint law](external/FortyTwoDensity.lean).
All remaining odd-prime square signs are independent after removing
the duplicate at seven. The least nonsquare has class-three probability
$2\rho-3/4$. [Closed sign law](external/FortyTwoSigns.lean) ·
[Closed least-value law](external/FortyTwoLeast.lean).

For every even radix the least nonsquare has a geometric law on the
odd primes after deleting forced and repeated tests. The resulting
class-three probabilities are irrational and dense in $[0,1]$ as
the radix varies. Their rational span has dimension two.
[Classification and examples](even-square-laws.md) ·
[Joint law](external/EvenSquareSigns.lean) ·
[Range and equality](external/EvenSquareRange.lean) ·
[Rational relations](external/EvenSquareRelations.lean).

Among even exponents, after taking the prime limit separately for each,
an irrational fraction near 0.1337642792736 give a downward bias. Its
mixed-radix expansion encodes the prime word. Every dyadic interval
has positive limiting frequency. The limiting law has full interval
support and no atoms, yet gives mass one to a set of Hausdorff dimension
zero. Almost every sample is transcendental and has the same binary
normality status as Rokicki’s constant.
[Lean statements and counts](even-square-frequency.md) ·
[Distribution, proof and scope](even-square-distribution.md) ·
[Combined Lean theorem](external/EvenSquareDistribution.lean).
