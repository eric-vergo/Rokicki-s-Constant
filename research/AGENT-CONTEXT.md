# Research agent starting points

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

On assignment or resumption, check the current branch and working tree.
Read [scope and staffing](PROGRAM.md), then the relevant entry in the
[evidence index](verified-program.md) and its actual declaration.
Use the index for verification pins, remaining hypotheses and replay
commands. Compare newer commits and local files with the checked pin.
Flag a conflict before relying on a claim.

**Work in Lean first.** Stage the smallest precise statement about the
intended objects, check imports and definitions, and attempt the proof
immediately. Test boundary cases. Record a specific missing lemma or
counterexample if blocked. Keep numerical checks reproducible and add
short notes after verification. Route paper results below to Lean.

## Where to start

* **Original value.** $ρ=F(1/2)$ is irrational. Transcendence remains open.
  The [native Tau Ceti application](external/MixedSubspace.lean) on Lean
  4.37.0-rc2 proves Ridout at two and Roth finiteness. The
  [4.36 implication](RidoutAtTwo.lean) takes Ridout as input. Check
  reduced denominator greater than one and a nonzero selected entry.
  [Infinite occurrence](verified-program.md#approximations-to-the-original-value)
  for one fixed positive exponent remains open. The
  [signed grid obstruction](SignedGridTargets.lean) charges the product
  of the coefficient magnitudes with bounded term count and small
  doubling order. Use the [closed 4.33 adapter](external/SignedGrid.lean).
  [Every denominator](WideOrderTargets.lean) with error at most
  $D^{-1-ε}$ must have large doubling order under the uniform grid rate.
  [The two-sided residual](WeightedResidualTargets.lean) charges common
  odd factors quadratically. The [native adapter](external/WideOrder.lean)
  at `154ba3d` proves both tests on 4.37.0-rc2. Independent review
  covered 219 fresh modules and stock replay of the adapter.
  The [signed-shift test](shift-convergents.md) at `04061d3` converts
  unbounded residual hits into an equivalent reduced convergent criterion.
  Independent verification of `ea40ffe` passed for 225 fresh native
  modules and stock replay of the adapter. The [finite CLI](check-shift-convergents.py)
  includes nonconvergents. Independent checks covered all reported hits
  through $2^{64}$ for $η=1/4$ and $1/100$ and both low-precision failures.
  The [finite-prime bound](SmoothPackingTargets.lean) at `670f0e6`
  limits reduced residual hits to $O_{S,η}(\log\log X)$ through height $X$,
  uniformly in the real input. The [sharp model and joint 8/9 test](shift-convergents.md#how-sparse-must-hits-be)
  distinguish a general obstruction from evidence for $ρ$. The
  [weight bridge](SmoothBridge.lean) costs exactly $|a|/D$ for the
  mixed test. Independent review of `45ccde4` passed on 4.36 and
  4.37.0-rc2 including stock replay of all ten modules on each.
  Infinite occurrence remains open.
  The [dimension bounds](SmoothMetric.lean) at `deae243` concern sets
  of real inputs. For actual $ρ$, [shifted sums](external/PrimeLagCarry.lean)
  at `221ad5e` have many of both binary digits even under perturbation.
  [Approximation tests and stock checks](verified-program.md#approximations-to-the-original-value)
  cover both results, independently verified at `ca23f01`.
  On $[n,2n)$ the [prime digits](external/PrimeTemplate.lean) differ
  from each rank-periodic template in at least $c_ε n/P^{1+ε}$
  places for all $1≤P≤(\log n)^A$ eventually for each fixed $A≥0$.
  The [uniform budget](PrimeTemplateTargets.lean) allows any model
  mean. For each fixed non-dyadic rational $r$, including $1/3$,
  $ρ-r$ has a [positive lower density of binary changes](external/PrimeTemplateChange.lean).
  The [signed correction bound](external/PrimeTemplateSigned.lean)
  also requires a nonconstant grid. See the [index](verified-program.md#approximations-to-the-original-value)
  for the independent 4.33 checks at `43de518`.
  For $ρ$ itself and $ρ-u/2^t$ with arbitrary integer $u$ and $t≤n$,
  [binary changes](external/PrimeSwitchDigits.lean) number at least
  $\exp(c\sqrt{\log n})$ inside $[n,2n)$ for some $c>0$ and all large $n$.
  Positive lower density for the unshifted value remains open.
  For $D=2^r(2^L-1)$, [shifted block numerators](external/PrimeNumerator.lean)
  need linearly many signed terms in the middle half of the $L$ positions
  above $r$ for each fixed non-dyadic rational shift. See the
  [precision and examples](shift-convergents.md#shifted-block-numerators).
  Author and independent checks passed at `4d9bfbd`.
  Under $|D-2^J|≤2^{J-L}$, [ordinary numerator bits](external/PrimeNearPower.lean)
  recover the prime digits on a proportional interval, with uniform
  discrepancy and signed-term bounds at rounding precision. The
  [product test](PrimeNearPowerProduct.lean) excludes
  $2^{v_2(|a|D)}≥D^ε$ at quadratic accuracy eventually whenever
  $J-L≤\min(1/2,ε/8)J$, even without reduction. See the
  [index](verified-program.md#approximations-to-the-original-value)
  for the `63bc57c` checks and qualifications. The
  [multiplier extension](PrimeMultipleValuation.lean) covers
  $b≤D^{1+δ}$, $|bD-2^J|≤2^{δJ}$ with $δ=\min(1/16,ε/32)$,
  including [large divisors of either sign](PrimeMultipleDivisor.lean).
  At `57ee4de` author and independent replays passed.
  The [moving coefficient test](external/PrimeMovingGrid.lean) allows
  $|bD-A2^J|≤2^{δJ}$, $0<b≤D·2^{δJ}$ with $A>0$ of doubling period
  $0<P≤J^α$ for fixed $0<α<1/6$. It reaches $D=3·2^J-1$ outside
  the preceding test. At `b9f6e9f` author and independent replays
  passed. General denominators remain open.
  The [binary–ternary spacing test](MixedJointTargets.lean) excludes
  close pairs across both exponent axes. [Independent replay](verified-program.md#approximations-to-the-original-value)
  at `0ed0cd8` matched the five interface definitions across three pins.
  [Both closed applications](external/MixedJointNative.lean) also pass
  on 4.37.0-rc2 at `6859af0` in a single kernel. Independent review
  covered 218 fresh modules and stock replay of the joint adapter,
  reusing cached Tau Ceti and Mathlib dependencies.
  [The box theorem](mixed-powers.md#one-period-for-an-entire-box) at
  `9c10b4e` forces one period for every triangle and fixed-ternary row
  in a proportional square. [Native proof](external/MixedBoxNative.lean)
  Independent replay at `26f4d09` passed on all ten new modules
  after fresh elaboration of 223 inputs.
  At `f385c10`, [all-window displacement bounds](mixed-powers.md#displacements-across-disjoint-ternary-windows)
  allow arbitrary ternary bases, differing binary starts and either sign.
  [The native proof](external/MixedSharedNative.lean) counts distinct vectors,
  with independent replay at `63cc628` on all 19 modules after 232 fresh
  elaborations. The [remote-pair theorem](external/MixedFarNative.lean)
  at `e9391c3` bounds the height of a distinct pair using any horizontal
  edge or nonzero determinant in the strip. Independent replay passed
  at `3349a7a` on all eight modules after 229 fresh elaborations.
  [Counting by determinant layers](mixed-powers.md#counting-by-determinant-layers)
  at `74363e2` bounds distinct vectors across windows and actual positions
  within one anchored cluster. [Native proof](external/MixedLayersNative.lean),
  independently replayed at `d67c8c3` on all 16 modules after 237 fresh
  elaborations. Arbitrarily late isolated returns remain open.
  The [weighted test](CarryBlockTargets.lean) at base two applies directly.
  At base four the conclusion for $ρ$ needs a rational affine relation.
  [Clearing a slope](CarryOrderTargets.lean) constrains the order of the
  multiplier. [The prime control](carry-blocks.md#prime-control) is finite.
  See the [audit logs and scope](verified-program.md#approximations-to-the-original-value)
  for the three toolchains.
* **RH and primitive GRH.** The [source comparison](rh-source.md) at
  `180c83d` passed independent review of headers and literal imports.
  The stronger [marker horizon](RHThresholdTargets.lean) and
  [AP transfer](RootAPTransfer.lean)
  still need the respective analytic estimates. No upstream kernel replay.
* **Angular profile.** The [series defining $ρ$](boundary-profile.md) has
  a [uniform boundary profile](DigitBoundary.lean) on the angular scale
  $1-r$. The arc of this half-width captures one quarter of the full
  angular energy in the limit. [Lean 4.36.0 verification](verified-program.md#angular-profile)
  at `4863537` uses the actual prime digit density. Independent replay
  passed for all seven modules at `efa39b2`.
  [Angular modes](boundary-profile.md#angular-modes-and-prime-pairs)
  give a simultaneous [prime lower bound](external/DigitModeLower.lean)
  on Lean 4.33.0 (author stock replay at `8c924f9` over `00d99e5`).
  Use the [snapshot receipt check](check-prime-lag-even-receipts.sh)
  before attaching a 4.33.0 suffix.
  [Peak localization](external/DigitPeak.lean#L14-L21) at `95b743e`
  proves that $(1-r)|F(rz)|→1/2$ for unit $z$ along a sequence $r→1^-$
  exactly when $|1-z|=o(1-r)$. The signed series has a uniform gap
  below one. These are amplitude bounds using PNT and lag one, independent
  of normality. Independent 4.33.0 replay passed all 22 modules at
  launcher `b10259b` with both snapshot guards.
  See [verification](verified-program.md#peak-localization).
  The [wide-arc lower limit](DigitWideArc.lean) is at least one half.
  [Bounded Tauberian recovery](DigitTauber.lean) gives the exact
  [all-lag pair criterion](DigitWeak.lean#L72) for the normalized angular
  law, half atom at zero and half uniform. Author 4.36.0 stock replay passed
  at `8fc3784`. Both sides remain open. A [checked counterexample](DigitPairCounter.lean#L35)
  at `84f5537` has every pair frequency uniform without normality.
  At `84ad310` independent replay passed all 23 angular and six parity
  modules on 4.36.0 and ten modules over the sealed 4.33.0 snapshot.
  The [signed orders](verified-program.md#signed-angular-orders)
  at `ba99696` characterize normality for sets meeting every family
  of positive multiples. For [raw products](verified-program.md#uncentered-angular-orders)
  at `87bb2f6`, any unbounded set works, even powers of two. Limits at all sets of $m$ distinct
  offsets containing zero for a single $m≥2$, with the proved digit
  density, imply all lower orders and the weak angular law for $ρ$.
  Independent 4.36.0 replay at `87bb2f6` passed for all 27 signed
  and 13 new raw modules, with the same 69 inherited objects.
  The actual higher-order limits are open.
* **Sums of two squares.** [Unconditional parity](verified-program.md#parity-of-sums-of-two-squares)
  at `9664aa6` gives unbounded discrepancy from every linear trend and
  irrationality for all bases at least two. The Landau counting asymptotic
  is a separate sufficient input. Independent 4.36.0 stock replay passed
  all 14 modules.
  The [dyadic independence theorem](verified-program.md#dyadic-dilates-of-the-two-square-count)
  at `275fc16` gives irrationality for every nonconstant digit reading of
  the truncated order of two, including the residue-two digit modulo four.
  Independent 4.36.0 verification passed 18 fresh builds and all six
  new stock replays. Possible extension to other prime
  dilations remains separate, with the scaling rule to be checked for
  primes congruent to three modulo four.
* **Pisot bases.** The [prime classification](external/Pisot.lean) applies
  to arbitrary signed weights in the [base field](PisotField.lean).
  Every embedding other than the selected real one must contract the base.
  [The class relations and golden-ratio case](external/PisotField.lean)
  give $F(φ^{-m})∉ℚ(√5)$ [for every $m≥1$](external/PisotPower.lean).
  [Independent replay](verified-program.md#a-noninteger-base-with-a-contracting-conjugate)
  at `24ef6de` covers 4.36 and the closed 4.33 application. This leaves
  transcendence open.
* **Cross-base.** For $s=±1$, $3ρ-sF(1/4)$ is rational iff the
  [local correction](CrossBaseLocalTargets.lean) eventually agrees with
  a periodic binary word. [Prime application](external/CrossBaseLocal.lean)
  Arbitrarily late occurrences in the [four-word union](external/CrossBaseFour.lean)
  would rule out both signs. The separate signed toggle tests compare
  $d_i$ with $d_{2i+1}$ when $d_{2i}≠d_{2i+2}$. Recurrence remains open.
  For $A/(2^tQ)$ with odd $Q$, the [prefix](external/CrossBaseLocalPrefix.lean)
  forces $t≥12283$ for the sum and $t≥12285$ for the difference.
  For either sign the [reduced odd denominator](external/CrossBaseOrbitBound.lean)
  is 15 or at least 9615 with three distinct prime factors in different
  [period layers](CrossBaseLayerTargets.lean). The [signed orbit test](external/CrossBaseOrbit.lean)
  rules out 2895, which meets the three-layer condition alone.
  The [Farey bounds](CrossBaseFarey.lean) also apply without prime-run inputs.
  At 15, long late constant or alternating runs have [aligned starts](external/CrossBaseSync.lean)
  and [common left contexts](external/CrossBaseRunContext.lean) for equal
  initial pairs. The [race residue](external/CrossBaseRace.lean) predicts
  every late constant triple at doubled indices. Violations arbitrarily
  far out remain open.
  The [eighth-period prime adapter](external/CrossBaseEighthPeriod.lean)
  gives $Q∣15A$ if $Q∣4^{8L}-1$, $L$ odd, $Q>0$, and
  $3ρ±F(1/4)=A/(2^tQ)$. The [negating rotation adapter](external/CrossBaseOpposite.lean)
  gives the same conclusion for $Q∣3(4^N+1)$ at any $N>0$, as does the
  [mixed column argument](external/CrossBaseColumn.lean) for
  $Q∣(4^{2^a L}+1)(4^L-1)$ with odd $L$.
  The [two-scale adapter](external/CrossBaseQuartet.lean) excludes all
  $Q∣(4^N+1)(4^M+1)$ with positive $N,M$ and $2M∣N$.
  See the [index](verified-program.md#results-for-the-research-program)
  for replay and independent review. [All-period descent](CrossBaseDescent.lean)
  gives a common fixed reading. [Two equations](CrossBaseDescentExample.lean)
  can hold without a third. The [sixteenth-period test](check-cross-base-sixteenth.lean)
  is diagnostic only. The [branch results](CrossBaseEscapeCheck.lean)
  leave occurrence in the prime stream open. Neither sign is known irrational.
* **Prime class inputs.** [Centered leads and local costs](verified-program.md#prime-class-inputs)
  passed direct Lean 4.33 at `a5b9806`. Every fixed $q>0$ and every binary
  partition of its reduced classes satisfy [the cost bound](external/PrimeClassPacketTargets.lean)
  with exponent $2A+6$ for natural $A$. Only the lead needs centering.
  [Finite energy and variance](PrimeClassFiniteCheck.lean) independently
  passed at `2f4ea61`. Independent Lean 4.33 stock replay of the standalone
  [Chebyshev assembly](check-prime-class-words.sh) at `cf70e4e` passed
  all 59 modules and 53 standard axiom reports, including Legendre digits.
  **Unequal class sizes.** [Weighted costs](external/PrimeClassWeightCost.lean)
  and the [rational slope inputs](external/PrimeClassWeighted.lean)
  passed direct Lean checks through `6b83958`. Joint replay is pending.
  The weight may vanish except at a single class. Frequent word counts
  at unequal densities remain open. The [rational slope](PrimeClassSlopeTargets.lean) uses
  $0<a<m$ and $m\#\{u:w(u)=1\}=a\varphi(q)$. For $h_i$ the floor of
  $\sum_{j<i}(a-mz_j)/m$, adjacent heights differ by at most one.
  In the [return argument](PrimeBinaryHeight.lean) $h_x=h_i<h_j=h_y$
  suffices for strictly opposite raw sums on $[x,j)$ and $[y,i)$.
  Allow one extra unit for the discrepancy of the rounded height.
  See [the multicolor direction](verified-program.md#prime-class-inputs)
  for the case $d=1$ and the [uniform lead](external/PrimeClassVariation.lean).
* **Balanced binary readings.** [Transfer and indexing](verified-program.md#binary-readings-of-reduced-classes)
  at `641f5dd`, `50f7cf8` and `9881acc` passed direct 4.33 checks
  through [floor decoding](PrimeClassDecoding.lean). The [word law](PrimeBinaryWordTargets.lean)
  uses one threshold for omitted starts and multiplicity. Both reduced
  and full prime streams are covered, including imprimitive quadratic
  readings. The [final application](external/PrimeClassWords.lean)
  and the [inputs](external/PrimeClassInput.lean) passed independent stock replay at `cf70e4e`.
  **Next multiplicity target, open.** For every fixed $A≥0$, try
  $\min\{\exp(c\sqrt{\log n}), n/(2^k(\log n)^B)\}$ for every
  $1≤k≤(\log n)^A$, allowing $B$ to depend on $A$. Keep omitted
  starts additive in [the visit count](PrimeBinaryVisits.lean#L45-L59)
  while charging exits separately. When the threshold drops below one
  this would give only a support bound. For unbalanced partitions a
  separate argument would have to center the signed weights.
* **Frequent prime words.** [Shell counts](verified-program.md#frequent-prime-words)
  at `d0fab84` give $k+3$ different complete words for $k≥3$, each with
  at least $T=\exp(c\sqrt{\log n})$ overlapping starts whenever $2^k≤n/T^2$,
  simultaneously in every late shell $[n,2n)$. Each list of size $k+2$
  misses many starts up through any fixed power of $\log n$. The basic
  $k+1$ result at `b6989d0` passed 11 independent 4.33 stock replays.
  At `d0fab84` all 19 modules passed author and independent fresh 4.33
  checks and stock replay, including the cyclic control.
  **Open model test.** Concatenate $W_m=(110)^m(11000)^m$ for $m=1,2,\ldots$.
  Verify the seven-word length-four bound and all three inputs, including
  the common-mean budget using phase means $-1/3$ and $1/5$. Only the
  [finite cycle](PrimeWordFlow.lean) is checked.
  **Square-root gain.** [First visits](verified-program.md#opposite-returns)
  force opposite signed returns for small lists covering the shell.
  The [finite proof](PrimeWordLoopBinary.lean) at `913fab8` forces
  $2k≤t^2+1$ with at most $k+t$ words in those walks. The [assembly](external/PrimeWordGain.lean#L18-L28)
  at `7e5697b` gives $k+⌈\sqrt{2k-1}⌉$ frequent words for $2^k≤n/T^2$,
  $T=\exp(c\sqrt{\log n})$, and at least $T$ omitted starts for lists
  with $t^2+1<2k$ through every fixed polylogarithmic length.
  Author and independent fresh builds and stock replays passed for all
  39 modules on 4.33, with 64 standard-only axiom reports. The weaker
  $k+\sqrt{k/3}$ assembly at `0244ef0` passed independent fresh and
  stock replay of 39 modules. The [matching construction](PrimeWordExtremal.lean#L70)
  at `41a8b9e` attains the exact minimum for arbitrary binary streams
  under the two-return hypothesis. Intervening visits are allowed.
  No sharpness is claimed for $ρ$. Author and independent 4.33 strict
  builds and stock replay passed all 14 modules, with the first four
  minima independently enumerated as 2, 4, 6, 7. See the
  [graph reduction and related results](opposite-returns.md).
  **Unequal densities.** With integer weights $a-mz_i$, $0<a<m$,
  [two returns](PrimeWordSlopeFloorTargets.lean) force
  $k+t≤m⌊(t+1)^2/4⌋$. This is [exact](PrimeWordSlopeCapacity.lean#L64)
  in arbitrary binary streams for $a=1,m-1$. At `0438fe6` the author
  checked 26 fresh builds and serial stock replays on 4.33, with 25
  standard-three reports. Independent replay is pending. See the [finite scope](verified-program.md#rational-return-slopes).
  Next [compare](PrimeWordSlopeSeventhsTargets.lean) $1/7$ with $2/7$
  at $k=25$. The predicted minima 28 and 29 await the second lower bound.
* **Actual prime pairs.** At `b233efc` direct Lean 4.33 checks prove
  [01 and 10 separately](external/PrimeSwitch.lean) at all positive rank lags
  $d≤(\log n)^A$ for each fixed real $A≥0$, with both endpoints in
  $[n,2n)$ or $[0,n)$. Each count is at least $\exp(c\sqrt{\log n})$
  eventually, with one $c>0$ independent of $A$. All 26 modules passed
  author and independent stock replay. On the same
  ranges, the [rational affine proof](external/PrimeSwitchAffine.lean) at
  `75a8f5f` covers every fixed nonzero rational slope and rational shift
  with an absolute exponent constant. All ten modules passed author and
  independent stock replay. [Common digit means](external/PrimeSwitchUniform.lean)
  at `66be741` give positive lower density for each direction in both
  shells and prefixes at gap one for $7ρ-1/7$ and $3ρ-1/3$, and at
  every fixed positive $h∣H$ for $ρ-1/(2^H-1)^2$ with fixed $H≥2$.
  All 17 modules passed author and independent stock replay.
  At `60b616b` the [moving-range theorem](external/PrimeMersenne.lean)
  covers $p(ρ-1/q^2)$ with $q=2^H-1$, $p(2^h-1)∣q$ and $p,h>0$.
  For some $c,κ>0$, eventually both directed counts in both intervals
  are at least $cn/(Hq^2)$ simultaneously for $2≤H≤κ\sqrt{\log n}$.
  All 28 modules passed author and independent stock replay.
  See the [exact excess and open generalization](verified-program.md#directed-unequal-pairs).
  Positive density of switches at $ρ$ remains open.
  For every $ε>0$ one $c_ε>0$ works for all fixed
  real $A≥0$. Eventually, uniformly in rank lag $1≤d≤(\log n)^A$, the
  [counts](PrimeLagTargets.lean) of 00 and 11 within $[n,2n)$ are each
  at least $c_ε n/d^{1+ε}$. The [shell and fixed-lag prefix proofs](external/PrimeLagNearLinear.lean)
  passed direct Lean 4.33 checks at `69b3d72`. The [width](PrimeLagHighWidthTargets.lean)
  is $⌈112896r d^2\log n⌉$ with exponent $2r/(2r-1)$ for each fixed $r≥2$.
  Author and independent stock replay passed at `00d99e5` with
  `bash research/check-prime-lag-even.sh`. The [exact $1/d$ implication](external/PrimeLagOffCenter.lean)
  passed author and independent stock replay at `6a301a7` and still requires
  [offTailLaw](PrimeLagHighOffCenterTargets.lean). The [scalar obstruction](PrimeLagHighBarrier.lean)
  applies to finite lists of even moments. Limiting frequencies remain open.
  [Shell and prefix quantiles](external/PrimeLagPack.lean) passed direct
  checks at `d90300f`. Every nonempty $S⊆[1,D]$ has one lag with both
  counts at least $c_ε n(|S|/D)^{1+ε}$ in the same logarithmic range.
  In $[D,2D]$ only $O_ε(KD^ε)$ lags can have either count $≤Kn/d$.
  For an absolute small $K>0$ they are [odd multiples of one integer](PrimeLagPackBadTargets.lean).
  Author and independent stock replay passed at `d90300f`. For
  $g=\gcd(d,e)$ and $d/g+e/g$ odd, the [two-lag shell and prefix bounds](external/PrimeLagCycle.lean)
  give both counts at one lag at least $(1/2-η)gn/(d+e)$ for each $η>0$
  in the same range. [Doubling](external/PrimeLagCycleSharp.lean) gives
  both counts at least $(1/6-η)n$ at one of $d,2d$. Two bad lags in
  $[D,2D]$ with fixed $0≤K<1/5$ must have the same power of two dividing
  them exactly. Author stock checks passed at `36a608d` and `bef1951`.
  Independent replay passed at `bef1951`. Next test the endpoint
  $K=1/5$ away from $\{1,2\}$ using the quantitative progression error.
  The [conditional transfer](external/PrimeLagIntervalAdapter.lean) at
  `7641cba` gives $c/d$ throughout the logarithmic shell range and for
  fixed lags in prefixes from one good width per lag.
  The [signed average](PrimeLagIntervalTailTargets.lean) over $D≤m≤CD$
  would supply such a width. This estimate is open.
  The independently checked $d^{4/3}$ [shell proof](external/PrimeLagFourThirds.lean)
  and [fixed-lag prefix bound](external/PrimeLagFourthPrefix.lean) passed
  author and independent Lean 4.33 stock replay at `d7bded9`. The [projection](PrimeLagBandProjection.lean)
  and [weighted fourth moment](external/PrimeLagBandWindow.lean) use the same
  [physical width](PrimeLagBandParameterTargets.lean) $⌈140001 d^2\log n⌉$.
  Run `bash research/check-prime-lag.sh --window` for the combined replay.
  The [graph bound](PrimeLagTensorGraph.lean) and
  [signed sums at distinct shifts](PrimeLagTensorEvent.lean) passed individual
  stock checks at `7c72161`. The [complete unit moment](PrimeLagHighMoment.lean)
  and [even transfer](PrimeLagEvenTransfer.lean) passed direct checks through
  `07c02c0`. See the [near-linear statements](PrimeLagEvenTargets.lean),
  [weighted moment](PrimeLagHighWindow.lean) and [projection](PrimeLagHighProjection.lean).
  Independent stock replay at `29cec70` covers the [conditional transfer](external/PrimeLagFourth.lean)
  and finite band tests. The [quadratic proof](external/PrimeLagQuadratic.lean)
  and [prefix bound](external/PrimeLagQuadraticPrefix.lean) passed author
  and independent replay at `219e185`.
  The [higher-moment proof](external/PrimeLagPower.lean)
  and its [prefix version](external/PrimeLagPowerPrefix.lean) with loss
  $d^{2+ε}$ passed [author and independent stock checks](verified-program.md#short-intervals-and-consecutive-signs)
  through `065942c` and together with the public tuple wrapper
  from `499d9b5` at `219e185`. The [prime application](external/PrimeLag.lean) gives the
  quarter lower bound for every polylogarithmic physical window width.
  Limiting frequencies and positive lower densities for 01 and 10 remain open.
* **Normality.** The [single score](PrimeXorTargets.lean) tends to zero
  exactly under binary normality by the [Lean proof](PrimeXor.lean).
  The limit for the actual prime signs remains open. The
  [reciprocal floor](ReciprocalXor.lean) rules out that kernel.
  For **any binary stream on the actual odd-prime positions**, fix a set
  $S$ of [retained support sizes](PrimeXorOrderTargets.lean) after
  canceling repeated sign indices. The exponential score detects
  normality for every stream iff $S$ contains a positive multiple
  of each positive integer by the independently replayed
  [classification](PrimeXorParity.lean).
  [Examples](PrimeXorOrderExamples.lean) include factorials for $ρ$
  and a nonnormal stream passing the powers of two.
  [Kernel transfer](PrimeXorKernel.lean) preserves score vanishing
  for each stream and each $S$ under every [positive nonincreasing
  integrable weight](PrimeXorKernelTargets.lean) finite at zero.
  The [joint classification](PrimeXorJoint.lean) for a fixed positive
  nonincreasing weight finite at zero detects [ordinary binary normality](GapWordNormality.lean#L93-L94)
  on every stream iff the weight is integrable and $S$ meets the
  [multiples condition](SparseWalshTargets.lean#L14-L15).
  [Exact statement](PrimeXorDivergenceTargets.lean#L43-L45) and
  [parity comparison](PrimeXorNoFourTargets.lean). Direct Lean checks
  and both author and independent stock replays passed through `c84a94b`.
  [Verification and finite controls](verified-program.md#averaged-short-prime-races-and-a-single-numerical-test)
* **Erdős #251.** [Forecasts](verified-program.md#one-future-gap-and-matching-packets)
  and the [weighted count criterion](PrimePairBand.lean) leave irrationality
  open. The [triple moment](PrimeTripleMoment.lean) supplies $F^2≤CNW$.
  The [uniform factorial moment](GapSmallTailTargets.lean) gives a quadratic
  [small-tail bound](GapSmallTail.lean) at every nonnegative threshold.
  [Moving tuples](PrimeMovingTuple.lean) allow arbitrary shifts for
  each fixed dimension with [exceptional pair control](PrimeDifferenceCutoff.lean).
  For any fixed positive packet length, $o(\log N)$ distinct
  [packet numerators](GapPacketThin.lean) capture only $o(N)$ starts.
  The same holds for [tail intervals](GapMovingTail.lean) of width
  $o(\log N)$. For $δ→0$ with $δ\log N≥1$, any $δ^{-s}$ intervals
  of radius $δ\log N$ capture only $o(N)$ starts for fixed $s<1$
  by the [cover theorem](GapCoverDimension.lean). The
  [entropy rate](GapEntropy.lean) gives $H(⌊G_i⌋)∼\log\log N$.
  For each [fixed block of $k$ integer tails](GapBlockEntropy.lean)
  the limit after division by $\log\log N$ is $k$.
  The [conditional entropy criterion](GapEntropyPhase.lean) still needs
  an additive lower bound. Two successive integer tails
  [recover each odd-prime gap](GapTailDecode.lean).
  The [phase collision criterion](GapCollisionGain.lean) leaves
  $\liminf_N(\log N)C_t(N)≤8/9$ open for every fixed $t≥1$.
  [One moving period](GapMovingPhase.lean) suffices.
  The independently replayed [finite packet criterion](GapPacketCollisionTargets.lean)
  needs one open liminf estimate for a statistic of finitely many
  consecutive gaps on each shell. [Lean proof](GapPacketCollision.lean)
  and [finite checks](check-gap-entropy.py).
  The shorter [past signature tests](GapSignatureTargets.lean) use
  zero-based ranks and collisions within the same phases. The
  [rank input](GapSignatureRank.lean) is open and follows from the
  [collision input](GapSignatureCompare.lean).
  For the [single short rank test](GapRankTargets.lean) with a slower
  period, the [prime lower bound](GapRankLower.lean) gives every fixed
  exponent below one and the [upper bound](GapRankCeiling.lean) is
  logarithmic. The [attained minimum](GapRankMinimum.lean) has exponent
  one. A [limsup of at least $1/2$](GapRankMinimumTargets.lean) after
  division by $\log N$ remains open. [Hand check](gap-intensity.md#past-signature-rank)
  The [untagged stride-two test](GapRawStrideTargets.lean) permits
  trimming an arbitrarily small fraction. The critical scale
  $(c\log N)^k$ for every $0<c<e/2$ remains open. At the short depth
  [every power below k](GapRawTrimTargets.lean) works unconditionally
  for each fixed length $k$ and stride. [Stride one fails](GapRankFixed.lean)
  for the untrimmed tagged test at the short depth. See the [evidence](verified-program.md#one-weighted-count-of-future-primes)
  for the order of limits and the review boundary.
  The [Shannon test](GapWordShannonTargets.lean) follows from the
  raw moment input. [Unmodded pair words](GapUnfoldedTargets.lean)
  dispense with a reference distribution, label depth and phases,
  charging $k+1$ letters for $k$ disjoint gap pairs.
  At `5510a76` the [actual entropy](GapPairRate.lean) is asymptotic
  to $k\log\log N$ for fixed $k>0$. A uniform strict saving over the
  geometric upper bound holds for total information.
  The [retained bound](GapPairRetained.lean) at `ec5f220` requires
  $k=Ω(\log\log N)$ even with trimming, author stock passed.
  At `0d5af76` the [additive deficit](GapPairAdditive.lean) is bounded
  for each fixed $k$ on actual primes, author strict and stock pass.
  At `8dbf4a9` the [growing length law](GapPairGrowing.lean) yields
  $H_k/(kℓ)→1$ for every eventually positive $k^5=o(ℓ)$ with
  $ℓ=\log\log N$. Author strict and stock checks passed, including
  119 standard-only queries. Independent Lean 4.36 replay passed
  for 56 fresh modules and 141 matched, with four CLI trees matched.
  At `defb7a0` the [short-tuple bound](PrimeShortTuple.lean) has
  polynomial cost per shift in the dimension and difference budget.
  At `0e47f60` the [pair entropy ratio](GapPairExtended.lean) tends to
  one for every eventually positive $\log k=o(ℓ)$. The [finite bound](GapPairFinite.lean)
  gives $H_k≥k(ℓ−38\log ℓ)$ through $k≤ℓ^2$. Author strict Lean
  elaboration and stock replay passed with 133 standard-only reports.
  Independent Lean 4.36 replay passed at `12a7334` with 12 fresh
  and 197 matched modules, 133 standard-only reports and four matched
  CLI trees. The additive threshold for #251 remains open.
  At `337026f` the [fixed-modulus replacements](GapLiftCriticalTargets.lean)
  realize an interval of targets at edit rate $\limsup E_n\log\log n/n≤\log 2$.
  [Offset agreement](GapLiftOffsets.lean) holds for any common
  $o(\log\log n)$ offsets in $[0,n]$ outside $o(n)$ starts. The
  [lower rate](GapLiftSharpTargets.lean) holds for almost every target
  under two-sided logarithmic displacements. Individual rational targets
  have only the upper result. Author strict and stock checks passed on
  4.36 for 18 additions, all 155 queries standard-only. Independent
  verification passed on 18 fresh and 225 matched modules, the 155
  queries, all four CLI hash checks and the finite control.
  At `e6178cf` the [rational construction](GapLiftComposite.lean)
  has infinitely many composite entries and $O(n/\log n)$ changed
  prime-valued entries on each late shell. The [typical composite
  count](GapLiftTypical.lean) attains normalized limsup $\log 2$.
  Author strict and stock checks passed with 165 standard-only queries.
  Independent replay passed with seven fresh and 246 matched modules,
  165 standard-only reports and four matched CLI trees.
  At `5ece7f4` [one critical-rate replacement](GapLiftWheelTargets.lean)
  preserves every fixed modulus eventually. The rational witness has
  total $q>S$ with $q−S$ not dyadic, identical $ρ$ and any prescribed
  initial bit coordinates. [Every all-index rational residue weight](GapLiftReadTargets.lean)
  changes the reading by a rational at any integer base $b≥2$ (`a30c42e`).
  Author strict and stock checks passed on nine new modules, all 182
  queries standard-only. Independent replay passed on nine fresh and
  254 matched modules with all 182 reports standard-only and four CLI
  trees matched by hash. [Coprime-filtered readings](GapLiftFilterTargets.lean#L37)
  at `09a4883` have a rational affine correction with exponent equal to
  the prime retained count minus the replacement retained count before
  alignment. [Both signs occur](GapLiftShift.lean#L32). [Mixed families](GapLiftFieldTargets.lean)
  generate identical fields over $ℚ$. Author strict and stock passed on six
  new modules, 189 standard-only reports. Independent review passed six
  fresh and 263 matched modules, all 189 reports, seven CLI hashes and
  the base-five shift controls for moduli 1, 3 and 23.
  [Balanced switches](GapLiftSwitchTargets.lean#L21) at `e28cfaa`
  make all higher-base full sums of one replacement algebraically
  independent at any prescribed binary total in an interval.
  [One rational specialization](GapLiftSourceTargets.lean#L38)
  keeps $ρ$ and the critical sparse bounds. Its independence field
  contains all actual full sums and both residue families. The
  witness can depend on countably many extra field generators.
  No independence of the true prime sums follows. Author strict and
  stock passed for 12 new modules, 205 standard-only reports.
  Independent 4.36 replay passed all 12 new modules, 269 matched
  modules with import closures, 205 standard-only reports, seven CLI
  hashes and the finite switch at index 281.
  The [coprime rectangle](GapBoxTargets.lean#L29) at `d8eb709` prescribes
  two full sums at once, with upper edit rate $\log(bc)$ and a matching
  area-zero bound below that rate for arbitrary bases $b,c≥2$.
  [Two rational totals](GapBoxRational.lean#L55) preserve $ρ$ and
  [mixed residue fields](GapBoxReading.lean#L65), without deciding #251.
  Author and independent strict and stock passed on 15 new modules,
  with 281 matched modules and closures, 228 standard-only reports,
  seven CLI hashes and 867 signed grid checks.
  At `7716c88`, the [changing lattice](GapLatticeTargets.lean#L45)
  gives the same product-rate rectangle for **all** $2≤b<c$, including
  [bases 2 and 4, or 4 and 6](GapLatticeRectangle.lean#L53). The same
  sequence realizes both coordinates. Author and independent strict
  and stock passed on 11 new modules, 296 matched prior modules and
  closures, 245 standard-only queries, seven CLI hashes, two exact
  retries and 6,930 signed inputs.
  [Countably many bases](GapChannelTargets.lean#L32) at `b8b811f`: one
  replacement per $M,N,A,T$ has [rational and algebraic loci exactly
  $A$](GapChannelControls.lean#L14) among $b≥2$. Off $A$ the sums are
  jointly algebraically independent over the source field with extra
  countable generators $T$. Prefix, $ρ$, fixed congruences, tiny
  displacements and density-zero edits persist. Infinitely many terms
  are composite. No uniform logarithmic rate and no conclusion on the
  actual sums. Author and independent strict and stock passed on 13
  new modules, 307 prior modules and closures matched, seven CLI hashes,
  270 standard-only reports and 11 × 14 × 4 exact controls.
  [Growing moduli](GapModTargets.lean) at `9fb4f51` give an
  unconditional interval at $Q(i)≤c\log\log i$, a simultaneous
  [wheel](GapModWheel.lean#L95), and nullity below edit rate
  $\log 2/(1-θ)$ for moduli of logarithmic order $θ<1$. Matching
  upper bounds at intermediate powers require [uniform prime
  spans](GapModTargets.lean#L21). [Local clusters](GapModLocal.lean)
  can exclude positive measure with unrestricted edits. For increasing
  replacements with logarithmic displacement, an [aligned dyadic
  modulus](GapModDyadicTargets.lean#L31) at least a constant times
  $\log i$ gives nullity unconditionally in [one 4.33 kernel](external/GapModDyadic.lean#L27).
  No exclusion of individual rationals. At `6817710` independent 4.36
  strict and stock replay passed all 25 new modules, with 320 prior
  closures and seven CLI hashes matched and 299 standard-only queries.
  Both 4.33 modules passed author and independent strict and stock
  replay against prepared imports, with five standard-three reports.
  The independent finite check confirmed the 153-word bound.
  [Rational differences on moving grids](verified-program.md#rational-differences-on-a-growing-binary-grid)
  at `4d384e8` allow the exponent to fluctuate independently for
  every sequence and index. The [whole family](external/GapGridFamily.lean#L14)
  is null, has simultaneous binary returns relative to $S$, and has
  exactly the dyadics as rational differences. The [finite window
  bound](GapGridWindow.lean#L37) and [one-sided sparse criterion](GapGridQuiet.lean#L36)
  need no BFT input. No suitable rational witness is known.
  Author and independent 4.36
  and prepared 4.33 strict and stock checks passed for 13 and six
  modules respectively, with the actual BFT import and both controls checked.
  [Individual rational corrections](verified-program.md#individual-rational-corrections-and-the-exact-edit-rate)
  cost at least $\log 2$ in lower shell edit rate for infinitely many
  one-sided logarithmic raises. No congruence or monotonicity is
  required. The [increasing examples](GapGridExact.lean#L50) attain
  this limit for edits and composites at each non-dyadic rational
  correction in a positive interval. This prescribes $u-S$, leaving
  #251 open. At `c4bd889` author and independent Lean 4.36 strict
  builds and stock replay passed all five additions. The independent
  check confirmed the periodic control and all 345 axiom reports.
  [Growing dyadic tests](verified-program.md#individual-costs-on-growing-dyadic-grids)
  at `d8b35ae` give the aligned-prefix lower constant $\log 2/(1-θ)$.
  At rate $\log 2$, a rational correction forces almost all edits to fail
  congruence modulo $2^{\lfloor θ\log_2\log n\rfloor}$ for every fixed $θ>0$.
  The [increasing examples](GapGridShare.lean#L38) exhibit this alongside
  eventual agreement at each fixed modulus. A rational total at that rate
  with a positive compliant fraction arbitrarily late would prove #251.
  The [matching upper](GapGridPower.lean#L51) for $0<θ<1$ requires
  the unproved uniform span bound at that power.
  All eight modules passed author and independent strict builds and
  stock replay. The independent check confirmed the 357 axiom reports,
  all 27,936 cases and the periodic example.
  The [two-gap conditional test](GapInnovationTargets.lean) implies the
  critical scale by a folded geometric reference bound. Its empirical
  $5/4$ estimate remains open. The [finite wheel model](GapWheelBudget.lean)
  attains this budget using fresh future units. [Actual finite tests](gap-intensity.md#the-empirical-two-gap-test)
  at the listed shells exceed it.
  [Local coprimality](GapRankLocal.lean) suffices to realize every even
  two-step transition but does not give prime frequencies.
  [Formulas and controls](gap-intensity.md#fixed-signature-words).
  Independent Lean 4.36 replay passed through `5510a76` across
  181 modules, 104 standard-only axiom queries and the four launcher
  CLIs. Separate arithmetic reproduced all eight Shannon scores at
  $N=65536$, $L=5$, three letters on the same 65532 starts.
  The standalone `f69c589` two-gap test also passed review.
  At fixed logarithmic scale the [raw mean test](GapLogEquivalence.lean)
  is equivalent to positive upper switch frequency for that multiplier.
  The [input](verified-program.md#one-weighted-count-of-future-primes)
  still needs the weighted upper bound or suitable small-mass subsequences.
* **Deletions.** The [actual-reading criterion](DeletionActualTargets.lean)
  has an explicit Mahler exception. A relation beyond forced affine
  identities remains missing. The [quadratic certificate](deletion-order.md#quadratic-kernel-certificate)
  is finite. [Checked scope](verified-program.md#distribution-of-the-individual-prime-limits)
* **Lean 4.33 adapter.** Use the [private build](verified-program.md#6-external-formalizations)
  with `--fresh` when other checks need the prepared cache. Author
  and independent clean builds at `8630127` passed, including separate
  stock replay of 12 selected modules.
* **Other routes.** Use the [milestone map](verified-program.md#coverage-of-the-six-program-milestones)
  and [open questions](verified-program.md#7-open-questions). Check
  explicit inputs before using a conditional transfer or a finite experiment.

## At a result or correction

The lead updates the evidence index with the exact scope, proof or
blocker, test command, pin and review state. Refresh this map and any
affected role instructions when their guidance changes. The reviewer
checks the real artifacts independently and reports the verified pin
and boundaries. Send the coordinator and affected active workers the
changed claim, path, pin and outstanding input. They recheck that
source before continuing dependent work.
