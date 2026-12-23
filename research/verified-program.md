# Theorem and evidence inventory

Authors: Eric Vergo, OpenAI Codex, Claude (Anthropic).

This file lists what the branch `research/general-character` establishes and how firmly. It
lists the conditional inputs and the open questions. It makes no claim of novelty. Many items
are formal versions of classical facts.

For a new or resumed assignment, use the [research agent starting points](AGENT-CONTEXT.md).

For the [companion RH directions](PROGRAM.md#arithmetic-tensor-geometry-and-the-companion-rh-results),
the [source comparison](rh-source.md) at `180c83d` matched both RH and
primitive GRH headers, the trivial-zero definitions and 1,081 OAI files
in the solution's literal import closure at `0a7d702`. Both local and
temporary-fetch checks passed with matching receipts. Independent
source session 64699 exited zero at `180c83d` with notes at `8696f92`.
It confirmed the headers and trivial-zero definitions, eight release
files, 1,081 OAI modules, 2,597 local import edges, 437 distinct external
names and six local transfer files. No upstream comparator or kernel verification.
The [marker horizon](RHThreshold.lean) and [unbalanced-period estimate](RootGridGrowth.lean)
retain explicit prime-count inputs. See also the
[tensor tests](#character-matrices-and-the-transfer-across-places).

### Approximations to the original value

**Open.** The [headline question](PROGRAM.md#transcendence-of-the-original-value)
concerns the value $ρ=F(1/2)$. The [formal-series results](external/CharacteristicZero.lean)
do not decide it. Multiplication by $1-2z$ preserves transcendence of a
series over the rational function field while forcing its value to vanish
at $1/2$.

Write the reduced denominator as $D=2^nq$ with $q$ odd. For every
algebraic irrational, [Ridout’s theorem](https://doi.org/10.1112/S0025579300001182)
forces $q>D^{1-ε}$ eventually for each fixed $ε>0$ among approximations
of error below $D^{-2}$. Otherwise multiplication by $|D|_2=q/D$ gives
error below $D^{-2-ε}$. Thus **infinitely many** exceptions for one
fixed $ε$ would suffice. The [two-adic convergent criterion](RidoutAtTwo.lean#L18-L77)
also allows large powers of two in the numerator. Both tests require
reduced denominator greater than one. [Integer exceptions](RidoutBoundary.lean)
explain why. The [single-form reduction](RidoutSubspace.lean) at `ef6af9e`
is included in `bash research/check-ridout.sh`. Independent elaboration
and stock replay passed on 4.36 for all 19 modules through [ordinary
Roth](RothFinitenessTargets.lean), including the fixed-shift criterion.
All twelve axiom checks reported only the standard three.
The infinite-occurrence hypothesis is open.

**Finite check.** Of 116,439 certified convergents with $D>1$ from the
400,000-bit interval, at $ε=1/100$ the numerator test has 28 hits
(last index 180) and the denominator test 37 (last index 343).
[Reproduction and thresholds](transcendence.md#a-two-adic-test-at-the-ordinary-convergents)

**Mixed powers.** The [symmetric test](mixed-powers.md) uses fixed
rational forms for numerator and denominator on shared integer
coordinates. The [4.36 proof](MixedPower.lean) at `62dd976` has two
[explicit inputs](MixedPowerTargets.lean#L23-L47), the one-form
Subspace Theorem and infinitely many qualifying approximations.
Independent elaboration and stock replay passed on all five 4.36
modules in `bash research/check-mixed-power.sh`, including the
[binary–ternary return](MixedReturn.lean) implication. Both axiom checks
reported only the standard three.
[Independent finite checks](mixed-powers.md#exact-check) cover
10,584,064 binary–ternary shifts and 2,281,582 products of three and
five. These finite checks cannot establish infinite occurrence.

**Spacing of mixed returns.** At `0ed0cd8`, the
[prime obstruction](external/MixedSpacing.lean) excludes two distinct
exponentially close hits in a logarithmic box, with a polynomial
separation at fixed ternary exponent. Its precision parameter
is uniform down to binary depth zero. [Statements](MixedJointTargets.lean)
and [hand check](mixed-powers.md#spacing-of-binaryternary-returns).
The [4.37.0-rc2 size theorem](external/MixedShiftSize.lean) discharges
the growth premise of the 4.33 implication for the actual multiplier
tolerance. For this split verification, author elaboration passed
there and on the portable 4.36 modules, with only the standard axioms.
Author and independent fresh elaboration and stock replay covered
four native modules, nine on 4.33 and nine on 4.36. Independent checks
reported only the standard three axioms at 4, 8 and 6 endpoints respectively.
All five printed definitions matched byte for byte on the three pins.
This verifies the interface for mathematical composition across kernels.
Independent trial division reproduced the finite control.
The full commands are `bash research/check-mixed-native.sh`,
`bash research/check-primitive-mean.sh` and
`bash research/check-prime-modulus-race.sh`, respectively.

**Single-kernel spacing.** At `6859af0`, [both spacing theorems](external/MixedJointNative.lean)
are closed on Lean 4.37.0-rc2. Author elaboration and targeted stock
replay passed with only the standard three axioms in the two reports.
[The launcher](check-joint-native.py) reproduced all 217 imported
source files of the trial overlay byte for byte. Run
`bash research/check-mixed-native.sh --joint` with the prepared native
cache and [95 checked BoundedGaps sources](primitive-mean-sources.sha256).
Independent session 7489 exited 0. It freshly elaborated 218 modules,
including 23 Mathlib, one Batteries and six vendored PNT modules, and
stock-replayed `research.external.MixedJointNative`. All 71 axiom
reports used only the standard three, with 83 warnings and no errors.
The [manifest](primitive-mean-sources.sha256) matched all 95 BoundedGaps
inputs. The reviewer verified licenses, retained notices and the five
proof-only compatibility edits. No Shiu or Erdős sources were imported.
The 895 Tau Ceti modules and remaining cached Mathlib dependencies
were inherited, without fresh replay by this command.
Log at `.lake/scratch/joint-native-review.f4Qgow/replay.log`.
Arbitrarily late isolated hits remain open.

**Simultaneous mixed returns.** For each $δ>0$, all sufficiently large
$H=\max(n,m)$ and $k=⌊δH/16⌋$, take offsets $(i,j)$ in $[0,k]^2$
with residual at multiplier $2^{n+i}-3^{m+j}$ at most the absolute
multiplier to power $-δ$. The [box theorem](external/MixedBoxNative.lean)
at `9c10b4e` gives one $P$ with $P^7>k$ dividing all binary differences
at fixed ternary offset and [all doubled triangle areas](MixedArea.lean).
The count is at most $4k^{13/7}$. [Statements](MixedClusterTargets.lean)
and [unimodular example](mixed-powers.md#one-period-for-an-entire-box).
At fixed precision $2^{-8k}$ with $n≤Ck$ and arbitrary $m$,
[the prime adapter](external/MixedCluster.lean) closes the theorem on
Lean 4.33. The [transfer](MixedBox.lean) also uses the multiplier
size theorem. Native 4.37.0-rc2 author elaboration checked the combined
proof on the existing verified overlays with only the standard three
axioms. Run `bash research/check-mixed-native.sh --cluster` at `3dcbf26`
for 223 fresh sources and targeted stock replay of the ten new modules,
with the same inherited Tau Ceti and Mathlib cache as `--joint`.
Author targeted stock replay passed on all ten new modules on
4.37.0-rc2 and on `external.MixedCluster`, `MixedArea` and `MixedBox`
on 4.33. Logs at `.lake/scratch/wide437/cReplay.log` and
`.lake/scratch/rho63/clusterK433.log`. Independent session 20488
at `26f4d09` exited 0 with 223 fresh modules, all ten stock replays,
70 standard-only axiom reports, 83 warnings and no errors. All 110
hashes matched. The reviewer checked the horizontal exception and
the determinant sums 483 and 484. See `.lake/scratch/cluster-review.QW2g7v`.

**Across windows.** At `f385c10`, [the fixed-precision proof](external/MixedShared.lean)
on 4.33 and 4.37.0-rc2 covers the anchored denominator, arbitrary
[displacements and the forbidden pair](MixedDisplacementTargets.lean).
[The actual-tolerance target](MixedSharedReturnTargets.lean) allows
$n≤CH$ with a separate ternary base for each pair and lower height $H$
at each endpoint. [The transfer](MixedSharedReturn.lean) takes
`jointSizeLaw`, supplied by the [native theorem](external/MixedSharedNative.lean).
Author overlay elaboration passed with standard axioms. Native targeted
stock replay passed on `external.MixedSharedNative` and `MixedShared`
in session 51938. On 4.33 session 62323 passed 11 stock replays
through `external.MixedShared`, including the two helpers exposed
in the cluster proofs. Logs in `.lake/scratch/mixed-shared/r{433,437}.log`.
See the
[scope and example](mixed-powers.md#displacements-across-disjoint-ternary-windows).
Run `bash research/check-mixed-native.sh --shared` for 232 fresh inputs
and 19 stock replays including all ten `--cluster` modules, reusing
the pinned Tau Ceti and Mathlib cache. Independent session 66641 at
`63cc628` exited 0 with these 232 elaborations and 19 replays, 75
standard-only reports, 83 warnings and no errors. All 119 live hashes
matched and the reviewer checked the determinant −1 example. See
`.lake/scratch/shared-review.qDi3TQ`.

**Remote pairs.** At `e9391c3`, [one sufficiently precise distinct pair](MixedFarPeriodTargets.lean)
forces a common period dividing every horizontal length and displacement
determinant in the strip. [Fixed precision](external/MixedFar.lean) closes
on Lean 4.33. The [transfer](MixedFarReturn.lean) uses `jointSizeLaw`.
[The native theorem](external/MixedFarNative.lean) supplies it on
4.37.0-rc2. See [the height bounds and control](mixed-powers.md#how-far-away-can-another-pair-occur).
Author overlay elaborations passed with standard axioms. Sessions 73311
and 5169 exited 0 for stock replay of `MixedFarRatio`, `MixedFar`,
`MixedFarReturn`, `external.MixedFar` on 4.33 and
`external.MixedFarNative` on 4.37.0-rc2. See
`.lake/scratch/mixed-shared/far-r{433,437}.log`. Independent replay
via `bash research/check-mixed-native.sh --far` at `3349a7a` passed in
session 34008 with 229 fresh inputs, eight stock replays, 71 standard-only
reports, 83 warnings and no errors. The reviewer matched all 115 live
hashes and verified the $q=125$ control at $k=100$. Tau Ceti and Mathlib
caches were inherited. See `.lake/scratch/far-review.ZTk9K2`.

**Counting by determinant layers.** At `74363e2` the [native application](external/MixedLayersNative.lean)
bounds distinct displacements, and the hit positions of one cluster,
in the presence of a remote pair. [Statements](MixedLayerTargets.lean),
[explicit bounds](MixedLayerCount.lean) and [controls](mixed-powers.md#counting-by-determinant-layers).
Author elaboration passed on 4.33 with explicit grid and size inputs
and on 4.37.0-rc2 with both supplied. All reported axioms were standard.
Session 79799 passed 4.33 stock replay on `MixedLayerAxis`, `MixedLayers`,
`MixedLayerSpacing` and `MixedLayerReturn`. Session 70309 passed native
stock replay on `external.MixedLayersNative`. Logs are in
`.lake/scratch/mixed-shared/layer-r{433,437}.log`. Independent verification
via `bash research/check-mixed-native.sh --layers` passed at `d67c8c3`
in session 57680 with 237 fresh inputs, 16 stock replays (all eight
`--far` signatures intact), 78 standard-only reports, 83 warnings and
no errors. The reviewer matched all 123 live hashes and checked lines
through the origin, anchored clusters, the zero logarithm convention,
the determinant 100 modulo 125 and both bounds at $k=4096$, $L=k^{10}$
(2782 and 1171). The launcher inherits the pinned Tau Ceti and Mathlib
caches. See `.lake/scratch/layers-review.1fb8p1`.

**Native proof.** On Lean 4.37.0-rc2 the [application](external/MixedSubspace.lean#L16-L50)
at `98dd802` proves the single-form theorem, Ridout at two and ordinary
Roth finiteness. For $ρ$ the mixed, binary–ternary, two-part and fixed-shift
implications each need only their respective infinite-occurrence hypothesis.
Author elaboration passed on the 895 imported Tau Ceti modules at
`22551463964c5558f34eb05c0bf847b3daa36760`. Author and independent
stock `leanchecker --fresh` runs passed on the 34 local modules and
their imported closure. All 25 axiom checks, including the imported
theorem and nine endpoints in `MixedSubspace.lean`, reported only
`propext`, `Classical.choice` and `Quot.sound`.
[Isolated preparation and rerun commands](mixed-powers.md#rational-places-in-the-native-verification)

**Early words.** [Repeated words and the linear complexity test](external/DyadicRepeat.lean)
and [close sums of two pairs of words](external/BlockSum.lean) each
suffice at unbounded lengths with starts at most a fixed multiple
of the length. The native command at `3139594` passed author fresh
kernel replay on all 40 local modules and their imported closure,
including the six additional modules at `83520bc`. All 30 axiom
checks reported only the standard three. Independent fresh elaboration
and individual stock replay passed for the six additional modules,
with the same three axioms in all five checks. The four portable
modules also elaborated on 4.36.
The [separation model and finite test](block-sums.md) explain why
a repeated word is unnecessary. Run `python3 -I -B research/check-block-sums.py`.

**Weighted collisions.** [The four-word criterion](external/CarryBlock.lean)
uses coefficients $(-2,-2,1,3)$ at strictly increasing starts. It applies
directly to $ρ$ at base two. At base four it applies to $F_4$ and transfers
to $ρ$ under an additional rational affine hypothesis. Neither recurrence
nor that hypothesis follows from the [finite test](carry-blocks.md#prime-control).
Run `lean --run research/check-carry-block.lean`. The
[separation argument](carry-blocks.md#separation-on-auxiliary-streams)
is on paper beyond the [finite tile lemma](CarryTile.lean).

At `deb835d` the [residual and order bound](CarryOrderTargets.lean)
handles even varying affine data. The [4.36 implication](CarryOrder.lean)
takes proportional grid separation, supplied in the
[closed 4.33 theorem](external/CarryOrder.lean). The native 4.37.0-rc2
chain through transcendence uses six additional local modules.
Author elaboration and incremental stock kernel replay passed on all
six native additions, the four portable order modules on 4.36 and
4.33, both versions of the shared SignedBlock proof and the 4.33
order adapter. All axiom checks reported only the standard three.
The prime control passed on 4.36 and 4.37.0-rc2.
The independent audit logs end in `COMPLETE 433`, `COMPLETE 436` and
`COMPLETE repeat` (4.37.0-rc2), respectively covering 10, 8 and 6
stock module replays with 9, 6 and 7 standard-only axiom reports.
The 14 staged Lean files match `deb835d`. The two CLI logs agree
on 26 counts and both length-12 examples after sorting. This check
used saved logs, with no independent process exit status retrieved.
Full commands
are `bash research/check-mixed-native.sh`, `bash research/check-primitive-mean.sh`,
and `bash research/check-prime-modulus-race.sh`.

**Every presentation.** At `e89dca0` author elaboration on 4.36
passed for the [order implication](WideOrder.lean) from the uniform
grid rate and the [two-sided criterion](WeightedTest.lean) from the
[weighted lower bound](WeightedResidual.lean) implied by the single-form
Subspace Theorem. For fixed $ε>0$, error at most $D^{-1-ε}$ forces
$q>1$ and $P\gg_ε(\log D)^{1/6}/(\log\log D)^{47/6}$ for every
positive doubling period of $q$, even without reduction.
[The residual version](ResidualOrderTargets.lean) of the necessary
order bound assumes reduction. [Exact budgets and finite check](prime-modulus-race.md#arbitrary-denominators-and-two-sided-weights)
The [native adapter](external/WideOrder.lean) at `154ba3d` closes both
order theorems and the algebraic lower bound on Lean 4.37.0-rc2.
Transcendence still requires [unbounded occurrence](WideOrderTargets.lean).
Author elaboration in two stages checked all 219 source modules and
stock-replayed the adapter. All 73 axiom reports used only the standard
three. Logs are in `.lake/scratch/wide437/{build,finish}.log`.
Run `bash research/check-mixed-native.sh --wide` on the same prepared
sources as `--joint`. The 895 Tau Ceti modules and cached Mathlib
dependencies are inherited. Independent session 68377 exited 0 after
219 fresh elaborations and stock replay of `research.external.WideOrder`.
All 73 reports used the standard three axioms, with 83 warnings and no errors.
All 104 live hashes and the 95 BoundedGaps hashes matched. No separate
Shiu or Erdős project sources were imported. The reviewer checked scaling,
the unreduced boundary, the $5/7$ example and $ε>1$. See
`.lake/scratch/wide-native-review.GIrCMv/replay.log`.

**Signed shifts.** [For fixed $η>0$](ShiftConvergentTargets.lean),
unbounded residual hits with $1≤a≤D$ are equivalent to unbounded
reduced hits from odd-over-odd convergents of $2^tρ$ with
$t=v_2(D)-v_2(a)$. The [native implication](external/ShiftConvergent.lean)
at `04061d3` requires only this open occurrence hypothesis.
Author Lean 4.37.0-rc2 elaboration and targeted stock replay passed
for the six new modules including the [finite bracket bound](ShiftBand.lean).
All five additional reports used only the standard three axioms.
Run `bash research/check-mixed-native.sh --shifts` for the 225-module
closure with the same inherited dependencies as `--wide`.
Independent session 32530 on `ea40ffe` exited 0 with 225 fresh modules,
stock replay of `research.external.ShiftConvergent`, 78 standard-only
axiom reports, 83 warnings and no errors. All 114 live hashes matched.
The [exact search and controls](shift-convergents.md#checking-finite-heights)
at `baff97c` cover all reduced denominators through $2^{64}$
at $η=1/4,1/100$ using interval arithmetic in Python. The respective
counts are 25 and 930. At $1/100$ a convergents-only search misses 108.
Independent checks certified every witness and flag using both 320-bit
sieve endpoints. All five tests, the direct checks through 321 and
the explicit low-precision failures passed. Logs are under
`.lake/scratch/shifts-review.RjMu4i`.

**Finite-prime sparsity.** [Statements](SmoothPackingTargets.lean) at
`b0e3112` take any real input $x$ and any finite set of primes $S$,
including the empty set. Write $U(n)$ for the part of $n$ supported
on $S$ and $R_S=|Dx-a|D/(U(a)U(D))$. Count reduced pairs $1≤a≤D$.
For $B>1$, $M$ a nonnegative integer and $B^M≤D<B^{M+1}$, at most
$(2M+1)^{|S|}$ pairs satisfy $R_S≤1/(2B^{|S|+1})$.
[Signed bins](SmoothBins.lean) combine both signs below $B$ into zero.
In one bin the [determinant](SmoothPacking.lean) is strictly smaller
in absolute value than the product of the two common divisors.
For fixed $η>0$ the [global theorem](SmoothCount.lean) gives at most
$C(S,η)\log\log X$ hits with $R_S≤D^{-η}$ and $D≤X$ for $X≥3$.
Choose a positive integer $M$ with $Mη>|S|+2$ and use consecutive shells
$B_i=\exp(((M+1)/M)^i)$, bounding smaller heights separately.
The [example for every exponent](SmoothModel.lean) at `fd24805` attains
this order along unbounded heights. [Exact weight identities](SmoothBridge.lean)
at `6155d96` give the dyadic specialization and factor $|a|/D$ in the
mixed-power test. The [joint $8/9$ witness](SmoothExample.lean) at
`b25e64e` uses the first three digits of $ρ$. [Details](shift-convergents.md#how-sparse-must-hits-be)
The upper bound leaves infinite occurrence open.

Run `bash research/check-smooth.sh` on Lean 4.36.0 or
`bash research/check-mixed-native.sh --smooth` on the prepared
4.37.0-rc2 environment at `70a0bb7`. Both build 37 local modules,
the native command also builds eight Mathlib modules, and each
stock-replays the ten `Smooth*` modules. The other Mathlib dependencies
are cached. Neither closure imports Tau Ceti or BoundedGaps proofs.
Author elaboration passed on both pins with seven standard-only axiom
reports. Stock replay passed for all ten modules on 4.36.0 in one
run and on 4.37.0-rc2 in two stages, the eight core modules and the
two example modules. See
`.lake/scratch/wide437/{smooth436-final,smooth437,smoothE3}.log`.
Independent verification of `45ccde4` in session 53244 exited 0.
Fresh elaboration covered 37 modules on 4.36 and the same 37 plus
eight Mathlib modules on 4.37. Both stock-replayed all ten modules
with identical seven standard-only reports, no warnings and no errors.
All 50 hashes matched. The reviewer checked both import closures,
the sharp model and $8/9$. Logs under `.lake/scratch/smooth-review.1FILHL`.

**Metric size.** For fixed finite $S$ and $η>0$, the set of reals with
unbounded residual hits has Hausdorff dimension at most $2/(2+η)$.
For quadratic approximations with $U(a)U(D)≥D^η$ the bound is
$\max(0,1-η/2)$. Both allow $1≤a≤D$ without reduction and leave $ρ$ open.
[Statements](SmoothMetricTargets.lean) · [Proof](SmoothMetric.lean) ·
[Lean 4.36 command](shift-convergents.md#how-large-are-the-exceptional-sets).
At `deae243` author and independent stock replay passed on all four
new modules. The independent 4.36 run at `ca23f01` elaborated six
inputs including both prerequisites. Standard axioms only.

**Shifted sums.** For each $ε>0$, some $c>0$ gives at least $cn/d^{1+ε}$
of each fractional digit on $[n,2n)$ in every $y$ within $2^{-4n}$ of
$(2^d+1)ρ$, eventually for all $1≤d≤(\log n)^A$ for each fixed $A≥0$.
[Quadratic approximants](PrimeLagApproxTargets.lean) ·
[Prime result](external/PrimeLagCarry.lean) ·
[Carry argument](shift-convergents.md#binary-digits-of-shifted-approximants).
Author and independent stock replay passed on all six Lean 4.33 modules
at `221ad5e` over the sealed `00d99e5` snapshot with both receipt checks
and standard axioms. The independent `ca23f01` run also checked $699/998$,
including the carries $0,1,1,0,0$. Run
`bash research/check-prime-lag-carry.sh .lake/moments63/lag433/even-00d99e5`.

**Uniform distance from templates.** For each $ε>0$ some $c>0$
works for each fixed $A≥0$. Eventually for all $1≤P≤(\log n)^A$,
at least $cn/P^{1+ε}$ prime digits on $[n,2n)$ disagree with any
binary word periodic with period $P$ from $n$. This includes the binary
expansion of any $u/(2^t q)$, $u$ integral, $t≤n$, $q>0$ dividing
$2^P-1$, without reduction. The
[discrepancy budget](PrimeTemplateTargets.lean) allows the model mean
to vary with the shell. [Prime theorem](external/PrimeTemplate.lean)
at `2f0a152` passed fresh Lean 4.33 author checks and stock replay of all
ten modules. Run
`bash research/check-prime-template.sh .lake/moments63/lag433/even-00d99e5`.

**Nonconstant rational shifts.** Under the same quantifiers write
$r=u/(2^t q)$ with $t≤n$, $q>0$ dividing $2^P-1$ and $q∤|u|$.
For $|ρ-r-\sum_{v∈S}σ_v2^{-v}|≤2^{-(2n+P+1)}$ with finite
$S⊆ℕ$ and signs $σ_v=±1$, at least $c_ε n/P^{2+ε}$ exponents
lie in $(n,2n+P+1]$. Independently, $ρ-r$ has at least
$c'_ε n/P^{2+ε}$ adjacent binary changes starting in $[n,2n+P)$.
For every fixed non-dyadic rational $r$, including $1/3$, $ρ-r$ has a
positive lower density of changes. See [directed unequal pairs](#directed-unequal-pairs)
for the weaker unshifted bound. No limiting frequency follows. [Signed bound](external/PrimeTemplateSigned.lean) ·
[Change theorem](external/PrimeTemplateChange.lean) ·
[Proof and hand control](shift-convergents.md#distance-from-short-rational-templates).
At `43de518` author and independent checks passed on all 19 Lean 4.33
modules. Independent session 85268 exited zero with strict elaboration,
stock replay, 24 standard-only axiom reports and no warnings or errors.
All modules and the launcher matched the pin. The checks covered the
quantifiers and $n=4$ example at `380da4e`/`23f7058`. Lean `d8b18978`,
Mathlib `db584cd6d`, Shiu `8822f7dd` and BoundedGaps `ffbb65c2` used the
sealed `00d99e5` snapshot, with 299 source and 295 object receipts
checked before and after. Run
`bash research/check-prime-template-extensions.sh .lake/moments63/lag433/even-00d99e5`.

**Shifted block numerators.** For fixed non-dyadic rational $x$, all
large $L$, all $r≥0$ and $D=2^r(2^L-1)$, take any integers $a,k$
with $|ρ-a/D|,|x-k/D|≤1/D$. Every expansion of $a-k$ in distinct
signed powers of two needs $≥c_x L$ exponents in
$[r+⌊L/4⌋,r+⌊3L/4⌋)$ for some $c_x>0$. This includes $k=Dx$ when
integral. The [closed application](external/PrimeNumerator.lean)
also counts binary ones of $|⌊Dρ⌋-⌊Dx⌋|$. See the
[targets](PrimeNumeratorTargets.lean) and
[controls](shift-convergents.md#shifted-block-numerators).
At `4d9bfbd` author and independent checks on Lean 4.33 passed 15 fresh
prerequisites, strict elaboration and stock replay of three new modules,
with five new standard-only axiom reports and no diagnostics.
Independent session 42021 exited zero on the same toolchain pins as
`43de518`. All 18 sources and the launcher matched. Both `00d99e5`
guards checked 299 sources and 295 objects. Independent checks reproduced
185 and 2049 and confirmed the note and index at `c91301b`. Run
`bash research/check-prime-numerator.sh .lake/moments63/lag433/even-00d99e5`.

**Near powers of two.** Suppose $0<D$, $J≥L$, $|D-2^J|≤2^{J-L}$.
Take $n=⌊L/3⌋$, $|ρ-a/D|≤1/D$. For large $L$, the ordinary bits of
$a$ at exponents $J-1-i$ for $n≤i<2n$ are the prime digits at $i$.
Their proportion of ones is $1/2+O(\exp(-c\sqrt{\log n}))$. Any
signed expansion in distinct powers needs $≥\exp(d\sqrt{\log n})/2$
terms there. The [prime application](external/PrimeNearPower.lean)
includes $⌊Dρ⌋$ and [rounded dyadic shifts](PrimeNearPowerTargets.lean).
At quadratic accuracy $|ρ-a/D|≤D^{-2}$, for every fixed $ε>0$,
eventually in $J$ with $J-L≤\min(1/2,ε/8)J$ the
[product theorem](PrimeNearPowerProduct.lean) forces $D≠2^J$, $a≠0$
and $2^{v_2(|a|D)}<D^ε$. This includes arbitrary sequences with
$J→∞$ and $(J-L)/J→0$. No reduction is needed. See the
[precise tests](PrimeNearPowerValuationTargets.lean) and
[finite controls](shift-convergents.md#denominators-near-powers-of-two).
At `63bc57c` author session 3522 passed Lean 4.33 strict elaboration
and stock replay on eight modules, 11 standard-only axiom reports,
280 resolved imports and both pre/post guards for `00d99e5` and the
26 retained `b233efc` modules.

**Near-power multiples.** Fix $ε>0$ and $δ=\min(1/16,ε/32)$. The
[product exclusion](PrimeMultipleValuation.lean) holds eventually in
$J$ for any positive integers $b,D$ with $b≤D^{1+δ}$ and
$|bD-2^J|≤2^{δJ}$. Every $|ρ-a/D|≤1/D^2$ forces $bD≠2^J$,
$a≠0$ and $2^{v_2(|a|D)}<D^ε$. This includes
[large divisors](PrimeMultipleDivisor.lean) of $2^J±1$ with cofactor
at most $D$, such as $D=(2^J-1)/3$ for even $J$, of doubling order $J$.
See the [targets](PrimeMultipleTargets.lean) and
[controls](shift-convergents.md#a-multiple-near-a-power-of-two).
At `57ee4de` author session 64305 passed strict Lean 4.33 elaboration
and stock replay of the four additional modules above the unchanged
eight. Six standard-only axiom reports, the combined 280-path check
and both receipt guards passed without diagnostics. Independent session
73669 exited zero at `57ee4de` on Lean 4.33 `d8b18978` with 12 fresh
strict elaborations, 12 stock replays, 17 standard-only reports,
280 compiled import paths and no diagnostics. Both pre/post guards
passed for `00d99e5` (299 sources and 295 objects) and the 26 objects
at `b233efc`. The first eight source files matched `63bc57c`.
The audit reproduced the controls at `518496a`, including 180/257,
3/4, the error-only 21/30 check, the mirrored bits at $D=4097$
and the thirds family for even $4≤J≤44$.
Run the combined check with
`b=.lake/moments63/lag433; bash research/check-prime-near-power.sh "$b/even-00d99e5" "$b/switch-b233efc"`.
Use `--fresh` in place of the last path to rebuild the 26 modules and
compare the same digests.

**Moving coefficients.** Fix $0<α<1/6$, $ε>0$ and $δ=\min(1/16,ε/32)$.
The [closed theorem](external/PrimeMovingGrid.lean) holds for all sufficiently
large $J$ and all positive integers $A,P,b,D$ with $A∣2^P-1$, $P≤J^α$,
$b≤D·2^{δJ}$ and $|bD-A2^J|≤2^{δJ}$. Every integer $a$ with
$|ρ-a/D|≤1/D^2$ forces $bD≠A2^J$, $a≠0$ and $2^{v_2(|a|D)}<D^ε$,
without reduction. The [targets](PrimeMovingGridTargets.lean) include
[separation](PrimeMovingGridSeparation.lean) for $D=3·2^J-1$ from
every coefficient-one test above. Every positive doubling period of
this $D$ is at least $3J$. See [proof and controls](shift-convergents.md#moving-coefficients-of-small-order).
At `b9f6e9f` author Lean 4.33 session 97860 freshly elaborated 46
prerequisites with 33 standard-only reports. Session 1920 passed six
fresh strict elaborations, six stock replays, seven standard-only
reports and 98 compiled import paths. Both grid receipts and the
`00d99e5` guards passed without diagnostics. Independent session 62798
exited zero at `b9f6e9f` on Lean 4.33 `d8b18978`, Mathlib `db584cd6`,
Shiu `8822f7dd` and BoundedGaps `ffbb65c2`. All 46 prerequisites and
six new modules passed fresh strict elaboration, the six new modules
passed stock replay and all 40 axiom reports used only standard axioms.
All 98 import paths matched. The 46-module and 299-source/295-object
guards passed before and after the checks without diagnostics.
The audit confirmed the hypotheses and separation at `04eecb2`,
including order 348 and minimum residual 71 at $b=10937,k=23$ for $J=8$.
Rebuild the 46 prerequisites privately and replay the six modules with
`bash research/check-prime-moving-grid.sh .lake/moments63/lag433/even-00d99e5 --fresh`.

**Lower bounds.** For all sufficiently large reduced quadratic-quality
denominators $D$, the odd part satisfies $q>1$. For every positive $P$ with $q∣2^P-1$,
$P\gg(\log D)^{1/6}/(\log\log D)^8$. Taking the least such $P≤q$
also bounds $q$ from below. The [digit version](PowerOrderTargets.lean)
is uniform over growing periods on $[n,2n)$, with no balance condition.
The [proof and example](prime-modulus-race.md#digit-periods-and-doubling-orders)
explain why this leaves both outcomes of the Ridout test possible.

**Uniform grids.** The [proportional digit and grid bounds](external/ProportionalGrid.lean)
give [exponent one](PowerRateTargets.lean) for denominators $q2^n$ with
small doubling order, without reducing fractions. The nearest absolute
error has $n$th root tending to $1/2$ for every fixed $q≥1$, or for a
moving odd $q$ of order $o(p_n^{1/6}/(\log p_n)^8)$. This includes $q=1$.
The [closed proofs](external/PowerRate.lean) at `6ace9af` passed author
4.33 elaboration with standard axioms. The 4.36 proportional argument
assumes the kernel bound alone.
For the same moving odd multipliers, the [signed-sum bound](mixed-powers.md#a-moving-grid-obstruction)
excludes every fixed number of binary summands when the absolute error
is weighted by the product of their odd parts. The [closed theorem](external/SignedGrid.lean)
at `2f9acc0` passed author 4.33 elaboration and stock kernel replay
with standard axioms.
The [4.36 implication](SignedGrid.lean) assumes proportional separation.
Independent incremental stock replay passed all four portable modules
on 4.36 and all five including the closed prime adapter on 4.33.
[Quantifiers and two-sided example](prime-modulus-race.md#uniform-separation-and-root-limits)

**Signed block sums.** The [modular lower bound](SignedBlockTargets.lean#L13-L24)
allows any integer coefficients and shifts. It implies an
[order restriction](SignedBlockTargets.lean#L26-L35) even for hits
modulo $2^L$. The cutoff bounds the two-adic valuation of the
multiplier, allowing arbitrarily large starts when this valuation
stays small. [Proof, spacing consequences and hand check](block-sums.md#which-spacings-are-possible)
At `fe56d18` the [4.36 implication](SignedBlock.lean) takes proportional
grid separation. The [4.33 adapter](external/SignedBlock.lean)
supplies that input. Author elaboration and incremental stock replay
passed on both proof modules on 4.33 and the portable proof module
on 4.36. All axiom checks reported only the standard three.
Independent mathematical review passed. Independent kernel replay
of these additions is pending.

The [four closed endpoints](external/PowerDenominator.lean#L13-L24)
at `db2a76f` passed author elaboration on the prepared 4.33 pin with
only the standard three axioms. The [4.36 transfer](PowerDenominator.lean#L34-L39)
assumes the [kernel bound](PrimeKernelLowerTargets.lean) and divergence
of $2π(x)-π(2x)$. Independent stock replay passed 44 modules through the
closed rates on 4.33 and 36 through portable rates on 4.36. The author
4.33 run through `6ace9af` also passed `leanchecker --fresh`. Run
`bash research/check-primitive-mean.sh` for 4.33 and
`bash research/check-prime-modulus-race.sh` for 4.36.
The [verification boundary](prime-modulus-race.md#verification-boundary)
identifies the prepared dependencies. The [exact test](check-prime-modulus-race.py)
checks the single-prime example and 105 further cases.
[Priorities and missing implications](PROGRAM.md#choosing-the-next-test)

The [4.36 prime-height implication](HeightRace.lean) gives
$q≥\exp(c\sqrt{\log\log D})$ with two [explicit inputs](HeightRaceTargets.lean#L20-L38).
One is the [closed 4.33 endpoint estimate](external/DyadicPrimeDeficit.lean#L170-L180).
The other is a modified Bombieri–Vinogradov estimate for one interval
at each prime height, supplied on paper by [Maynard, p. 1526](https://compositio.nl/Content/prize2018_maynard.pdf#page=11).
No separate period law is assumed. Fourteen additional 4.36 modules
through `fc810b7` passed independent stock replay. Run
`bash research/check-marked-moments.sh --denominator` to include them.
[Exact scales and derivation](prime-race-lower-bound.md#specialization-at-a-prime-height)
The [4.33 prime adapter](external/ShellDenominator.lean#L12-L15)
requires only a [shell excursion](ShellExcursionTargets.lean#L13-L18).
Independent stock replay covered the two original transfer groups at
`0862475`. The unbalanced case has the closed proof below.

#### Unbalanced rational approximations to ρ

For reduced $a/D$ with $|ρ-a/D|<D^{-2}$, write $D=2^n q$ with $q>1$ odd.
Take the repeating binary digits of the fractional part of $a/q$, keeping
leading zeros. Unbalanced means a full period has unequal numbers of zeros
and ones. For some $c>0$ and every sufficiently large $D$, uniformly in
such signed numerators, an unbalanced period implies
$q≥\exp(c\sqrt{\log\log D})$. This includes ordinary convergents with that
property. Odd order of two modulo $q$ suffices. The bound for this subfamily
strengthens qualitative escape and grows faster than any fixed power of
$\log\log D$. The stronger $q\gg\sqrt{\log D}/(\log\log D)^{3/2}$ requires
the [square-root prime-count premise](RootAPTransfer.lean).

Fresh dependency replay passed on both pins. Independent stock replay on
the prepared caches passed for the
[closed 4.33 results](external/UnbalancedDenominator.lean) and
[4.36 transfers](UnbalancedDenominator.lean) at `92a3dc3`, with only the
three standard axioms in the audited conclusions. Run
`bash research/check-root-discrepancy.sh 4.33` or use `4.36` for the
transfers alone. [Argument and actual convergent 5/7](transcendence.md).

### Character matrices and the transfer across places

A full orbit of coefficient embeddings preserves the row Gram matrix,
rank and every attainable Frobenius error at each rank bound. This applies
to primitive character powers and the four order-five trace weights. A
single retained column can have different errors at the two complex places.
For any nonzero scalar the total place weight times the accuracy in bits
at zero is bounded by its height. This prevents the required archimedean
gain, even after taking powers or normalizing. If two evaluations of
$R+zM$ approach identity and a rank-$r$ matrix with total error below one,
then $\operatorname{rank}M≥d-r$ in size $d$. The rational-prefix case has
$M=0$. Independent stock Lean 4.36 replay passed the [matrix](CharacterMatrix.lean),
[character](CharacterMatrixApplications.lean), [rank-variation](MatrixSeparation.lean)
and [height](ScalarHeight.lean) proofs. The [determinant bound and concrete
examples](character-matrix.md) were checked independently as mathematical
deductions. The test gives no new field exclusion for a numerical reading.

For every fixed local $x$ and every $ε>0$, at every nonarchimedean
absolute value with $|2|=1/2$, eventually $|A_N-2^Nx|>2^{-εN}$. This
uses the actual prime-prefix numerator and the one-half digit mean.
Independent stock Lean 4.36 replay passed at `31ed47c`.
[Proof](TwoAdicPrefix.lean) · [Reversed powers and complex-sheet test](character-matrix.md#the-finite-place-test-for-the-actual-digits).
Run `bash research/check-character-matrix.sh` on the prepared project pin.

### Equal prime words and binary normality

For $N=2^j$ take every overlapping start among the first $N$ odd primes,
using $j-1$ further primes to finish the words. Let $C_w$ be the number
of starts with residue word $w$ of length $j$ modulo four. The bound
$\sum_w C_w^2=N^{1+o(1)}$ would prove binary normality of ρ. This counts
ordered pairs, including self-pairs. The bound is open. At $j=20$ the
exact sum is 2480496 for 1048576 starts.

Independent stock Lean 4.36 replay passed the [finite exponential
bound](WordCollision.lean), [simultaneous growth and sparse
criteria](CollisionDiagonal.lean), and [dyadic implication](DyadicCollision.lean#L65-L68)
through `d1bd86c`. Existence of some growing length with subexponential
normalized collisions is equivalent to normality. The prescribed dyadic
test is only sufficient. [Counterexample, disjoint ranges and reproduction](word-collisions.md).
A weaker sufficient bound allows $o(N)$ starts with multiplicity above
$N^ε$ for every fixed $ε>0$ at the same dyadic samples. This estimate
also remains open. The [finite bias bound](WordMultiplicity.lean#L78)
and [tunable equivalence and dyadic implication](TypicalMultiplicity.lean#L155-L167)
passed independent Lean 4.36 stock replay at `d1bd86c`. At the prescribed
dyadic samples this bound is equivalent to a [trimmed pair estimate](TrimmedCollision.lean#L133-L140)
and to its [disjoint-interval form](SeparatedCollision.lean#L77-L87).
One may omit a vanishing fraction of starts, using the same retained sets
for all rates. Both equivalences and the implications for ρ passed
independent Lean 4.36 stock replay through `f04d6a0`. Run
`bash research/check-word-collision.sh` on the prepared project pin.

The [arbitrary-scale deletion argument](word-collisions.md#what-deletion-allows)
and [balanced counterexample for typical lags](word-collisions.md#disjoint-prime-intervals-suffice-after-trimming)
are mathematical deductions. At $j=20$ the 160 types above multiplicity
eight cover 1497 starts. The [CLI and independent count](word-collisions.md#ordered-pairs-and-positive-lags)
agree on 1419270 disjoint ordered pairs after omitting those starts.

### How much consecutiveness is needed?

At the dyadic samples almost all starts fit the next $2j$ primes within
height $j^3$. Comparing short strips separated by more than $j^3$
is equivalent to the trimmed criterion. The exact residue-match upper
bound remains open. Independent Lean 4.36 replay passed the [guard
and shortness bounds](PrimeStripHeight.lean), [height reduction and ρ
implication](PrimeStripReduction.lean#L69-L86), [finite skip
bounds](SkipPairTargets.lean#L25-L32), [sharp threshold](SkipThreshold.lean#L109-L127),
[skipped prime-list obstruction](PrimeStripObstruction.lean#L42-L69)
and [quadratic lower bound](FreeOffset.lean#L30-L48) through `56ff151`.

Keeping the initial bit and allowing up to $s(j)$ skipped positions per
side preserves the test when $s(j)=o(j)$. Otherwise the test fails for
every stream. Allowing any prime offsets in the strips produces at least
$(1/4-o(1))N^2$ ordered matching pairs even after deduplication.
[Quantifiers, fixed-tuple sieve limitation and CLI checks](prime-strips.md).

The [same threshold](EditPairThreshold.lean#L113-L139) holds with the
first digit fixed for [Hamming mismatches, unit-cost alignments and
insertions per side](WordEditTargets.lean#L14-L45). Independent stock
replay passed [all three comparisons](WordEdit.lean#L179-L180) on
Lean 4.36 through `5a513a5`. The converse obstruction needs the
[common-prefix condition](prime-strips.md#substitutions-and-insertions).

### Fixed-order marked selections

For marked selections of $L$ primes among all the odd primes in a
logarithmic window, center the word indicator by $2^{-L}$. Weight it
by the number of ways to choose $k$ extra unmarked primes between the
endpoints, and sum over selections and starts. Cancellation to $o(N)$
for each fixed $k$ in [suitable windows](marked-prime-moments.md#the-signed-input)
would imply binary normality of ρ. This is open. The [individual-word
and sparse-length implications](PrimeMomentNormality.lean#L77-L110) use
[finite inversion](MarkedMomentFinite.lean) and [short translations](MarkedMomentGeometric.lean).
All seven new modules passed independent Lean 4.36 stock replay through
`7dda4c0`. The explicit geometric envelope in Lean follows on paper from
[Gallagher’s unconditional sieve estimates](marked-prime-moments.md#why-the-absolute-estimate-is-available).
The proof never assumes an unmarked Poisson limit.

### Short intervals and consecutive signs

[Summing over every translate](PrimeRaceEnergy.lean#L59-L85) gives
$E=HN+2T_0$, with $E$ the total squared difference between the two
odd-prime counts. The four pair frequencies tend to $1/4$ exactly
when the mean adjacent sign product tends to zero. The [smoothed
transfer](SmoothedRace.lean#L144-L170) suffices under [explicit
all-order inputs](SmoothedMomentTargets.lean#L15-L54). Independent
Lean 4.36 replay passed through `8d1c404`. A [deterministic
countermodel](marked-prime-moments.md#why-a-fixed-truncation-can-fail-at-every-width)
separates every fixed truncation from adjacent cancellation. Only its
[finite binomial identity](FiniteMomentObstruction.lean) was formalized
and independently replayed at `bfbd7bb`.

The [mathematical lower bound](prime-race-lower-bound.md) gives
$\liminf E/(HN)≥1/2$ uniformly for integer widths through each fixed
power of $\log X$, also on proportional shells. The order-zero target
is a limit of one. The [odd-step test](RaceLowerBound.lean),
[shell implication](RaceShell.lean) and [triangular divisor fold](TwistedDivisor.lean)
passed independent 4.36 stock replay at `61bfe61`, `a30c812` and
`ebe0930`. Independent replay on the same pin also covered the
[Ramanujan main term](RamanujanRace.lean), [uniform shift estimate](RaceShift.lean),
[window identity](RaceProjection.lean) and [prime-shell implication](ShellShift.lean)
at `f9d7446`, `c5dfa12`, `56d9728` and `a341b0d`.
Fifteen further modules through `8d15f48` passed the same independent
check. They derive the two main terms, bound the divisor coefficients
and count shifted lattice intersections and shell primes. The
[combined theorem](RaceBV.lean#L58-L77) takes an ordinary single-prime
[discrepancy bound, interval placement and three scale limits](RaceBVTargets.lean#L22-L50).
Ten more modules through `d2b5dbd` passed independent 4.36 replay.
The [logarithmic criterion](RaceLog.lean#L29-L72) derives those limits
at a suitable smaller cutoff from [elementary scales and ordinary discrepancies](RaceLogTargets.lean#L13-L35).
It requires no asymptotic estimates on the divisor coefficients.
The [mathematical instantiation](prime-race-lower-bound.md#choosing-a-smaller-cutoff)
uses PNT and Bombieri–Vinogradov for the half bound. Run
`bash research/check-marked-moments.sh` for the conditional 4.36 modules.

**Actual prime signs on Lean 4.33.** With the odd primes indexed from
$p_0=3$, both equal-digit pairs 00 and 11 occur at least $cn/d^4$ times
each among $n≤i<i+d<2n$. The [statement](PrimeLagTargets.lean)
has a single $c>0$ and permits every $1≤d≤(\log n)^A$ for each fixed
$A≥0$ and all sufficiently large $n$ depending on $A$.
The [real-exponent and prefix statements](PrimeLagRealTargets.lean)
follow by [rounding $A$ up and taking $n=⌊N/2⌋$](PrimeLagReal.lean).
For each fixed $d≥1$ the [prefix bound](external/PrimeLagReal.lean)
counts starts with $i+d<N$. At $n=4$ the sampled primes 13, 17, 19,
23 give 0011, with one pair of each type at lag one and neither at lag two.
[The closed proof](external/PrimeLag.lean) also gives
$E≥Hn/4$ for [every integer width](PrimeLagShellTargets.lean)
$1≤H≤(\log n)^A$. The [progression adapter](external/PrimeLagBV.lean)
uses ordinary Bombieri–Vinogradov at both $p_n-1$ and $p_{2n}-1$.
For the [lag transfer](PrimeLagEnergy.lean) use
$H=⌈256d^2\log n⌉$, the [finite counting bound](PrimeLagWindow.lean)
and the [uniform triple estimate](PrimeTripleMoment.lean). The same
discrepancy sum includes modulus four and [separates the signs](PrimeLagBalance.lean).
Positive lower density of mixed pairs and limiting frequencies remain open.

At `876bda2` the author checked 87 local modules and stock replayed the
whole environment of `research.external.PrimeLag` with `--fresh`.
At `24f6e73` the three additional modules passed direct elaboration and
individual stock replay. All five closed endpoints and the sample report
only the standard three axioms. Independent run `73127` at `24f6e73`
exited 0 on Lean 4.33.0 `d8b18978`. It built 90 local modules, matched
272 prepared source hashes and compiled import paths, verified 56
standard-only axiom reports and replayed the full compiled closure of
`research.external.PrimeLagReal` with `--fresh`. The finite example
and before/after pins passed. Two tactic-style warnings in temporary
adapter copies were nonfatal. The upstream sources were not rebuilt.
The independent log SHA-256 is
`29897d6e3ee4ca12eeb70903fe495cd80e277538e2528d0c7c8e157b1c5669c9`.
Run `bash research/check-prime-lag.sh` with the prepared 4.33 adapter.
The [primitive-mean manifest](primitive-mean-sources.sha256) and
[additional source hashes](prime-lag-sources.sha256) pin 272 FormalPantheon sources for the imported
[Apache-2.0 theorem](https://github.com/frenzymath/FormalPantheon/blob/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1/BoundedGaps/BoundedGaps/BombieriVinogradov/Proof/MainTheorem.lean).
The prepared build has compatibility edits in 32 of these files.
The statement and proof export match `ffbb65c`. The checker matches
the manifests to the actual module paths loaded by the BV import. It
uses compiled dependencies and builds the local proofs with temporary
4.33 compatibility substitutions, leaving tracked sources untouched.

**Near-quadratic improvement on Lean 4.33.** For every fixed $ε>0$,
one $c_ε>0$ gives at least $c_ε n/d^{2+ε}$ pairs of **each** type
in the same shell, eventually for all $1≤d≤(\log n)^A$ for each
fixed real $A≥0$. The [statement](PrimeLagPowerTargets.lean) and
[closed proof](external/PrimeLagPower.lean) passed direct checking at
`947797e` with the standard three axioms. The
[bounded moments of the divisor loss](PrimeLagLoss.lean) use
$F(uv)≤F(u)F(v)$ and a simultaneous bound for $\sum F(u)^k/u^{7/4}$.
[Averaging the moving tuple estimate](PrimeLagTuples.lean) yields
[forward factorial moments](PrimeLagForward.lean) at every physical
width. For $H=⌈256d^2\log n⌉$ the [window counts](PrimeLagWindowPower.lean)
satisfy $\sum_x M_x^{k+2}≪_k Hn d^{2(k+1)}$.
[Truncating](PrimeLagCap.lean) at $(1+16C_k)d^{2+ε}$ with $k>2/ε$
gives the [energy transfer](PrimeLagPowerEnergy.lean).
[Balancing the two signs](PrimeLagPower.lean) costs a smaller error.

The [fixed-lag statement](PrimeLagPowerPrefixTargets.lean) and
[prefix proof](external/PrimeLagPowerPrefix.lean) give $c'_ε N/d^{2+ε}$
for each fixed $d≥1$ and all sufficiently large $N$, counting
$0≤i<i+d<N$. The constants are independent of $d$. Author run
`51161` exited 0 on the full compiled closure of
`research.external.PrimeLagPower` with `--fresh`. At `065942c`
run `23920` exited 0 on both prefix modules with direct checking and
individual stock replay. All new axiom reports used the standard three.
Run `bash research/check-prime-lag.sh --power` for all 105 local modules
and combined stock replay through the prefix proof. Independent run
`30158` exited 0 at `065942c` on Lean 4.33.0 `d8b18978`.
All 108 local inputs matched byte for byte before and after. It built
105 modules, checked 65 standard-only axiom reports, matched 272 prepared
source hashes and resolved compiled paths, and replayed the prefix
closure with `--fresh`. Two temporary copies gave nonfatal style warnings.
The independent log SHA-256 is
`741bbeb9de0e5986f5bd284f6c3a1ca010d2cac03401a6ed5d82eb6cc3e2a069`.
With the [public finite tuple bound](PrimeMovingTuple.lean) at
`499d9b5`, author run `51984` of the same command exited 0.
All 108 inputs matched that pin. Its 105 fresh local modules,
272 hashes and compiled paths, 65 standard-only reports and full stock
replay passed, with the same two style warnings. The author log SHA-256 is
`124ffe608e47ba3992112bccef7ecc5e20978c61d2d4ea96fd513fff4a89d896`.
The combined quadratic check below also covers this wrapper.

**Quadratic lag loss on Lean 4.33.** One absolute $c>0$ gives $cn/d^2$
pairs of each of 00 and 11 among $n≤i<i+d<2n$, eventually for all
$1≤d≤(\log n)^A$ at every fixed real $A≥0$. The
[shell proof](external/PrimeLagQuadratic.lean) establishes the
[uniform statement](PrimeLagSquareTargets.lean). The
[prefix proof](external/PrimeLagQuadraticPrefix.lean) gives
[$c'N/d^2$ for $0≤i<i+d<N$](PrimeLagQuadraticPrefixTargets.lean)
for each fixed positive $d$ and all sufficiently large $N$ depending on $d$.
No claim of convergence of frequencies follows.

With $H=⌈256d^2\log n⌉$, $Y=p_n$, $Z=p_{2n}$, $c_0=n/(Z-Y)$,
take $L=\texttt{divisorTest}\ R\ 1\ Y\ Z\ c_0$ and
$T_x=\texttt{testWindow}\ Z\ H\ \texttt{turnIm}\ L\ x$.
For shell lead $D_x$ the [prime projection](external/PrimeLagSquare.lean)
gives $\sum(2D_xT_x-T_x^2)≥Hn/8$ for some $1≤R≤⌊n^{1/6}⌋$.
The [cutoff](PrimeLagSixth.lean) ensures
$\operatorname{lcm}(q,r)≤R^2≤⌊n^{1/3}⌋$ for $q,r≤R$.
The [weighted estimate](PrimeLagCenter.lean)
$\sum_{0≤x<Z+H}M_xT_x^2≪d^2Hn$ holds uniformly over this cutoff range.
[Splitting at an actual prime](PrimeLagSplit.lean) gives two
[one-sided windows](PrimeLagSideBound.lean) and a bounded center.
The [residue count](PrimeLagAnchor.lean) charges both boundaries and
the [progression errors](PrimeLagRepeated.lean) allow the square
of the divisor count for repeated moduli. For the main term use
[reduced residues](PrimeLagUnit.lean), [alternation away from the diagonal](PrimeLagTurn.lean)
and the [signed pair bound](PrimeLagAssemble.lean) to obtain
[$O(H(1+\log R+(1+\log H)^2))$](PrimeLagMain.lean).
[Completing two squares](PrimeLagWeighted.lean) and
[balancing signs](PrimeLagSquare.lean) finish the proof.

At `219e185` direct author run `7718` exited 0 on both applications.
All five endpoint axiom reports used the standard three. Run
`bash research/check-prime-lag.sh --square` for the complete power
check plus the quadratic proof, with [both roots](external/PrimeLagAll.lean)
in one stock replay. Author run `20314` exited 0 at `219e185` on
Lean 4.33.0 `d8b18978`. All 150 inputs matched before and after,
including the 105 power modules at `499d9b5`. All 147 local modules
elaborated freshly, with 100 standard-only axiom reports including
`variable_tuple_bound`. The 272 prepared source hashes and compiled
import paths matched. Two style warnings were confined to temporary
adapter copies. The combined compiled closure passed `--fresh`, using
the prepared upstream build. The author log SHA-256 is
`733e347d4d6e398004306d61688a984215944963d273083a60b9e697aa0ab623`.

Independent run `50770` exited 0 at `219e185` on Lean 4.33.0 `d8b18978`.
All 150 inputs matched before and after, including the 105 earlier
sources at `499d9b5`. The reviewer checked all 14 compatibility copies,
272 prepared hashes and compiled import paths, 147 fresh modules and
100 standard-only axiom reports. Both closures passed stock `--fresh`
at `research.external.PrimeLagAll` against compiled dependencies, with
two known style warnings in temporary copies. Review covered both prefix
theorems, both digits, lag one, prime samples, both CRT orientations,
diagonal deletion, the finite transfer and the cited comparisons.
The independent log SHA-256 is
`86e928f6e947d72d1c2038bb5fef6f6d4243e5bcc1670f066e7e7c03524726ad`.

**Comparison with results on runs.** [Maynard, Theorem 3.3, p. 3](https://arxiv.org/pdf/1405.2593#page=3)
and [Radomskii, Theorem 1.1, p. 1](https://arxiv.org/pdf/2012.12672#page=1)
require every prime in the run to belong to the chosen class, and bound
the physical span. With $q=4$, $m=d$ and $y=\log x$, the latter gives
at least $π(x)/8^{\exp(Cd)}$ starts in $(x/2,x]$ for $d≤c\log\log x$.
This already gives positive lower density for each fixed $d$.
The quadratic bound concerns only the two endpoints and allows
$d≤(\log n)^A$ with polynomial dependence on $d$.

**Fourth moment transfer.** The [test](PrimeLagFourthTargets.lean)
asks for $\sum M_xT_x^4≪d^4 Hn$ and a projection $≥κHn$ for the same
test, with $(Z+H)d^2≤κHn/2$. [Two weighted Cauchy–Schwarz inequalities](PrimeLagFourth.lean)
and the [conditional prime proof](external/PrimeLagFourth.lean) give
loss $d^{4/3}$ under this hypothesis. The [prime-band test](PrimeLagBandTargets.lean)
retains at most $b+j$ factors in $y^{2^{-j-1}}<p≤y^{2^{-j}}$, with
$y=⌊n^{1/(12(2b+2))}⌋$.

For any one finite prime band of bounded reciprocal sum, the
[exact expansion](PrimeLagBandExpansion.lean) permits every cap $L$
and every repeated shift pattern. It combines [unit residues](PrimeLagBandSlots.lean),
[single-prime coefficients](PrimeLagBandLocal.lean) with cost $O(1/p)$
per exceptional prime, and [generic truncation error](PrimeLagCapSlots.lean)
$O(2^{-L})$. Individual stock Lean 4.33 checks passed for 17 modules
through `f55c803` in run `88248`.

[Signed collision sums](PrimeLagBandEvent.lean) over distinct positive
offsets through $H$ cost at most $136H^2$ for four offsets and $8H^2$
for three with one doubled. Each [band reciprocal sum](PrimeLagBandHarmonic.lean)
is at most 4. At $b=20$ the [supported moduli](PrimeLagBandSupport.lean)
are at most $y^{42}$ and the [test at 1](PrimeLagBandMass.lean) retains
at least half the full Euler product, hence at least $(\log y)/2$.
Author run `25099` exited 0 at `29cec70` on Lean 4.33.0 `d8b18978`.
Use `bash research/check-prime-lag.sh --fourth`. All 183 inputs matched
before and after. The 180 fresh local modules comprise the 147 unchanged
sources at `219e185` and 33 more. All 113 axiom reports list only the
standard three. The 272 prepared source hashes and compiled import paths
matched. Stock `--fresh` replay of `research.external.PrimeLagFourthCheck`
passed against compiled dependencies, with two known style warnings in
temporary copies. The author log SHA-256 is
`40115ae87288ef42c44d7f75391e12db82798a8eaadb61989863f11c405f89f9`.

Independent run `74584` exited 0 at `29cec70` on Lean 4.33.0. All 183
inputs matched before and after, including the first 147 modules at
`219e185`. The 14 temporary transformations, 272 prepared hashes and
compiled paths matched. All 180 local modules compiled afresh and the
113 distinct reports used only standard axioms. Stock `--fresh` replay
of `research.external.PrimeLagFourthCheck` passed against compiled
dependencies, with the same two temporary style warnings. Review covered
empty bands, zero caps, prime 2, overlapping moduli and four equal shifts.
The independent log SHA-256 is
`495ef518078d27c9e3d66857da8acf1d76853f2e920ea55cb9ace2991474650f`.
This replay covers the conditional transfer and finite identities only.

The [joint expansion](PrimeLagBandGlobal.lean) across all bands costs
$O((\log y)^{4-m})$ for $m$ different shifts times $K/p$ per exceptional
prime. [Only visible primes](PrimeLagBandVisible.lean) contribute.
The [signed moment](PrimeLagBandMoment.lean) of the product of unit
averages over bands is at most
$C(H\log^3 y+H^2\log^2 y+H^2(1+\log y)\log^k H)$
for absolute $C,k$ and $y,H≥2$. [Five multiplicities](PrimeLagBandMultiplicity.lean)
give the coefficients $1,4,3,6,1$. Individual author stock checks
`31578` passed for 18 further modules at `7fd8112` and the separate
[higher-order contraction target](PrimeLagTensorTargets.lean).
The combined author check below includes these modules.

At `a52578b`, the [prime comparison](external/PrimeLagBandRate.lean)
passed direct author checks on Lean 4.33 with standard axioms.
For $y=⌊n^{1/504}⌋$, $0≤k≤4$ and each fixed $A,j∈ℕ$, all sufficiently
large $n$ admit [error at most $n/(\log n)^j$](PrimeLagBandRateTargets.lean)
uniformly for $k$ shifts through $(\log n)^A$ in one common direction.
The product of unscaled tests summed over the $n$ odd prime anchors
is compared to $n$ times its [complete unit mean](PrimeLagBandAnchor.lean).
The [collected coefficients](PrimeLagBandCollect.lean) cost one Euler
product per shift and the [progression estimate](PrimeLagBandError.lean)
absorbs each fixed divisor power. At `ffcfe59` the [one-sided fourth moment](external/PrimeLagBandSide.lean)
passed direct checks. At either side of the prime anchor the unscaled
signed sum, excluding the anchor, has fourth moment summed over the shell
at most $C n (\log n)^2 (H+\log n)^2$ for every physical $H≤(\log n)^A$.
At `9275183` the [weighted fourth moment](external/PrimeLagBandWindow.lean)
includes the anchor and both sides. It is at most
$CHn(H+\log n)^2/(\log n)^2$ for every such physical width. The test
sums over the integers in $[Y,Z)$, with primes providing the anchors.
At `f6af67a`, [`Band.fourth_of_projection`](external/PrimeLagBandWidth.lean)
leaves only [`Band.projectionLaw`](PrimeLagBandWindowTargets.lean)
for the conditional $d^{4/3}$ conclusion. Both direct author checks
(`66353`, `96150`) passed on Lean 4.33 with standard axioms.

**Four-thirds lag loss on Lean 4.33.** At `d7bded9`,
[`primeLagFourthLaw_proof`](external/PrimeLagFourThirds.lean) gives one
absolute $c>0$ such that for every fixed real $A≥0$, all sufficiently
large $n$, all $1≤d≤(\log n)^A$ and both digits $a$, there are at least
$cn/d^{4/3}$ starts $n≤i<2n-d$ with $b_i=b_{i+d}=a$.
[`fixedLagFourthLaw_proof`](external/PrimeLagFourthPrefix.lean) gives
$cN/(3d^{4/3})$ starts $0≤i<N-d$ eventually for each fixed $d≥1$.
This gives a lower density. Neither limiting frequency follows.

The [unit mean and CRT expansion](PrimeLagBandCovariance.lean)
give the same correlation at every shift. The [signed sum](PrimeLagBandTaper.lean)
controls off-diagonal shifts. Both [mixed](PrimeLagBandMixed.lean)
and [squared](PrimeLagBandSquared.lean) shift errors are bounded by
$n/(\log n)^j$ for arbitrary fixed $j$ and polylogarithmic shifts.
The [projection](PrimeLagBandProjection.lean) is at least $Hn/10000$.
The [parameters](PrimeLagBandParameterTargets.lean) are $H=⌈140001d^2\log n⌉$,
$y=⌊n^{1/504}⌋$ and $b=20$. The [printed signatures and controls](external/PrimeLagBandControls.lean)
include $8^{4/3}=16$. Direct author check `83011` passed with standard
axioms.
Use `bash research/check-prime-lag.sh --window` with the same prepared dependencies.
Exact arithmetic on shells $1≤n≤16$ checked 800 weighted windows and
1,680 charge and endpoint cases. For $n=9,d=3$ the 00 and 11 counts
are 1 and 2 within the shell and 4 and 5 in the first 18 odd primes.

Author run `71745` exited 0 at `d7bded9` on Lean 4.33.0 `d8b18978`.
All 246 inputs matched before and after. The 243 fresh local modules
gave 150 distinct standard-only axiom reports. All 14 temporary
transformations and 272 prepared source hashes and compiled paths matched.
Since `29cec70` the only changes within the first 180 modules are the
public split helpers and the integer-support docstring. Stock `--fresh`
replayed `research.external.PrimeLagBandCheck` against compiled dependencies.
Two tactic-style warnings came from temporary copies of `PrimeGapDensity`
and `GapTailScale`. The log SHA-256 is
`af9b655dd8bdada47a1485d3caedbf4c41bda89dcd921083d89111c1f9bd647f`.

Independent run `7064` exited 0 at `d7bded9` on the same Lean 4.33 pin.
The reviewer matched all 246 inputs before and after, the import graph,
14 temporary copies and 272 prepared hashes and resolved compiled paths.
All 243 local modules compiled afresh under strict settings. All 150 unique
reports used only standard axioms. Stock `--fresh` replayed
`research.external.PrimeLagBandCheck` against the compiled closure with
the same two temporary style warnings. Review confirmed the statements
and evidence through `7bffd13`, the common width and real exponents,
and cases including lag one, odd widths, prime 2 and repeated slots.
The independent log SHA-256 is
`c01acd48dfb6f195890e654997b309af578a2be3b23e48f0e93ee4f9e6428e64`.

**Higher-order signed sums.** At `7c72161` the
[edge contraction](PrimeLagTensorContract.lean) with counting measure and
[odd and even vertex bounds](PrimeLagTensorVertex.lean) give
[`graphMomentLaw_proof`](PrimeLagTensorGraph.lean). For $m$ distinct positive
shifts with total multiplicity $2r$ and $H≥1$ the
[signed event bound](PrimeLagTensorEvent.lean) is $2^{m(m-1)/2}(6H)^r$.
[Inclusion-exclusion](PrimeLagTensorSeparate.lean) imposes equality by adding
a prime greater than $H$ to the selected congruence modulus. The bound
allows shared factors and isolated vertices. Individual stock Lean 4.33
checks of 11 modules passed in `67042`. Combined and independent review
of these additions is pending.

**Complete unit moments.** At `07c02c0` the [signed even moment](PrimeLagHighMoment.lean)
over a uniform invertible residue modulo the product of primes through $y$
is at most
$C_r[(1+\log y)^r(H+1+\log y)^r+H^r(1+\log y)^{r-1}(\log H)^{K_r}]$
for $H,y≥2$. The [general band expansion](PrimeLagHighExpansion.lean)
and [multiplicity estimate](PrimeLagHighMultiplicity.lean) cover all $2r$
slots. For $m≤r$ distinct offsets the [average divisor loss](PrimeLagHighAverage.lean)
gives $O_r(H^m(\log y)^{2r-m})$. The witness uses $m^2$ factors, with
the offsets on the diagonal and ordered distances elsewhere.
For $m>r$ the bound is $O_r(H^r(\log y)^{2r-m}(\log H)^{K_r})$.
The [even transfer](PrimeLagEvenTransfer.lean), [two digit counts](external/PrimeLagEvenTransfer.lean)
and [prefix implication](PrimeLagNearLinear.lean) reduce the desired
loss $d^{1+ε}$ to [`evenInput`](PrimeLagEvenTargets.lean) for every
fixed $r≥2$. Direct author checks through `07c02c0` passed on Lean 4.33
with standard axioms. Combined and independent replay remain pending.

**Near-linear lag loss on Lean 4.33.** At `69b3d72` the [unconditional theorems](external/PrimeLagNearLinear.lean)
give the [shell and prefix bounds](PrimeLagEvenTargets.lean). For every $ε>0$
there is one $c_ε>0$ such that for every fixed real $A≥0$, eventually
in $n$, for every $1≤d≤(\log n)^A$ and both $a=0,1$, at least
$c_ε n/d^{1+ε}$ starts $n≤i<2n-d$ have $b_i=b_{i+d}=a$. The prefix
count of $0≤i<N-d$ is at least $c_ε N/(3d^{1+ε})$ eventually for each
fixed $d≥1$. These are lower bounds. The constants can depend on $ε$.

For each fixed $r≥2$ the [level](PrimeLagHighDepth.lean) $y=⌊n^{1/(252r)}⌋$
satisfies $(y^{42})^{2r}≤⌊n^{1/3}⌋$. The [progression estimate](PrimeLagHighRate.lean)
at genuine odd primes and [signed sides](PrimeLagHighSide.lean) give a
[weighted window moment](PrimeLagHighWindow.lean) at most
$C_r Hn(H+\log n)^r/(\log n)^r$. The same clipped integer test at cap 20
has [projection](PrimeLagHighProjection.lean) at least $κHn$ for $κ=1/(8064r)$.
The [width proof](PrimeLagHighWidth.lean) takes $B=112896r$,
$H=⌈Bd^2\log n⌉$. The [finite transfer](PrimeLagEvenTransferTargets.lean)
requires the non-strict margin $(p_{2n}+H)d^2≤κHn/2$, so $Bκ=14$ suffices.
It gives the real exponent $2r/(2r-1)$.

Direct checks `73629` and `63100` passed with standard axioms. The [controls](external/PrimeLagEvenControls.lean)
include $r=2,3,51$, $32^{6/5}=64$ and the exact margin. Scratch check
`37657` covered 800 weighted windows and 1,680 lag charges per order
$r=2,3,4$ plus the prefix endpoints for $2≤N≤200$, $1≤d≤N+1$.
At $d=1$ the first four digits 1011 give counts $(00,11)=(0,1)$ both
in the $n=2$ shell and in the $N=4$ prefix.
Run `bash research/check-prime-lag-even.sh` at `00d99e5` on the prepared dependencies.
Author run `35592` exited 0 on Lean 4.33.0 `d8b18978`. All 299 inputs
matched the pin before and after, including all 246 from `d7bded9`.
The 295 fresh modules in the import closure gave 188 distinct standard-only
axiom reports. All 14 temporary transformations, 272 prepared hashes and
resolved compiled paths matched. Stock `--fresh` replayed
`research.external.PrimeLagEvenCheck` against the compiled closure.
The two tactic-style warnings were in the temporary copies of
`PrimeGapDensity` and `GapTailScale`. The log SHA-256 is
`2e8945c772bbbcad51503e6c5537c9fca1a3d6f96b8d6a6fe789bf73a6bbf878`.
The read-only snapshot in `.lake/moments63/lag433/even-00d99e5` passed
receipt checks in run `1459`. Its source and object manifest SHA-256
digests are `d5d3acbc834bd986f405aad8d5c6f2f967078f3efd6f2e4edcba0d6899a2234b`
and `31cfc31f1e64f620003589cb72611c02c7be8828e79a148144cd42ecd8c056fd`.

Independent run `90148` exited 0 at `00d99e5`. All 295 local modules
compiled afresh under strict settings. The full stock `--fresh` replay passed
with 188 distinct standard-only reports. All 299 pinned inputs matched,
including the 246 earlier inputs. The reviewer checked 272 prepared source
hashes and resolved imports, all 14 temporary substitutions and the same
two style warnings. The log SHA-256 is
`3836ae06a518522e0c6b6b65426142ae1cccebd62846e980e4395ef34b1c5abe`.
The [receipt check](check-prime-lag-even-receipts.sh) passed on both
read-only snapshots. In `.lake/sol-prime-lag-even.3ZHUjl/even-00d99e5`
the source receipt was serialized in path order with all entries preserved.
Only `PrimeGapDensity` and `GapTailScale` have different object hashes,
with the temporary directory names embedded. The independent object
manifest SHA-256 is
`07f247be5ecfe2004414f273f6259c7da1d745b48e13f14a22e4be891954f954`.

**Exact linear lag cost remains conditional.** At `6a301a7` the
[finite trimming inequality](PrimeLagHighTrim.lean) turns the [signed tail
hypothesis](PrimeLagLinearTargets.lean) into [shell and prefix bounds](external/PrimeLagLinear.lean)
with loss $d$. It suffices to prove [offTailLaw](PrimeLagHighOffCenterTargets.lean).
At $r=2$, $H=⌈225792d^2\log n⌉$ and $y=⌊n^{1/504}⌋$, put
$U_{p,t}=χ_4(p)T(p+t)-A$ for prime anchors $p$ and $0≤t<H$,
where $A$ is the scaled test at the prime. For arbitrarily large fixed
$K$ the missing estimate is
$\sum_{p,t}(U_{p,t}-\max(-Kd,\min(Kd,U_{p,t})))≤Hn/(16·16128)$
eventually for all lags up to each fixed logarithmic power.
[Removing the anchor](PrimeLagHighOffCenter.lean) costs
$O(Hn/K^4)$ by the [fourth moment](external/PrimeLagOffCenter.lean).
The sum need not be nonpositive at arbitrary parameters. For $n=47$,
$[Y,Z)=[227,503)$, $y=83$ and $H=27$, all surviving integers are primes.
In units of $A$ the computed sums at thresholds $0,1,2,3,4$ times $A$
are $-458,-119,12,-8,0$. This checks the finite expression only.

The [scalar obstruction](PrimeLagHighBarrier.lean) shows that any fixed
finite list of even-moment bounds is insufficient by itself. With
$d=L^{2R+1}$, constant occupancy $2d^2$ and $dL$ cells, put lead and
charge $2d^2$ and test $dL$ on one cell, zero elsewhere. The mean
projection is $4d^2-dL$, all orders $2r≤2R$ obey the bounds, and mean
charge is only $2d/L$. This model imposes no prime interval structure.

Author run `33376` at `6a301a7` exited 0 on the read-only snapshot of
`00d99e5` with `bash research/check-prime-lag-linear.sh .lake/moments63/lag433/even-00d99e5`.
The launcher expects the 299-source receipt in bytewise path order.
For a different ordering preserve the original and validate identical
full-line multisets before reordering a copy. Under `LC_ALL=C sort` the
SHA-256 of the complete source lines is
`71cf9666ff116779eb10721ade8f72a2a64f7b13bdeb98f24e36cea8ce3581ad`.
The eight fresh modules had eight individual stock replays and eight
standard-only axiom reports without warnings. Both snapshot receipts
matched before and after. The nine-input receipt and log SHA-256 are
`65fc248f546d355f1e4f185c7e9a0b33227788175bef020c358d514bc4d9d781`
and `232490b6d2ffa87d0ae2c80e55f3aabcbb5ef74b6c60650d16363e71f1750842`.

Independent run `44205` exited 0 at `6a301a7` on the independent snapshot.
The reviewer matched all nine inputs, compiled and stock-replayed all
eight modules afresh with eight standard-only reports and no warnings,
and checked 17,496 clipping cases and 108 prime controls. The log SHA-256
is `b47ac75d89bcc76743deb4f73bd5a3085e3c6a61b8f7c3eb60fde89b4d860775`.
The signed residual estimate remains open.

**Quantiles and dyadic exceptions.** At `d90300f` the
[unconditional prime results](external/PrimeLagPack.lean) passed direct Lean 4.33
checks (`44735`, standard axioms). For every $ε>0$ there is $c_ε>0$
such that for each fixed real $A≥0$, eventually in $n$, whenever
$D≤(\log n)^A$ and $∅≠S⊆[1,D]$, one $d∈S$ has **both** 00 and 11 counts
at least $c_ε n (|S|/D)^{1+ε}$ within $[n,2n)$. The [prefix version](PrimeLagPackQuantile.lean)
uses $0≤i<N-d$ and the full range $D≤(\log N)^A$, with a reduced constant.
Thus for any prescribed fraction of the lags, some lag in it has a positive
proportion of both pairs. The lag can depend on the shell and set.

The stronger [common-divisor bound](PrimeLagPackTargets.lean) is
$c_ε n|S|/(D\max(1,g)^ε)$. If every member is an odd multiple of one
positive integer, $g=\gcd(S)$, otherwise $g=0$. A shortest
[odd signed sum](PrimeLagPackGrid.lean) equal to $g$ has length $ℓ$ with
$ℓ|S|\max(1,g)≤16D$. [Zero extension](PrimeLagPackTransport.lean)
charges the two boundary pieces at each step without wrapping.
[Prime progression error](PrimeLagPackScale.lean) and the
[near-linear lower bound](PrimeLagPackPrime.lean) at $g$ yield the simultaneous result.
At $g=0$ all $n$ indices match themselves.

In $[D,2D]$ with $1≤D$ and $2D≤(\log n)^A$, let $S$ consist of the lags
where either count is at most $Kn/d$. For all $K≥0$, if $S$ is nonempty,
[the number of exceptions](PrimeLagPackBadTargets.lean) is at most
$C_ε K\max(1,g)^ε$ and hence $O_ε(KD^ε)$. For an absolute small $K>0$
all such lags are odd multiples of the same positive integer. This permits
an exceptional singleton and leaves the all-lag $1/d$ bound open.

Exact finite checks in `22664` covered every nonempty subset of $[1,14]$
(16,383 sets, 16,237 with $g=0$), 86,870 binary and 32,489 prime-shell
transport cases and 16,472 prefix endpoints. For $S=\{13,14\}$ the shortest
odd zero sum has length 27. For $S=\{7,11\}$ the displacement is 1 at length 5.
Run `bash research/check-prime-lag-pack.sh .lake/moments63/lag433/even-00d99e5`
on the retained snapshot. Author run `89976` exited 0 on Lean 4.33.0
`d8b18978` at `d90300f`. All 14 inputs matched. The snapshot guard passed
before and after. The 12 fresh modules passed individual stock replays
with 21 distinct standard-only axiom reports and no warnings. The receipt
and log SHA-256 digests are
`b6993b6d0a227264d9c2b5f9875aac94d9e566cd0acc80cfd0506fc6e9ed4675`
and `f622386ebf1c092ff257f760905c5303ce801f8e94ac78127d6304b5a7f1a5ce`.

Independent run `5032` exited 0 at `d90300f` on Lean 4.33.0 `d8b18978`.
All 14 pinned source hashes and bytes matched before and after. The
snapshot guards and receipts passed. All 12 modules compiled afresh
under strict settings and passed individual stock replays. The 21
reports used only standard axioms, with no warnings. The reviewer
reproduced all finite controls and checked that the same lag works for
both digits and that the common divisor is local to one dyadic interval.
The log and controls SHA-256 digests are
`8655e8231c7fe5bfcf2737cc1d268385bb627f4f5ad0eee54e00642905ef2ec0`
and `6d87d4bfbfdc156c60e30a35c14bcf4bfeb9ba7bbadce7435eca846150264601`.

**One qualifying width suffices.** For a fixed integer $C≥1$ and
arbitrarily large fixed $K$, the [signed mean hypothesis](PrimeLagIntervalTailTargets.lean)
asks, for every fixed $A∈ℕ$, eventually uniformly for $1≤D≤(\log n)^A$,
with $H_m=⌈225792m^2\log n⌉$, that
$\sum_{m=D}^{CD}\operatorname{offTail}(n,H_m,Km)≤\sum_{m=D}^{CD}H_m n/258048$.
The coefficient is real in both [printed tests](external/PrimeLagIntervalAdapter.lean).
The signed terms can cancel. [Selecting one term](PrimeLagIntervalPick.lean)
keeps its threshold $Km$ while replacing the rank lag $m$ by $D$ in
the boundary estimate. At `7641cba`, [the actual fourth moment](external/PrimeLagInterval.lean)
at exponent $A+1$ controls the anchor error. Direct Lean 4.33 checks
passed for the implication to [uniform shell and fixed-lag prefix bounds](PrimeLagLinearTargets.lean).
The signed estimate and the unconditional all-lag $c/d$ rate remain open.

**Two-lag theorem.** At `36a608d` write $g=\gcd(d,e)$ and assume $d,e>0$
and $d/g+e/g$ odd. For every binary block of length $n$, let $M(d)$ count
all equal pairs at rank gap $d$, wholly within the block. A [closed odd walk](PrimeLagCycle.lean)
gives $eM(d)+dM(e)≥g\max(0,n+g-d-e)$.
[Alternating digits](PrimeLagCycleShell.lean) attain equality at $(d,e)=(1,2)$.
This example establishes sharpness for arbitrary binary blocks only.

For every $η>0$ and fixed real $A≥0$, eventually uniformly in such lags
$d,e≤(\log n)^A$, the [actual prime counts](external/PrimeLagCycle.lean)
satisfy $eC_a(d)+dC_b(e)≥(1/2-η)gn$ for all $a,b∈\{0,1\}$.
Here $C_a(d)$ counts $aa$ in $[n,2n)$ or in $[0,n)$, with both endpoints
inside. The [prefix proof](PrimeLagCyclePrefix.lean) sums disjoint shells.
In each setting one $j∈\{d,e\}$ satisfies $C_a(j)≥(1/2-η)gn/(d+e)$ for both
digits. Direct Lean 4.33 checks passed. Sharpness for the primes and
limiting frequencies are open.

[Explicit consequences](external/PrimeLagCycleSharp.lean) at `bef1951`
apply to shells and prefixes. For each $η>0$ and real $A≥0$, eventually
for every $1≤d≤(\log n)^A$, one of $d,2d$ gives both counts at least
$(1/6-η)n$. If either count at $d$ is $≤Kn/d$ for any $K≥0$,
**both** counts at $2d$ are at least $(1/2-η-2K/d)n$. The proof uses
exponent $A+1$ to include the doubled lag. For fixed $0≤K<1/5$, any
two such small-count lags within a factor of two and in the same
logarithmic range must have equal 2-adic valuations.
[Balanced periodic controls](PrimeLagCycleSharp.lean) `0011011001` and
`001011` show the limits of balance alone. In $k$ periods, each digit
gives respectively $(2k,k)$ and $(k,k)$ equal pairs at lags $(1,2)$,
up to losses of at most the lag at the right endpoint.

At `36a608d`, author run `12507` on Lean 4.33.0 `d8b18978` exited 0.
All 19 inputs matched. The 17 fresh modules passed individual stock
replays with 21 standard-only reports. At `bef1951`, run `47178`
exited 0 with three fresh modules and three individual stock replays
on those same 17 objects, seven standard-only reports and no warnings
in either run. The 22 inputs matched, with both snapshot guards passing.
The log SHA-256 digests are
`5fb2008aa18e9a21224cb6bd2cfaf5ccecd2f06560de6e44ffc12c1944baaee0`
and `e084df0952729313302a6c9fd0417bab8f0c2946b3429a9e3ce5b72014b8566a`.
The combined input receipt has SHA-256
`4b1dcc250d8c10ffb2c191e63f832f8511241b57327987a12e8f5578c865093c`.
Use `bash research/check-prime-lag-cycle.sh .lake/moments63/lag433/even-00d99e5`
for the [combined replay](check-prime-lag-cycle.sh).

Independent run `64352` exited 0 at `bef1951` on Lean 4.33.0 `d8b18978`.
All 22 inputs matched the manifest and pinned bytes before and after,
as did the snapshot guards and overlay checks. All 20 modules compiled
afresh under strict settings and passed individual stock replays with
28 distinct standard-only axiom reports and no warnings. Review of
`abccdae` confirmed the quantifiers, the conditional bridge and both
periodic controls. The reviewer also ran 17,280 prime endpoint checks.
SHA-256 digests for replay, finite controls and threshold controls are
`2766c0d98a54fac3241113d9be527fa633df2c74e8627704d65a2b5d478536cc`,
`6144c339723f2e38fc8860a16f921b5a51aa0471f048cdeea6993a9e5bfd1b59`
and `6e33a4b8f26208ae7c238950c3f422224e694be2411b963e729a6317568a7a08`.

**Next Lean target, open.** Test the same exclusion for the actual prime
shells at $K=1/5+1/(40\max(d,e))$ except $\{d,e\}=\{1,2\}$. Retain the
[progression error](PrimeLagCycleShell.lean) at a higher logarithmic
power to absorb the integer margin $(2d-e)(2e-d)$ when both factors
are positive. For $e=2d$ or $d=2e$ use the gcd factor.

### Prime class inputs

Direct Lean 4.33 checks at `a5b9806` proved both [inputs](PrimeClassTargets.lean)
with the three standard axioms. The [native order](external/PrimeClassCount.lean)
is the increasing sequence of primes coprime to fixed $q>0$, starting at
index zero. The first omitted eligible prime minus one gives the inclusive
endpoint. Every real weight summing to zero on the units has
[prefix sums](external/PrimeClassLead.lean) bounded by
$K n \exp(-c\sqrt{\log n})$ at all ranks through $3n$ for sufficiently large
$n$. The [progression estimate](external/PrimeClassLeadTargets.lean)
uses `Erdos696.exists_eventually_piMod_sw_nat` for reduced classes of
moduli divisible by $q$, through any fixed positive power of the logarithm.
The [pinned source](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos696/SiegelWalfisz.lean#L178)
works for composite moduli too.

For every natural $A$, eventually all partitions and all $P≤(\log n)^A$
satisfy [the explicit budget estimate](external/PrimeClassInput.lean)
$n≤1200(\log n)^{2A+6}\sum_{n≤i<2n} f(i)$ under the
[interval condition](PrimeBinaryTargets.lean). Even constant partitions
are allowed. For physical width $H=\lfloor(\log n)^{2A+4}\rfloor$ the
[packet](external/PrimeClassPacket.lean) contains the primes at native
ranks $[H^2,2H^2)$. Each auxiliary prime $\ell>8H$ contributes
$1/\ell-1_{\ell\mid t}$ at integer $t$, multiplied by its periodic sign.
For unequal shifts each [mixed term](external/PrimeClassMixed.lean) costs
at most $2n/\ell^2+2qE$, where $E$ bounds [shell errors](external/PrimeClassShell.lean)
at $q$ and $q\ell$. Thus the [projection](external/PrimeClassProjection.lean)
keeps at least half its diagonal.

Run `bash research/check-prime-class-finite.sh` for the independent finite
part at `2f4ea61`. Author and independent Lean 4.33 checks each passed
11 strict builds and 11 stock replays with 12 standard-only reports.
For weights of period $q$ bounded by one in absolute value and primes
$q,H<\ell≤R$, [the second moment](PrimeClassVariance.lean) is at most
$ZH\sum_{\ell\in S}1/\ell+2qR^4H^2$. For strictly increasing positions $p$
and $H≤p(n)$, the [energy](PrimeClassEnergy.lean) is at most
$32p(2n)P^2+4H^2\sum f$. The [controls](PrimeClassFiniteCheck.lean)
give moment 32 at $q=H=2$, $S=\{3,5\}$ and $Z=30$, energy 4 and pairing
$-6$ on a separate shell, and failure without an origin guard.

Run `bash research/check-prime-class-words.sh` at `cf70e4e` with
the prepared Lean 4.33 packages. Its
[Chebyshev bound](external/PrimeClassRate.lean) avoids a dependency on
the prime number theorem at native ranks. The launcher rebuilds 12
local library modules, four unchanged upstream modules and 43 research
modules. It uses no earlier project build or Wiener module. Of 272
checked BoundedGaps source hashes, exactly 227 modules occur as prepared
compiled imports. The author compiled all 59 fresh modules at `755d885`.
The original report check rejected line wrapping after compilation.
The corrected launcher at `cf70e4e` checks 53 ordered axiom triples,
including a wrapped positive fixture and a fourth-axiom rejection.
Author session `91099` exited zero on all 59 preserved objects after the
report correction. Independent session `17521` at `cf70e4e` exited zero
with 62 inputs matching before and after, 59 fresh builds and 59 stock
replays, 53 standard-only reports in order and all 286 actual import
paths verified. The Lean sources match `755d885`. No diagnostics.
The SHA-256 of the independent log is
`26ba0b488e5c5172e1c8383d5da328d05d43c03b0fc18f9f4fdaea0d34f3b6ca`.
The two read-only snapshots agree byte for byte. The
[receipt guard](check-prime-class-base.sh) pins the source map to
`f8a12f495ffd531c11938dd819d81e530ac7d5ac6cffe9afcdcbf617a0adaa47`
and the object map to
`91b8a63b19e47a91f253dd9d53ce192a5b947f1ca7207a340044b06dea1b9a74`.

The independent finite check used $n=369$, $H=3$, $S=\{29,31,37\}$.
The quadratic character modulo five and its lift to 20 retained,
respectively, $3261143/3452733$ and $3138703/3452733$ of the diagonal.
These examples pass the projection inequality directly. The measured
errors fail $qE≤n/\ell^2$ here. That estimate is eventual.

**Arbitrary real weights and unequal binary classes.** Direct Lean 4.33
checks at `6b83958` give [uniform leads](external/PrimeClassVariation.lean)
after fixing $q$ but before choosing any centered $|w|≤1$. At fixed
positive $d$, [one class](external/PrimeClassDiagonal.lean) with
$|w(u)|≥1/d$ suffices for [the cost](external/PrimeClassWeightCost.lean),
even for noncentered weights. The factor 1200 becomes
$1200(2qd^2)^2$ with the same log exponent $2A+6$. The
[width](external/PrimeClassWeightWidth.lean) uses power $2A+4$ for the
test and $2A+5$ when choosing auxiliary primes. For one-density $a/m$
with $0<a<m$, [both inputs](external/PrimeClassWeighted.lean) hold for
$(a-mz)/m$. The [modulo-five controls](external/PrimeClassWeightControls.lean)
read two and eleven at eligible ranks 0 and 3. They give $1/4,-3/4$
for the singleton partition and $0,1$ for the sparse weight. Run
`bash research/check-prime-class-weighted.sh .lake/moments63/lag433/prime-class-cf70e4e`
or use the independent base
`.lake/sol-prime-class-words.UIAcJ6XQ/prime-class-cf70e4e`.
Stock replay and independent verification of this extension are pending.

**Open.** For unequal classes, round the normalized prefix sums down to
apply the [return bound](#rational-return-slopes) under
$m\lfloor(t+1)^2/4\rfloor<k+t$. For $q≤(\log n)^D$, make the height
cutoff uniform, enlarge the progression range for $q\ell$ and absorb
$q$ into the exponential error.

**Multicolor direction, open.** For a surjective reading with $r≥2$
symbols seek $(r-1)k+1$ frequent words. At a prefix length $j<k$ with
$E-V<r-1$, use the $V$ length-$j$ prefixes of the list as vertices and
the $E$ length-$(j+1)$ prefixes as edges. Target the suffix if present
and otherwise put a loop at the source. Every vertex has an outgoing
edge. Each weak component therefore contains a cycle. Try solving
$w(\mathrm{first})=d_C+g(\mathrm{target})-g(\mathrm{source})$ with a
centered letter weight, one drift per component and one potential fixed
to zero per component. The dimension count gives a nonzero weight.
Normalize $\max |w|=1$, which bounds $|d_C|≤1$ by a cycle and the
potential range by $2V$. Consecutive good starts use genuine edges.
On each run charge $|d_C|$ per start, costing at most twice the uniform
lead bound plus $O(V)$ by telescoping. Charge missing starts and run
boundaries separately. This avoids needing any lower bound on nonzero
drifts. The [uniform lead](external/PrimeClassVariation.lean) bounds
total absolute class-count error before choosing the weight.

### Binary readings of reduced classes

The [transfer](PrimeBinaryWords.lean) at `641f5dd` uses [two inputs](PrimeBinaryTargets.lean)
for a stream $z$ with signs $1-2z_i$. Its prefix sums through $3n$ must
be $O(n\exp(-c_0\sqrt{\log n}))$, with $c_0>0$. For every fixed $A≥0$
there must also be $b>0,B≥0$ such that eventually for all $1≤P≤(\log n)^A$,
every $0≤f≤2$ bounding the absolute sign sum on every subinterval of
$[n,2n)$ by $4P$ plus the sum of $f$ there costs at least
$bn/(\log n)^B$ on the whole shell.

The [conclusion](PrimeBinaryWordTargets.lean#L28-L43) has one $c>0$ and
$T=\exp(c\sqrt{\log n})$. For every fixed $A≥0$, eventually for all
$1≤k≤(\log n)^A$, a list of at most $k+t$ words with $t^2+1<2k$
misses at least $T$ complete starts. Eventually for all $k≥1$ with
$2^k≤n/T^2$ there are at least $k+⌈\sqrt{2k-1}⌉$ distinct words with
at least $T$ overlapping occurrences each, wholly in $[n,2n)$.
The [run labels](PrimeBinaryRuns.lean) count exits from the list, with
two possible successors per word. The proof uses the
[opposite-return bound](#opposite-returns).

The [partition proof](PrimeClassWords.lean#L17-L70) at `50f7cf8`
assumes [inputLaw](PrimeClassTargets.lean). It applies both to the
ordered primes coprime to fixed $q>0$ and to **all primes** starting
at $p_0=2$, with arbitrary bits at primes dividing $q$. A balanced
partition puts half the unit classes on each side. Two readings with
$y_{a+i}=z_{b+i}$ for all $i$ have prefix sums differing by at most
$2(a+b)$. The [shift proof](PrimeBinaryShift.lean) replaces $P$ by
$P+a+b$ and uses log power $A+1$, keeping the same shell endpoints.
The [prime alignment](../RokickiConstant/General/ResidueRuns.lean#L415-L425)
supplies such shifts. No uniformity over moduli is asserted.

Multiplication by a unit of negative character interchanges the two
signs for every nonprincipal quadratic character, including imprimitive
ones. Every binary reading separating those signs works. At `9881acc`
[decoding](PrimeClassDecoding.lean) uses the length-one conclusion
to exclude an eventual tail of ones. The [Legendre target](PrimeClassWordTargets.lean)
thus covers both the coefficients of $x=$ `Real.legendreConstant ℓ 2`
for odd prime $ℓ$ and $⌊2^{i+1}x⌋\bmod 2$. The inherited definition
uses bit zero at $p=ℓ$.

**Check by hand.** Use primes $2,3,5,7,11,13,17,19,23,29$ and bit
$[χ(p)=-1]$. Modulo five the nonsquares are 2 and 3. The first eight
bits are `11010110` (214), or `11101101` (237) omitting 5. Inflate
that character to modulus 20, so both 2 and 5 now have character zero.
The first eight are `01010110` (86), or `11011010` (218) omitting both.
These examples check indexing. No frequency limit follows.

The [final application](external/PrimeClassWords.lean) passed independent
Lean 4.33 stock replay, including `legendre_five_digits`, with the
three standard axioms. See [prime class inputs](#prime-class-inputs)
for the scope of the combined check.

### Frequent prime words

At `d0fab84` the [closed 4.33 endpoints](external/PrimeWordSix.lean#L15-L24)
use the original [prime blocks](../RokickiConstant/General/PrimeBlocks.lean#L35-L37).
[Count](PrimeWordShellTargets.lean#L14-L21) every start $n≤i$ with
$i+k≤2n$, including overlaps. Write $T=\exp(c\sqrt{\log n})$.
For some $c>0$, eventually for **all** $k≥3$ with $2^k≤n/T^2$, at
least $k+3$ different words occur at least $T$ times **each**. In
particular one $c>0$ works for every fixed $0<γ<1$ and eventually all
$3≤k≤γ\log_2 n$. The start threshold can depend on $γ$. The same counts
are lower bounds inside the first $2n$ digits. The frequent list can
change with the shell. No positive limiting frequency follows.
For every fixed real $A≥0$, eventually at **every** $3≤k≤(\log n)^A$,
[each list](PrimeWordSixTargets.lean#L14-L30) of at most $k+2$ words
misses at least $\exp(c'\sqrt{\log n})$ complete starts, with $c'>0$
independent of $A$. The [basic endpoints](external/PrimeWordShell.lean#L42-L63)
give the analogous conclusions with $k+1$ words and lists of size $k$
starting at length one.

On a long interval covered by $k$ words the [prefix counts](PrimeWordPeriod.lean)
must tie at successive lengths, giving a deterministic extension
and a periodic tail of period at most $k$. The [prefix discrepancy](PrimeWordBalance.lean)
forces this period to balance. For a list of frequent words, at most
[four neighbors per word](PrimeWordBoundary.lean#L14-L25) can border a
rare run. The [interval budget](PrimeWordBudget.lean) charges the
rare starts and one radius-$O(kE)$ neighborhood per boundary, where
$E$ bounds absolute prime-sign partial sums through $3n$. The
[finite dichotomy](PrimeWordCost.lean) and [scale argument](PrimeWordScale.lean)
use the same discrepancy and budget inputs as the mixed pairs.

The [stronger estimate](PrimeWordSixScale.lean#L15-L31) also uses
linear counts of 00 and 11 at rank lags one and two. If few starts
are marked, [find these pairs](PrimeWordSeed.lean#L30-L69) far from
any omitted word and the shell ends. The [run ends](PrimeWordTriples.lean#L33-L72)
give 001, 100, 110 and 011. Lag two supplies one of 000 and 010
and one of 101 and 111. A list of at most $k+2$ words with these
six prefixes has a tie in prefix counts between lengths $3$ and $k$
(or is already impossible at $k=3$). On runs of good starts the
[tie fixes two extra digits](PrimeWordExtend.lean#L15-L46).
The [length-$k+2$ budget](PrimeWordLift.lean#L15-L59) then applies,
since doubling the marking radius covers the starts lost in the extension.
The [cyclic control](PrimeWordFlow.lean#L15-L32) `11011000` has six triples,
seven four-letter words, and all four ordered pairs at each lag 1 through 7.
It has no unequal pairs at lag 8, so it only tests short-lag support.
The [Shiu result](external/RecurrentPrimeWords.lean) gives $2k$ words
infinitely often for fixed $k$, without their counts in each shell.

For $n=16$ the odd primes from 61 through 137 give
`0110110001100110`. The 14 triples are `011`, `110` four times each,
`001`, `100` twice each and `000`, `101` once each. This tests indexing
only. The proof gives no numerical starting shell.

Run `b=.lake/moments63/lag433; bash research/check-prime-word-shell.sh "$b/even-00d99e5" "$b/switch-b233efc"`.
The two guarded inputs supply 295 and 26 compiled dependencies.
At `d0fab84` author 4.33.0 (`d8b18978`) fresh elaboration and stock
replay passed for all 19 modules including all 11 from the basic proof,
with 280 compiled imports checked, 31 standard-three reports and no
diagnostics. Independent fresh elaboration and stock replay matched
all 19 modules, 31 reports and 280 imports. All 20 files matched the pin.
The 299-source and 295-object guard and the 26-object switch guard passed
before and after both runs. The cyclic control was reproduced independently.

At `b6989d0` author 4.33.0 (`d8b18978`) fresh elaboration and stock replay passed
for all 11 modules including `PrimeBlocks`, with 280 import paths checked,
14 standard-three reports and no diagnostics. Independent fresh checks
and stock replay matched all 11 modules, 280 imports and 14 reports.
The 12 source and launcher files matched the pin. Both dependency guards
passed before and after replay. Trial division reproduced the triple counts.

### Opposite returns

At `0fab3fa` the [prime return proof](external/PrimeWordReturn.lean#L15-L27)
passed direct 4.33 elaboration. Let $T=\exp(c\sqrt{\log n})$.
For one $c>0$, for every fixed real $A≥0$, eventually at all
$1≤k≤(\log n)^A$, a list of at most $2k$ length-$k$ words missing
fewer than $T$ complete starts has [opposite returns](PrimeWordVisitTargets.lean#L14-L33).
The same conclusion holds for the list of all words occurring at
least $T$ times if $2^k≤n/T^2$ and its size is at most $2k$.
All four endpoints carry the same word. All starts in the two **closed**
intervals belong to the list and all their words fit in $[n,2n)$.
The two **half-open** sums of $+1$ for digit 0 and $-1$ for digit 1
have opposite strict signs. The intervals may touch or overlap.
For $n=16$, $k=4$, the chosen returns of `0110` use starts 16, 19
and 24. The signs sum to $-1$ on $[16,19)$ and $+1$ on $[19,24)$.
The seven distinct words at starts 16 through 24 suffice for these
two walks. The whole shell has eight distinct words at starts 16 through
28. It adds `1001` at 26 and has another copy of `0110` at 28.

Let $S$ be the list, $r=2n+1-k$ with natural subtraction, and
$B$ the [omitted complete starts plus the sentinel](PrimeWordBudget.lean#L15-L16)
$r$. Thus $|B|=\mathrm{misses}+1$. Mark every shell index that is
not a good start, including the clipped tail $[n,2n)∩[r,2n)$, and
[first visits](PrimeWordVisit.lean) to each pair of word and signed
prefix height in a good run. If there are no opposite returns, each
word can [inherit](PrimeWordInherit.lean) only one distinct unmarked
height from before a queried interval. Unit steps visit every
intervening height. The [mark bound](PrimeWordVisitCost.lean#L15-L55)
is $|B|+k+(|∂B|+1)|S|(2⌊E⌋+1)$, where $E$ bounds absolute signed
prefix heights through $3n$. Here $∂B$ contains the members of $B$
with a neighbor outside $B$, using natural subtraction at zero.
The [boundary count](PrimeWordBoundary.lean) limits the number of runs.

The [finite theorem for any binary stream](PrimeWordLoopWalkTargets.lean#L63-L70)
at `913fab8` says that two such returns using at most $k+t$ different
words force $2k≤t^2+1$, with integers $k≥1$, $t≥0$. Let $p(j)$ count
distinct $j$-prefixes at the same starts in the two walks. The
[proof](PrimeWordLoopBinary.lean) shows $p(j)>j$ and
$2j≤(p(j)-j)^2+1$ by induction. Prefix counts increase strictly.
An increase by at least two adds at least three to the square. With
an increase by one, a unique branching prefix has [first returns](PrimeWordLoopExcursion.lean)
of opposite signs. For $j>0$, writing $s=p(j)-j$ and $P,Q$ for
their lengths, put $r=\min(s,P+Q-j-1)$. The periodic streams admit
shifts agreeing on $P+Q-r-1$ digits. In the [double sum](PrimeWordLoopWindow.lean)
over their periods, shift the indices by $-a$ modulo a common period,
$a=⌊r/2⌋$, $b=r-a$. Only two opposite corner triangles can contribute.
Their total is at most $a(a+1)+b(b+1)$ and at least $P+Q$. Thus
$2(j+r+1)≤2(P+Q)≤(r+1)^2$, giving $2j<s^2$ as required.

**Sharpness of the finite argument.** For each $k≥1$ the
[minimum](PrimeWordExtremal.lean#L70) over arbitrary binary streams
and two returns with opposite signed sums to a common $k$-word is
$k+⌈\sqrt{2k-1}⌉$ distinct words. A [return](PrimeWordExtremalTargets.lean#L16)
means equal endpoint words. Intervening visits are allowed.
Both endpoints count as starts, and the sign sum omits the last one.
This gives no upper bound for the primes.

For excess $t≥1$, set $m=⌊t/2⌋$, $a=⌊(t-1)/2⌋$,
$U=1^m0^{m+1}$ and $V=U^a1^{a+1}$, of lengths $P,Q$.
The [construction](PrimeWordExtremalPeak.lean#L56) uses $UUVVU^\infty$.
With $0$ weighted $+1$ and $1$ weighted $-1$, the returns at starts
$0,P,2P+2Q$ have sums $+1,-1$. The periodic $U$ stream and $V$
agree through the first $K-1=aP+m$ letters, where $K=⌊(t^2+1)/2⌋$.
Thus the [first copies](PrimeWordExtremalSplice.lean#L38) of the two
blocks represent all observed $K$-words, giving at most $P+Q=K+t$.
[Strict growth](PrimeWordExtremal.lean#L32) bounds every shorter count
by $k+t$ on these same returns. Choose the least eligible $t$.

The [kernel controls](PrimeWordExtremalControls.lean#L17) use blocks
$0,1$ and $100,1$ at $t=1,2$, giving counts two and four at $k=1,2$.
Run `bash research/check-prime-word-extremal.sh` on prepared Lean 4.33.
At `41a8b9e` all eight generic inputs matched `7e5697b`. Author and
independent strict builds and stock replay passed all 14 modules
on Lean 4.33.0 (`d8b18978`), Mathlib `db584cd6`. All 16 reports used
the standard three axioms. An independent check regenerated the
witnesses at every eligible $k$ for $1≤t≤24$ and enumerated the
induced graphs at $k=1,2,3,4$, obtaining minima $2,4,6,7$.
See the [graph equivalence and primary-source comparison](opposite-returns.md).

#### Rational return slopes

For any binary stream and integers $0<a<m$, [weight](PrimeWordSlopeTargets.lean#L13)
each digit $z_i$ by $a-mz_i$. Retain the common endpoint word and closed
list coverage above. A positive return sum puts its frequency of ones
strictly below $a/m$, a negative sum strictly above. [Two such returns](PrimeWordSlope.lean)
with at most $k+t$ distinct words force the [integer inequality](PrimeWordSlopeFloorTargets.lean)
$k+t≤m⌊(t+1)^2/4⌋$ and hence $4(k+t)≤m(t+1)^2$.
No reduction to lowest terms is required. This finite implication takes
the returns as hypotheses.

For a walk of length $P$ with original signed sum $F$, the [new score](PrimeWordSlopeWalk.lean)
is $mF+(2a-m)P$, twice the centered sum. In the [period determinant](PrimeWordSlopeWindow.lean)
the length terms cancel. The [controls](PrimeWordSlopeControls.lean)
recover the half-slope theorem and check `00010100` at starts $0,1,6$.
At slope $1/3$ the two sums are $+1,-1$ and the three length-two words
give equality. Complementing the stream reverses both signs at $2/3$.

**Exact reciprocal threshold.** For every $m≥2$, $a=1$ or $a=m-1$,
$k≥1$ and $t≥0$, the integer inequality is also [sufficient](PrimeWordSlopeCapacity.lean#L64)
in arbitrary binary streams. The minimum is $k$ plus the least such $t$.
At $m=2$ this reduces to $2k≤t^2+1$. At $m=4,t=2$ the [boundary check](PrimeWordSlopeBoundary.lean)
permits $k=6$ and excludes $k=7$, although the coarser square bound allows both.

More generally take $b,r≥1$ and $P≥b$ with $aP+1=mb$. Set
$Q=(ar-1)P+r$, so $P+Q=mbr$. The [blocks](PrimeWordSlopeBlocks.lean)
$U=0^{P-b}1^b$, $V=U^{ar-1}0^r$ have sums $-1,+1$. Their periodic
repetitions agree on $(ar-1)P+P-b$ initial digits. For every $n≥2$
the [stream](PrimeWordSlopePeak.lean) $VVU^nV^∞$ has return sums
$+1,1-n$ at starts $0,Q,2Q+nP$. The same starts use at most $k+t$
words whenever $t=b+r-1$, $1≤k≤mbr-t$. For $a=1$ and $t≥1$ take
$b=⌊t/2⌋+1$, $r=⌊(t+1)/2⌋$, $P=mb-1$. Complementation exchanges the
two signs. At $m=k+1$ the [unit-excess witness](PrimeWordSlopeControlTargets.lean)
returns to $0^k$ with scores $+1,-k$ and exactly $k+1$ distinct words.

Run `bash research/check-prime-word-slope.sh` at `0438fe6` on prepared
Lean 4.33.0 (`d8b18978`), Mathlib `db584cd6`. The author checked all 26 strict builds and serial
stock replays in order, with 25 distinct standard-three axiom reports.
The eight balanced modules match `7e5697b` and both imported extremal
modules match `41a8b9e`. Independent replay is pending.
The weaker square bound at `92f537e` passed 15 strict builds and stock replays.

**Next Lean target, unproved.** [Compare numerators at denominator seven](PrimeWordSlopeSeventhsTargets.lean)
at length 25. The reciprocal threshold gives 28 words for $1/7$. For
$2/7$ the construction $b=3,r=2,P=10$ gives at most 29. With at most
28 words the length-24 count would have to be 27 by strict growth and
the integer inequality. The single branch would require $P+Q=28$,
24 common digits, and period sums $+1,-1$. For each candidate $P$,
identify positions $i\bmod P$ and $i\bmod Q$ for $0≤i<24$. The
following finite calculation awaits kernel certificates and the formal
reduction from equality. A component contributes either its entire
pair of sizes to the two one-counts or zero.

| $P$ | Component sizes (left, right) | Required ones |
|---:|---|---|
| 4 | four $(1,6)$ | $(1,7)$ |
| 11 | three $(2,3)$ and one $(5,8)$ | $(3,5)$ |
| 18 | two $(2,1)$ and two $(7,4)$ | $(5,3)$ |
| 25 | one $(1,0)$ and three $(8,1)$ | $(7,1)$ |

#### Application to prime words

The [actual prime statements](PrimeWordVisitTargets.lean#L54-L80)
at `7e5697b` give the following eventual bounds, with $T=\exp(c\sqrt{\log n})$.

* For some $c>0$ and every fixed real $A≥0$, at all $1≤k≤(\log n)^A$
  every list of at most $k+t$ words misses at least $T$ complete starts
  if $t^2+1<2k$.
* For some $c>0$, simultaneously at all $k≥1$ with $2^k≤n/T^2$, at least
  $k+⌈\sqrt{2k-1}⌉$ different words occur at least $T$ times **each**,
  counting overlapping copies wholly in $[n,2n)$. This also gives one
  $c>0$ for every fixed $0<γ<1$ through $k≤γ\log_2 n$.

For example $t=3$ is excluded from $k=6$ onward, giving ten frequent
words at length six. The count does not establish positive limiting
frequency, normality or transcendence. The [assembly](external/PrimeWordGain.lean#L18-L28)
passed fresh author elaboration and stock replay on Lean 4.33.0
(`d8b18978`) for all 39 modules, with 64 standard-only axiom reports
and no diagnostics. Both 280-path checks, all three snapshot guard
checks and all 41 input hashes matched. The strengthened inequality
passed 30,416 finite controls for periods up to eight. Independent
fresh builds and stock replay on the same pin confirmed all 39 modules,
64 reports, both path checks, all three guards and the 41-file hashes.
The 20 inputs from `d0fab84` were unchanged. Independent checks covered
the same 30,416 periodic cases, 125,736 corner and clipping cases and
1,000 ceiling cases.

Run `b=.lake/moments63/lag433; bash research/check-prime-word-gain.sh "$b/even-00d99e5" "$b/switch-b233efc"`.
The [weaker bound](external/PrimeWordGain.lean#L10-L16) uses $k≤2t^2+t$
and gives at least $k+\sqrt{k/3}$ frequent words. At `0244ef0` all 39 modules, including the 19 from the six-triple
proof, passed fresh elaboration and author stock replay on 4.33.0
(`d8b18978`). All 53 reports had only standard axioms, without diagnostics.
The 280 external import paths matched in both checks, the two snapshot
guards passed before and after replay and all 41 input files matched the
pin. Independent fresh elaboration and stock replay confirmed all 39
modules, 53 reports, both 280-path comparisons, and all guard checks.
The same 41 files matched before and after independent replay. Checks
on 30,416 opposing periodic word pairs with common prefix lengths
(periods up to eight) and the clipped shell example passed independently.

### Directed unequal pairs

At `b233efc` the [shell and prefix proofs](external/PrimeSwitch.lean)
passed direct Lean 4.33 checks. In each setting there is one $c>0$ such
that for each fixed real $A≥0$, eventually in $n$, for every integer
$1≤d≤(\log n)^A$, each of 01 and 10 occurs at least $\exp(c\sqrt{\log n})$
times at rank gap $d$. [Both endpoints](PrimeSwitchTargets.lean) lie in
$[n,2n)$ or $[0,n)$. For $n=4$ the shell 0011 gives counts $(1,0)$ at
gap one and $(2,0)$ at gap two. The bound is eventual.
[Binary changes](external/PrimeSwitchDigits.lean) satisfy the same type of
bound within the first $n$ digits of $ρ$ and in $[n,2n)$ after subtracting
any $u/2^t$, with $u∈ℤ$ and $0≤t≤n$.

Let $P(i)$ be the sum of the first $i$ prime signs, $E=\max_{i≤3n}|P(i)|$
and $U_i=(P(i+d)-P(i))/d$. The [moving average](PrimeSwitchAverage.lean)
gives a [discrepancy budget](PrimeTemplateTargets.lean) with mean zero
and costs $|U_i|$. The [sign of the average](PrimeSwitchVariation.lean)
can change only at unequal pairs. For either directed count $M$ in
the shell, [telescoping](PrimeSwitchDirected.lean) gives
$\sum_{n≤i<2n}|U_i|≤2E(1+2M+3d)$ when $1≤d≤n$.
The [budget lower bound](PrimeTemplateBudget.lean) at $ε=1$ gives
$\gg n/d^2$. The [strict prime cutoff](external/StammerDiscrepancy.lean#L150)
uses [Siegel–Walfisz, lines 178–182](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos696/SiegelWalfisz.lean#L178-L182)
at modulus four and residues one and three to bound
$E≪n\exp(-c'\sqrt{\log n})$. The [scale comparison](PrimeSwitchScale.lean)
absorbs the logarithmic loss.

At $d=1$ a stronger $X^{14/15-ε}$ lower bound through prime height
$X$ follows [on paper](transcendence.md#how-many-mixed-words-can-be-proved-to-occur)
from [Koukoulopoulos, Theorem 1.3, p. 3](https://arxiv.org/pdf/1405.6592#page=3).
The formal proof here uses no almost-all short-interval theorem.
Positive lower density for 01 and 10 and their limiting frequencies remain open.

Run `bash research/check-prime-switch.sh .lake/moments63/lag433/even-00d99e5`.
Author session `36984` exited 0 on Lean 4.33.0 `d8b18978`. All 30 inputs
matched before and after. The 26 fresh modules (three local PNT, four
upstream Erdős 696 and 19 research) passed individual stock replay, with
17 distinct standard-only axiom reports and no warnings. The checks
covered 280 compiled import paths including Wiener and the 272
BoundedGaps paths, with both `00d99e5` snapshot guards. The author log
SHA-256 is `50e18b7b5f19f522a5d51b7e03407a2f97bd9b57695e182ace830cccd9c49940`.
Exact controls checked 363,792 arbitrary binary cases, 4,060 prime cases,
40,194 dyadic shifts and 3,703,542 subintervals.

Independent session `30076` exited 0 at `b233efc` on Lean 4.33.0
`d8b18978`. All 30 source inputs matched before and after. All 26 fresh
modules (22 strict and four upstream with their defaults) passed stock
replay with 17 standard-only reports and no warnings. The reviewer
verified both base guards and 280 compiled paths, reproduced the finite
controls and matched every retained module byte for byte. The log SHA-256
is `e737bb3189dcc7c46f3847083f24a22297e1dd0a0d1cd7695168bd48ae765485`.

**[Rational affine images](PrimeSwitchAffineTargets.lean).** At `75a8f5f`
the [shell and prefix endpoints](external/PrimeSwitchAffine.lean) passed
direct Lean 4.33 checks. In each setting a single $κ>0$ works for
all fixed $p,r∈ℤ$, $q,m∈ℕ$ with $p≠0$ and $q,m>0$, and every fixed
real $A≥0$. For $y=(p/q)ρ+r/m$, eventually each of 01 and 10 occurs
at least $\exp(κ\sqrt{\log n})$ times at every rank gap $1≤h≤(\log n)^A$,
both endpoints in $[n,2n)$ or [both in the prefix](PrimeSwitchAffinePrefixTargets.lean)
$[0,n)$. Fractional bits use integer floors, also for negative $y$.

Write $p=±2^s B$, $m=2^t D$ with $B,D$ odd. Take $K=BDφ(BD)$,
$P=Kh$. The [geometric quotient](PrimeSwitchAffineOrbit.lean)
$(2^P-1)/(2^h-1)$ is divisible by $BD$, giving
$M(2^h-1)y=2^s(2^P-1)ρ+u/2^t$ with integral $M,u$ and $0<|M|≤q2^P$.
The [uniform relation theorem](PrimeSwitchAffineScale.lean) allows the
data to vary subject to that relation, $M≠0$, $P,h≥1$, $t≤n$,
$2^{P+1}|M|<2^L$ and $s+h+L≤(\log n)^A$.
[Floor separation](PrimeSwitchAffineFloor.lean) and
[integer doubling](PrimeSwitchAffineBuffer.lean) show that $L$ consecutive
agreements at gap $h$ beginning at $i≥t$ force one agreement of the
original bits at $i+s$ and $i+s+P$. Either directed shell count $C_a$
for $y$ therefore [bounds the original 01 count](PrimeSwitchAffineCharge.lean)
at gap $P$ by $s+L+h+L(2C_a+h)$. For fixed coefficients take
[$L=2P+q+1$](PrimeSwitchAffineTransfer.lean) and apply the relation
theorem with exponent $A+1$.

Exact checks covered 3,768 floor comparisons, 1,008 divisibility cases
and 5,040 rational comparisons. Both endpoints of a 960-bit enclosure
of $ρ$ gave identical floors for 184,320 transformed bits. Of 25,920
directed tests, 2,856 forced a positive count by the finite bound.
At $y=-3ρ/2+4/5$ the gap-one counts for 01 and 10 are both 59 in
$[256,512)$ and both 126 in $[0,512)$.

Author session `54244` exited 0 on Lean 4.33.0 `d8b18978`. All 11 input
hashes and bytes matched `75a8f5f`. The ten fresh modules passed individual
stock replay with 11 distinct standard-only reports and no warnings. The
checker compared 280 compiled import paths and checked the `00d99e5` and
`b233efc` snapshots before and after. The log SHA-256 is
`6a37fc58f47043c27a6c6debb300cfa16ad397918327d8dfbafa154e7a5ccc03`.
Independent session `66451` exited 0 at `75a8f5f` on Lean 4.33.0
`d8b18978`. All 11 inputs matched. All ten strict elaborations and stock
replays passed with 11 standard-only reports and no warnings. The 280
compiled import paths and both snapshot guards passed before cleanup.
Independent controls tested 102,330 bits, 18,216 floor separations, 1,620
orbits and 19,440 charges, including 1,296 positive consequences. The
379-bit prefix of $-ρ$ gave gap-one counts $(117,116)$. The log SHA-256
is `446d2398470f2914660b674da170e8612a2d87d7428027d508e580f64dd26267`.
Run
`bash research/check-prime-switch-affine.sh .lake/moments63/lag433/even-00d99e5 .lake/moments63/lag433/switch-b233efc`.

**Positive lower density for common digit means.** At `66be741` the
[unconditional endpoints](external/PrimeSwitchUniform.lean) passed direct
Lean 4.33 checks. In each of the following cases, for fixed parameters
there exists $c>0$ such that eventually 01 and 10 each occur at least
$cn$ times at the indicated gap, both in $[n,2n)$ and in $[0,n)$.
The [constant](PrimeSwitchUniformConcrete.lean) may depend on the fixed
parameters. No positive density at $ρ$ itself or limiting frequency follows.

* At gap one take $7ρ-1/7$ or $3ρ-1/3$.
* For every fixed integer $H≥2$ and every positive integer $h∣H$, take
  $ρ-1/(2^H-1)^2$ at gap $h$.

For the [uniform shell bound](PrimeSwitchUniformTargets.lean) take
positive integers $P,M,D,h,B$ with $h≤P$, $B≤2^P$, $MD∣2^P-1$,
and $u∈ℤ$ with $D∤u$. Suppose $B(2^h-1)y=M(ρ-u/(MD))$.
Require that all $(2^iu+jD)/(MD)$ for $i≥0$, $j∈ℤ$ have the same
number $W$ of ones in the first $P$ fractional bits.
For every $ε>0$ one $c_ε>0$ works for every fixed real $A≥0$.
Eventually in $n$, uniformly for $P≤(\log n)^A$, each directed count
at gap $h$ for $y$ is at least $c_ε n/P^{2+ε}$.
[Three periods of agreement](PrimeSwitchUniformBlock.lean) force a
$P$-bit template block. For either count $C$ the
[discrepancy budget](PrimeSwitchUniformBudget.lean) about sign mean
$1-2W/P$ costs at most $12P(C+P+1)$. If $2W≠P$, the
[prime progression estimate](PrimeSwitchUniformBias.lean) alone gives
the stronger $cn/P^2$ with absolute $c>0$.

In particular, for $λ=2^H-1$ take $P=Hλ$, $y=p(ρ-1/λ^2)$ and positive
integers $p,h$ with $p(2^h-1)∣λ$. The numerators lie in a
[single doubling orbit](PrimeSwitchUniformOrbit.lean) since
$2^{Hj}≡1+jλ\pmod{λ^2}$ for $j≥0$. At $H=3$, $p=7$, $h=1$, the
[checked weight](PrimeSwitchUniformBiasTargets.lean) is 10 in 21 places,
so the sign mean is $1/21$. At denominator nine the
[complementary halves](PrimeSwitchUniformNegation.lean) give mean zero.
Exact finite checks covered 21,720 forced blocks and 4,596 directed charges.
For $7ρ-1/7$ the counts in $[256,512)$ are both 57, and those in $[0,511)$
are both 121 using a 960-bit enclosure of $ρ$.

Author session `32132` at `66be741` exited 0 on Lean 4.33.0 `d8b18978`.
All 18 inputs matched. The 17 fresh strict elaborations and individual
stock replays passed with 26 distinct standard-only reports and no warnings.
The checker verified 280 compiled import paths. Both snapshot guards
passed before and after the run. The log SHA-256 is
`3adb5eb8774d8a49ac878da987e62d5d46f34056c42655f30b1efb0ae090e7da`.
Independent session `15515` exited 0 at `66be741` on Lean 4.33.0
`d8b18978`. All 18 inputs matched before and after. All 17 strict
elaborations and individual stock replays passed with 26 standard-only
reports and no warnings. The reviewer checked 280 compiled paths, both
snapshot guards before and after, the fixed cases and uniform directions.
The replay, author controls and independent controls have SHA-256 digests
`51f03c66bef24a7cea5bc4f828fd123887487b99bfb680a51bb5c30bc1c14aec`,
`d9d73aee168bfbdefb9e25822ba9dcd12718ebce27d45e67a9653a4c10509933`
and `e89d878f2efcddb6213042dcde6733208497ac31f7bb1055c1f675345e63045f`.
Run
`bash research/check-prime-switch-uniform.sh .lake/moments63/lag433/even-00d99e5 .lake/moments63/lag433/switch-b233efc`.

**Exact excess and growing periods.** At `60b616b` direct Lean 4.33
checks passed. With the same [common-weight hypotheses](PrimeSwitchUniformTargets.lean)
as above and $S=|P-2W|$, the [prime discrepancy estimate](PrimeMersenneRange.lean)
gives some $κ>0$ such that eventually, uniformly for $P≤\exp(κ\sqrt{\log n})$,
each directed count is at least $Sn/(24P^2)$ in $[n,2n)$ and
$Sn/(72P^2)$ in $[0,n)$. The [proof](PrimeMersenneExcess.lean) keeps
the full signed imbalance. These bounds alone are zero when $2W=P$.

Take $H≥2$, $q=2^H-1$, $P=Hq$ and $y=p(ρ-1/q^2)$ with positive
integers $p,h$ and $p(2^h-1)∣q$. At $1/q^2$ the [first $H-1$ columns](PrimeMersenneColumn.lean)
each have $(q-1)/2$ ones, and the [last column](PrimeMersenneThreshold.lean)
has $(q+1)/2$. Thus [$P-2W=H-2$](PrimeMersenneWeight.lean).
For $H≥3$ this yields the [growing-period bounds](PrimeMersenneSwitch.lean)
with $S=H-2$. At $H=2$ the six-bit period has three ones. The previous
common-weight theorem covers this balanced case. Combining them gives
absolute $c,κ'>0$ such that eventually, simultaneously for every
$2≤H≤κ'\sqrt{\log n}$, [each directed count in both intervals](PrimeMersenneHeightTargets.lean)
is at least $cHn/P^2=cn/(Hq^2)$.

Exact controls checked 15 weights, 65 columns and 288 directed counts.
With $n=2^{20}$, the first $2n+100$ odd primes give an enclosure of
$ρ$ whose endpoints agree on the first $2n$ fractional bits after each
tested transform. For $7ρ-1/7$ at lag one both shell counts are 263,108
and both counts in $[0,2n)$ are 525,701. The maximum absolute prime-sign
sum through $2n$ is 574. It gives $2P⋅574+28P^3≤n/2$ at $P=21$,
so the [finite estimate](PrimeMersenneDiscrepancy.lean) already forces
each shell count to be at least 100.

Author session `20618` at `60b616b` exited 0 on Lean 4.33.0 `d8b18978`.
All 29 inputs matched. The 28 fresh strict elaborations and individual
stock replays passed with 38 distinct standard-only reports and no warnings.
All 280 compiled import paths matched. Both snapshot guards passed before
and after the run. The log SHA-256 is
`dabaede61cb72c103759155c44f8ce785db65c37f2d598311442eb6dc26b38e5`.
Independent session `90735` exited 0 at `60b616b` on Lean 4.33.0
`d8b18978`. All 29 inputs matched the pin and manifest before and after.
The 28 fresh strict elaborations and individual stock replays passed with
38 standard-only reports and no diagnostics. All 280 compiled paths matched.
Both snapshot guards passed before and after replay. The reviewer confirmed
the balanced case and the moving ranges. Independent controls
covered 119 columns and 18,874,368 certified bits, reproducing both
263,108 shell counts and giving $(525700,525701)$ in $[0,2n-1)$.
The replay, author controls and independent controls have SHA-256 digests
`4149e5c780b4a80e91e13c9038823bd755ef286d50fb8671e8004abcdb309bcb`,
`151a5b73b72f8bfa8a9036e47277667403ada4fb812a69cd5cdc49089ea13a5b`
and `77e3dba86c9206650768f4f18788b999d9ce2ba055b6484e32095fd39f81b297`.
Run
`bash research/check-prime-mersenne.sh .lake/moments63/lag433/even-00d99e5 .lake/moments63/lag433/switch-b233efc`.

**Next Lean target, open.** For $R∣q$, $R>0$, $q∤u$ and
$\gcd(R,|u|)=1$, test whether the first $HR$ bits of $u/(qR)$ have
the same signed excess as the first $H$ bits of $u/q$. In each column
the $R$ lifts should be equally spaced. Exact checks passed for 20,832
signed cases with $2≤H≤10$. For $p(2^h-1)∣R$ also test the common-weight
hypothesis and moving switch bounds for $p(ρ-u/(qR))$.

### Averaged short prime races and a single numerical test

[Binary normality is equivalent](AveragedRace.lean) to a one-sided
bound on the mean squared lead of two translated copies of each finite
nonempty product of prime signs. The [precise test](AveragedRaceTargets.lean)
uses arbitrarily large fixed logarithmic width multiples. Send the
sample size to infinity before the number of shifts. All ordered
shift pairs count, including equal shifts. The
[prime-triple bound on large index lags](AveragedRaceTail.lean)
supplies the unmarked tail unconditionally. With geometric damping
in index lag, [two fixed lower bounds or one cancellation limit](DampedRace.lean)
also characterize normality. The estimates on the marked signs remain
open. [Proof and finite checks](averaged-race.md) ·
[Lean 4.36 reproduction](check-duplicate-race.sh).
For any fixed cap on the number of marked offsets, an
[artificial sequence of odd integers](averaged-race.md#why-boundedly-many-marked-positions-do-not-suffice)
passes those tests without normality. Every term differs from the
corresponding odd prime by at most two.

Independent stock replay at `20330d6` passed for 14 race modules
after 71 fresh elaborations on Lean 4.36. The accompanying test
checked 240 finite cases.

The [single-limit theorem](PrimeXor.lean) combines the tests into
[one weighted collision score](prime-xor.md) of binary differences
using all pairs of the first $N$ odd primes and $L=⌊\log_2 N⌋+1$ shifts.
The [definition of the score and the exact equivalence](PrimeXorTargets.lean)
use the original odd-prime digits with no auxiliary hypothesis. The
[finite sign expansion](PrimeXorExpansion.lean),
[weighted rank estimate](PrimeXorRank.lean),
[growing shift averages](PrimeXorMoving.lean) and
[two truncations](PrimeXorForward.lean) give one direction.
The converse uses lag one. Author and independent Lean 4.36 checks at `5e0a7a4`
passed 72 fresh elaborations and stock replay of the eight prime XOR
modules. All 64 axiom reports used only the standard three. Showing the limit is zero
for the actual primes remains open.

At $N=16384$ the score is between 0.06219837 and 0.06219886.
The expectation for independent fair bits at the same prime positions
is between 0.05683912 and 0.05683961. The
[numerical check](check-prime-xor.py) includes exact small samples
and periodic controls. These intervals do not imply convergence.
The exact two-sign terms alone are $O(1/L)$ by a
[paper proof and finite check](prime-xor-orders.md#exact-two-sign-terms).
The [reciprocal kernel](ReciprocalXorTargets.lean) gives a score of at
least $1/4224$ at length one alone for $N≥2^{15}$ under the prime
guard. The [row proof](ReciprocalXor.lean) at `df71902` passed
author and independent stock replay on Lean 4.36 with the three
standard axioms. Run `bash research/check-reciprocal-xor.sh`.

For every positive nonincreasing physical weight finite at zero and
integrable on $(0,∞)$, [kernel transfer](PrimeXorKernel.lean) proves
the same vanishing criterion as the exponential score for each fixed
set $S$ and stream separately. The [definitions](PrimeXorKernelTargets.lean)
use the actual odd primes and the unrounded distance in units of the
bit length of $N$. At `4db15b4`, `kernelTransferLaw_proof` and
`kernelOrderLaw_proof` passed direct Lean 4.36 checks with only the
three standard axioms. At `fcee0d5` author and independent runs each passed
95 fresh elaborations, six stock replays and 83 standard-only axiom queries.
The two updated dependencies are `PrimeTripleSupport` and `PrimeTripleLoss`.
The six kernel sources matched `4db15b4`.
Run `bash research/check-prime-xor-kernel.sh`.
For a [nonintegrable weight](PrimeXorDivergenceTargets.lean) with the
same positivity and monotonicity, `divergenceLaw_proof` at `8c23d61`
constructs a normal stream with score at least one infinitely often
whenever $S$ contains some $4q>0$. Sparse [constant blocks](PrimeXorSparseBlocks.lean)
preserve normality and [force the score](PrimeXorDivergence.lean).
If $S$ contains no positive multiple of four, the [parity comparison](PrimeXorNoFourTargets.lean)
supplies a normal stream and a nonnormal stream whose scores differ
by $o(1)$, including when $0∈S$. The [row decomposition](PrimeXorLocalRows.lean)
at `d5b7856` cancels all shared diagonal terms. The [grid lemma](PrimeXorGrid.lean)
at `68f8bd5` uses zero cross-moments at index separation greater than $8L$.
The [joint theorem](PrimeXorJoint.lean) at `c84a94b` proves `jointLaw_proof`.
For each fixed weight and filter the test works on every binary stream
exactly when the weight is integrable and $S$ contains a positive multiple
of each positive integer. This leaves [actual prime cancellation](prime-xor.md)
open. All 15 additions passed direct Lean 4.36 checks with only standard
axioms. Author stock replay passed the ten through `68f8bd5` and the
five through `c84a94b`. Independent verification passed all 15 fresh
elaborations, 15 stock replays and 18 axiom queries. Across both parts
the reviewer matched all 110 modules and 76 tracked inputs to `c84a94b`
and their review pins, with Mathlib `fc4f59e` and the joint verifier's
module order. All 21 stock replays passed and all 101 axiom reports
listed exactly `propext`, `Classical.choice` and `Quot.sound`.
Run `bash research/check-prime-xor-joint.sh` on Lean 4.36. [Proof outline](prime-xor-weights.md#choosing-the-weight-and-the-retained-sign-orders-together)

With the original exponential weight, the
[precise order filter](PrimeXorOrderTargets.lean) uses the number
of distinct surviving signs after canceling repetitions.
The [Lean classification](PrimeXorParity.lean) at `94af6af` proves
`orderLaw_proof`. For a **fixed** set $S$ of retained sizes,
normality is equivalent to convergence of the filtered score to zero
for **every** binary stream at the actual odd-prime positions iff
$S$ contains a positive multiple of each positive integer.
[Source existence](PrimeXorBlockSource.lean) and a cyclic parity
code give the counterexample. The [examples](PrimeXorOrderExamples.lean)
at `aae9947` cover factorial orders for $ρ$, deletion of any fixed
bounded orders and failure of powers of two. Author and independent
stock replay on Lean 4.36 passed 88 fresh elaborations and 18 kernel checks.
All 79 axiom reports show only the three standard axioms. The independent
check matched all 162 inputs to that pin before and after replay.
Run `bash research/check-prime-xor-orders.sh` or
`bash research/check-sparse-walsh.sh` for the
[sparse sign tests](SparseWalsh.lean) alone (author stock at `6707e43`).

On the prepared Lean 4.36 checkout run
`bash research/check-duplicate-race.sh` for the iterated limits,
`bash research/check-prime-xor.sh` for the isolated score statement,
and `bash research/check-prime-xor-proof.sh` for the single-limit proof.
The numerical tests are `python3 -I -B research/check-prime-xor.py`
and `python3 -I -B research/check-prime-xor-pairs.py`.

**Check levels**

* **A**: one of the 13 declarations in `research/AuditInherited.lean`. At commit `ed87f4e`,
  the declarations were built locally with Lean 4.34.1 and again after the port to 4.36.0. Both runs of `#print axioms` reported exactly `propext`,
  `Classical.choice` and `Quot.sound`.
* **L**: an additional inherited declaration audited on Lean 4.36 by the same failure-on-unexpected-axioms check used for the extensions. The declarations in §§1–2 with this label have only the three standard axioms. [Inherited declaration checks](AuditExtensions.lean)
* **S**: the statement was compared with the primary source linked in the row.
* **C**: a classical theorem, cited from the inherited notes; the primary source was not
  compared.
* **E**: an elementary deduction written out in the notes.
* **N**: a numerical result from `scripts/`, as reported in `research/transcendence-evidence.md`.
* **H**: holds under a stated hypothesis that is not proved or not sourced here.

Notation: `b_k = [p_k ≡ 3 (mod 4)]` (the digits of `ρ`). `S(n)` is the index-scale character sum
and `S*(x) = Σ_{p≤x} χ(p)`.

## Provenance of the sequence

Joseph Biberstine recorded the second binary bit of successive primes in 2004. Removing the term for 2 gives exactly the digits of ρ. Eric Vergo recorded the successive integers formed by concatenating the odd-prime bits in 2023. The repository credits Tom Rokicki with observing the convergence of their normalization. Shiu’s 2000 theorem already implies irrationality because both constant words occur with unbounded lengths. Lemke Oliver and Soundararajan studied the frequencies of words in this same residue stream in 2016. These facts establish prior work on the digits. Priority for studying the specific real value remains undetermined. [Biberstine, A100672](https://oeis.org/A100672) · [Vergo, A362583](https://oeis.org/A362583) · [Shiu](https://doi.org/10.1112/S0024610799007863) · [Lemke Oliver and Soundararajan](https://pmc.ncbi.nlm.nih.gov/articles/PMC4978288/)

The [active research program](PROGRAM.md) specifies the required proofs, experiments and completion checks.

## Results for the research program

Lean indices start at zero. Write A_N for the integer formed by the first N digits, S_N = A_N/2^N, and E_N = 2^N(ρ − S_N). The level **K** indicates a theorem in the pinned 4.36 build. `research/AuditExtensions.lean` checks the axiom dependencies of the headline results and fails on an unexpected axiom. **K with input** means that Lean checks the implication with the stated premise. **K33** marks a closed theorem compiled against the external consecutive-primes proof on its pinned Lean 4.33 environment. Both environments check the branch’s own mathematical definitions. The external audit reports only the same three standard axioms.

| Result | Status | Lean declaration or module |
|---|---|---|
| The last bit of floor(2^(n+1)ρ) is the indicator that odd prime n is 3 mod 4. It determines both the race lead and each adjacent gap mod 4. | K | `Real.nat_floor_two_pow_succ_mul_rokickiConstant_mod_two`, `RokickiConstant.primeRaceLead_eq_sum`, `oddPrime_succ_sub_mod_four` |
| 0 < ρ − S_N < 2^(−N) for every N, including N = 0. E_N equals the binary tail and the fractional part of 2^Nρ. | K | `General/Decoding.lean` |
| For a strict interval (l,u) scaled by 10^m, truncation is certified exactly when floor(l) = ceil(u) − 1. For half-up rounding, shift both endpoints by 1/2. An interior boundary permits both answers. | K | `General/DecimalCertification.lean` |
| The j-th coordinate records bit j of each odd prime. Coordinate 0 equals 1 by its all-ones expansion, coordinate 1 equals ρ. Coordinates up to k−1 recover the residue mod 2^k and the whole prime when it is below 2^k. | K | `General/BitCoordinates.lean` |
| For q ≥ 1, (a,q) = 1 and 0 ≤ a < q the count below x times log(x)/x tends to 1/φ(q). The first N odd-prime digits have average tending to 1/2. | K | `PNT.tendsto_classCount_mul_log_div`, `PNT.tendsto_rokickiDigit_mean` |
| The average of E_N tends to 1/2, the Nth root of ρ − S_N tends to 1/2, and its base-two log divided by N tends to −1. | K | `RokickiConstantPNT/Errors.lean` |
| For the mean of E₀ through Eₙ₋₁, every sample with 1 ≤ n ≤ 2941 lies strictly above 1/2. The sample with n = 2942 lies strictly below. Its last odd prime is 26833. | K on Lean 4.36.0 | [First crossing and prime certificate](FirstMeanCrossing.lean) |
| For each ε > 0, for all sufficiently large N and **every** integer a, the distance from ρ to a/2^N exceeds 2^(−(1+ε)N). The proof uses positive density for both bits and bounds the distances to both endpoints. | K | `PNT.eventually_lt_abs_rokickiConstant_sub_dyadic` |
| If an integer interval of length H after the first unused prime meets both classes modulo four, then every dyadic approximation k/2ⁿ has error at least 2^(−n−H−1). For good interval starts up to X−H, their count is at most H times the number of adjacent changes beginning by X. | K on Lean 4.36. The almost-all exponent 1/15+ε combines this implication with Koukoulopoulos on paper. | [Finite transfers](../RokickiConstant/General/PrimeTransitions.lean) · [Analytic deduction](transcendence.md#how-many-mixed-words-can-be-proved-to-occur) |
| The countable family of odd-prime bit coordinates, including 1 and ρ, is rationally linearly independent. The same holds for the streams formed by products of any finite sets of positive bit positions. At most d−1 positive-index coordinates can lie in a fixed degree-d real number field. | K33 unconditionally. The 4.36 core states its prime-run input explicitly. | [Unconditional coordinate results](external/CoordinateIndependence.lean) |
| The prime series of Erdős problem 251 equals 1 + (1/2)∑ⱼ2ʲρⱼ. Keeping two bits gives 3/2 + ρ. Keeping any fixed k ≥ 2 gives an irrational section, and the sections converge to the full series. | K for reassembly and convergence, K33 for all finite sections. Irrationality of the full series remains open. | [Series and limit](../RokickiConstant/General/ErdosPrimeSeries.lean) · [Finite sections](external/ErdosPrimeSeries.lean) |
| For each odd prime modulus the genuine least positive nonsquare is prime and smaller than the modulus. Its prime rank is characterized by all earlier primes being squares and that prime being a nonsquare. Modulo any odd prime each sign has exactly half the nonzero residues. | K on Lean 4.36. | [Least-nonresidue arithmetic](../RokickiConstant/General/LeastNonresidue.lean) · [Checks against the original targets](LeastNonresidueTargets.lean) |
| Among odd primes with 2 a square, the first nonsquare is 3 modulo 4 with limiting proportion ρ. Its bit j has limiting proportion ρⱼ. Conditioning on the first nonsquare exceeding the Nth odd prime gives the normalized tail E_N for the modulo-four event, with cutoff 2 at N = 0. | K on Lean 4.36 for every fixed j and N. The fixed-rank law and arbitrary-set law are unconditional. | [Prime-density proof](../RokickiConstantPNT/LeastNonresidue.lean) · [Exact targets](LeastNonresidueTargets.lean) |
| Using the entire residue modulo Q_N, the best error among eligible primes is 2⁻ᴺ min(E_N,1−E_N). Every rule eventually exceeds every smaller error bound, and one rule converges to this value. | K on Lean 4.36 for every N ≥ 0. | [Sharp prediction theorem](../RokickiConstantPNT/LeastNonresiduePrediction.lean) · [Modulo 120 and 60](LeastNonresidueMod120.lean) |
| For every positive modulus m, every fixed yes/no rule has a limiting error. Its minimum is e_K, determined by the first missing odd prime if 4 divides m, and by K = 0 otherwise. An explicit rule attains it. | K on Lean 4.36, including the original staged target. | [Arbitrary-modulus proof](../RokickiConstantPNT/ArbitraryModulusPrediction.lean) · [Target](PredictionModulusTargets.lean) |
| For every fixed M ≥ 1 and exact prime prefix of length N, allowing each consecutive gap to increase by zero or M permits every weighted value in [S, S + 2M/2ᴺ] while preserving all residues modulo M. With M = 4 there is an increasing sequence with exactly the digits of ρ and full weighted sum four. | K on Lean 4.36. At N = 0 the initial term may also change. | [General theorem](../RokickiConstant/General/ErdosResidueCountermodel.lean) · [Sum-four witness](PrimeSeriesCertificate.lean) |
| For any diverging allowance h, any prescribed prime prefix and any M ≥ 1, the attainable weighted sums contain a nondegenerate interval even with agreement modulo M everywhere, eventual agreement modulo each fixed modulus, and displacements between 0 and h(n). Some rational translate of every real number is attainable. | K on Lean 4.36. The interval can depend on the prefix, M and h. | [Interval theorem](../RokickiConstant/General/ErdosMultiscaleCountermodel.lean) · [Quantified target and rational translates](ErdosResidueTargets.lean) |
| For every finite depth K and prime prefix, a whole interval strictly above S is attainable with the first K bit sections exactly equal to the prime sections. For each target in the interval, 1 and **all** sections from depth two on are jointly independent over ℚ, and the section error is asymptotic to 2^(k−mₖ) for that sequence's threshold mₖ. | K33 unconditionally, including rational targets. The 4.36 analytic and interval results are unconditioned; the joint-independence conclusion there assumes prime-section independence. | [Full statement](PrescribedSections.lean) · [Unconditional theorem](external/PrescribedSections.lean) · [Bounds and hand example](erdos-series-countermodels.md#prescribing-the-prime-sections-throughout-an-interval) |
| With termwise modulus D, eventual agreement modulo every modulus and upward displacement at most n at index n, the exact supremum of the increase in the full sum is D/(2ᴰ−1), for every D ≥ 1. Every actual increase is strictly smaller. A finite admissible prefix can always be completed by returning to the primes. | K on Lean 4.36. | [Endpoint and finite-prefix theorem](SectionDisplacementTargets.lean) · [Sharpness argument](erdos-series-countermodels.md#how-large-can-the-change-in-the-sum-be) |
| One strictly increasing replacement sequence can preserve the prime residues modulo four everywhere, every fixed modulus eventually and any prescribed prefix, while its sections at every depth k ≥ 2 are irrational and converge to a rational. Any diverging upper allowance on the displacement is permitted. | K33 unconditionally. K on 4.36 for dyadic differences, section convergence and the implication from prime-section irrationality. | [Quantified theorem](external/ReplacementSections.lean) · [Dyadic shift and limit](ErdosResidueTargets.lean) |
| Every integer fraction equal to the full prime series of Erdős problem 251 with positive denominator has denominator at least 4,817,608,739,903. The interval from the first 101 primes admits a fraction with exactly that denominator. | K on Lean 4.36. The certificate checks the actual series and the entire tail. | [Prime sum, tail and denominator certificate](PrimeSeriesCertificate.lean) |
| The Erdős series S is irrational exactly when its weighted gap tails take infinitely many fractional parts. Approaching any integer arbitrarily closely from either fixed side suffices. | K for the equivalence and the implications. Existence of such an approach for the actual primes is open. | [Tail identities and criteria](../RokickiConstant/General/ErdosTailOrbit.lean) |
| For j ≥ 1 the initial bits of ρⱼ recover π(2ʲ) exactly. The coordinates decrease strictly to zero. Their leading scale is 2^(1−π(2ʲ)), and the remainder in the prime series satisfies S−Sₖ ∼ 2^(k−π(2ᵏ)). | K on Lean 4.36. The prime number theorem discharges the growth assumption. | [Exact coordinate bounds](../RokickiConstant/General/CoordinateSize.lean) · [Unconditional limits](../RokickiConstantPNT/CoordinateSize.lean) |
| For q dividing 2ᵐ−1 with m odd, the nearest error on the grid of denominator q·2ᴺ has Nth root tending to 1/2. For every ε > 0, the lower bound 2^(−(1+ε)N) holds eventually for every integer numerator. | K | [Odd-period approximation of ρ](../RokickiConstantPNT/OddPeriodApproximation.lean) |
| For every fixed q ≥ 1 and integer base b ≥ 2, the upper limit of the Nth root of the nearest error on denominators q·bᴺ is 1/b for every irrational real, including ρ. In base two the full limit follows if the waiting time to a fixed word of L zeros followed by one is o(N), with 2q ≤ 2ᴸ. | K for the upper limit and the conditional full limit. | [Grid approximation](../RokickiConstant/General/GridApproximation.lean) |
| Normality in base two, uniform distribution of E_N and equidistribution of all words of consecutive prime residues mod 4 are equivalent. | K (equivalences). All three properties remain open. | `Real.isUniformlyDistributedModOne_binaryTail_rokickiDigit_iff_isNormal`, `Real.isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed` |
| The words 01, 10 and 11 occur infinitely often. Both 010 and 101 have explicit finite witnesses. For every L at least L+1 distinct words of length L occur. | K | `General/PrimeWords.lean`, `General/Dilation.lean`, `General/BlockComplexity.lean` |
| For every L ≥ 1 the number p(L) of distinct prime-digit words increases by at least two at the next length. The integer p(L) − 2L tends to +∞. | K33 unconditionally. The Lean 4.36 proof takes the prime-run hypothesis modulo four. | [Word-count proof](../RokickiConstant/General/FactorComplexity.lean) · [Closed statements](external/BlockComplexity.lean) |
| E_N has lower limit zero and upper limit one. Arbitrarily long monochromatic words occur with a change at either end, arbitrarily far out. | K33 for both extrema. The 4.36 core proves the run-boundary implication from `ShiuHypothesis 4`. | `ShiuHypothesis.rokickiTail_extrema`, `ShiuHypothesis.rokicki_run_boundaries` |
| Bounded, nonnegative integral weights with arbitrarily long zero runs and recurrent positive terms give an irrational base-b sum. Weights may exceed the base. | K | `irrational_tsum_div_pow_of_zero_runs` |
| For rational weights on the units modulo q and b ≥ 2, the constant is rational iff all weights agree. Every relation with the constant 1 is a multiple of the sum of all class indicators = 1/(b−1). | K33 for every q ≥ 3. The 4.36 core checks the implication from `ShiuHypothesis q`. The two-unit case for q ≥ 3, in particular q = 4, is also unconditional in 4.36. | `General/WeightedResidues.lean`. The coprime-prime enumeration starts at its least element and eventually agrees with the all-prime enumeration with a fixed index shift. `Real.unitClassConstant_four_three_two` gives the original ρ. |
| For a character of any order, a rational encoding gives a rational sum iff it is constant on the image of the units. For the quartic character mod 5 taking 2 to i, the three numbers 1, Re Z and Im Z are linearly independent over ℚ. | K33 for both theorems. The 4.36 core separately proves both implications from the prime-run input, the character order, and its normalization. | `ShiuHypothesis.character_encoding_rational_iff`, `General/Quartic.lean` |
| In any integer relation A+Bρ = C·F(2⁻ᵏ) with B and C nonzero and k ≥ 2, the odd part of abs(C) is at least 2ᵏ−1. In particular the sparse-base value cannot be a dyadic affine expression in ρ. | K33 unconditionally; the 4.36 theorem takes the two run inputs. The modular test and the requirement that k divide every period of doubling modulo the odd coefficient also hold unconditionally on 4.33. For even k an odd prime-power part requires k = 2 and prime three. K33 also excludes a positive power of two as B for all positive sparse coefficients and a negative power of two when 2ᵏ−1 divides their odd part. The signed-dyadic theorem, the rational-tail congruence for recurring periodic boundaries, and the word-complexity implication have separate Lean proofs. Arbitrary rational slopes remain open. [Finite-period argument](cross-base-irrationality.md) | [Value relations and examples](cross-base-relations.md) · [Kernel-checked bound](external/CrossBaseRelations.lean) |
| Every k ≥ 2, integer v and positive integer m give irrational values ρ ± m·2ᵛ F(2⁻ᵏ). The mixed example k=3, v=−5, m=12 gives the reduced coefficient 3/8 at F(1/8). | K33 unconditionally. K for the binary-word theorem with arbitrarily long zero runs and a positive limiting digit mean. Independent builds and stock kernel replays checked both pins and the exact signed examples 5/8 at F(1/4), 11/2 at F(1/32), and 3/8 at F(1/8). | [General theorem](CrossBaseSignedDyadic.lean) · [Unconditional prime adapter](external/CrossBaseIrrationality.lean) |
| For every k ≥ 2 and every integer v, both ρ + 2ᵛF(2⁻ᵏ) and ρ − 2ᵛF(2⁻ᵏ) are irrational for the original primes. The same digit-reading theorem holds for every binary word with arbitrarily long runs of each digit. | K33 unconditionally. The 4.36 proof takes both prime-run inputs. Independent fresh builds and kernel replays of the two pinned versions report only the standard three axioms. | [All power-of-two slopes](CrossBasePowerSlopes.lean) · [Shifts and padding](CrossBaseShiftedSlopes.lean) · [Original-prime theorem](external/CrossBaseIrrationality.lean) |
| For every k ≥ 2, both ρ ± (2ᵏ−1)F(2⁻ᵏ) are irrational, including ρ ± 3F(1/4). | K33 unconditionally. The 4.36 version uses both prime-run hypotheses. Independent stock kernel replays checked both pins. | [Full-width theorem](CrossBaseFullWidth.lean) · [Original primes](external/CrossBaseIrrationality.lean) |
| For every k ≥ 2 and positive odd integer m, both ρ ± m F(2⁻ᵏ) are irrational, including ρ ± 5F(1/4). | K33 unconditionally. The generic 4.36 theorem uses arbitrarily long zero runs and a positive limiting digit mean. Independent stock replays checked both pins. | [Odd coefficients](CrossBaseOddSlopes.lean) · [Original primes](external/CrossBaseIrrationality.lean) |
| For any zero-one stream, A+BX=CY with B ≠ 0 and Y its base-2ᵏ reading (k ≥ 2) forces polynomial full word complexity and non-normality. At 3X−Y=43/30 in base four the explicit bound is P(L) ≤ 708964 L¹⁹ for L ≥ 1. | K for the general criterion and bound; positive digit density is a separate question. | [Generic relation and factor count](BinaryWordRelationComplexity.lean) |
| For arbitrary binary streams d, 3X−Y realizes every value in [0,8/3]. The alternating stream dⱼ=j mod 2 is the unique representation of 14/15 in this expression. The representation of 43/30 is unique and not eventually periodic. | K for the interval and exact alternating representation. These are statements about arbitrary streams and do not identify the prime stream with them. | [Subsum and alternating case](CrossBaseSubsum.lean) · [Unique aperiodic case](CrossBaseSubsumExample.lean) |
| For $s=±1$, $3ρ-sF(1/4)$ is rational iff the correction $d_i-sH_i$ computed from $d_i$ and the five digits starting at $2i$ eventually agrees with a periodic binary word. For any representation $A/(2^tQ)$ with $Q$ odd, a zero-based start $j$ of 0010010 or 1101101 forces $j<t$. Arbitrarily late starts in their union would prove both irrationalities. | Author stock replays on Lean 4.36 at 9f6c780 and 433224e, and on 4.33 at 0dbe977 for primes. Standard axioms. Forward uses arbitrary long runs of both digits, supplied by Shiu in the prime application. Converse needs no runs. Recurrence remains open. Independent stock replay passed for both pins. Run `bash research/check-cross-base-half.sh --local`. | [Test](CrossBaseLocalTargets.lean) · [Forward](CrossBaseLocalGrid.lean) · [Converse](CrossBaseLocalConverse.lean) · [Word](CrossBaseLocalWord.lean) · [Prime application](external/CrossBaseLocal.lean) · [Details](cross-base-irrationality.md#an-exact-local-criterion-for-rationality) |
| Either relation excludes 0010010, 1101101, 1000010 and 0111101 beginning at any $j≥t$. For $2i≥t$ with $d_{2i}≠d_{2i+2}$ the difference requires $d_i=d_{2i+1}$ and the sum requires inequality. Recurring violations suffice for irrationality. | Author stock replays on 4.36 at d334586 and 4.33 at fa17b6c, standard axioms. Every six-bit block has a cyclic extension obeying $-1≤H_i≤1$ at all aligned indices, author stock replay on 4.36 at 7f58a22 using propext and Quot.sound. This minimality concerns the absolute bound alone. Independent stock replay passed for both pins. Run `bash research/check-cross-base-half.sh --local`. | [Tests](CrossBaseFourTargets.lean) · [Proof](CrossBaseFour.lean) · [Cyclic examples](CrossBaseFourExample.lean) · [Prime application](external/CrossBaseFour.lean) · [Scope and sources](cross-base-irrationality.md#an-exact-local-criterion-for-rationality) |
| For every odd $Q$ and integer $A$, $3ρ+F(1/4)=A/(2^tQ)$ forces $t≥12283$, while $3ρ-F(1/4)=A/(2^tQ)$ forces $t≥12285$. Reduction is unnecessary. | Author stock replays on Lean 4.36 at c71a0a4 with both run inputs and on 4.33 at ba197dd unconditionally on the prime digits, using the prepared prefix inputs. Standard axioms. Independent stock replay passed for both pins. Run `bash research/check-cross-base-half.sh --local`. | [Target](CrossBaseLocalPrefixTargets.lean) · [Two corrections](CrossBaseLocalPrefix.lean) · [Prime application](external/CrossBaseLocalPrefix.lean) |
| For every t ≥ 0, 3ρ ± F(1/4) excludes both grids A/(5·2ᵗ) and A/(9·2ᵗ). At A/(15·2ᵗ), the sum requires A ≡ 2ᵗ or 4·2ᵗ (mod 15), and the difference requires their negatives. | K on the local 4.33 original-prime adapter, with generic grid proofs on 4.36. Irrationality of either combination remains open. | [Original-prime statements](external/CrossBaseCoprimeGrid.lean) · [Two-phase argument](CrossBaseFifteenths.lean) |
| If 3ρ ± F(1/4) = A/(2ᵗQ) with t ≥ 0, Q positive and Q dividing 4⁴ᴸ−1 for odd L, then Q divides 15A. In particular reduced odd denominators of 45 and 255 are impossible. | Independent kernel replay at 4cf1586 on Lean 4.36 for arbitrary binary words with long runs of both digits, and Lean 4.33 for the original-prime adapters. Both signs have standard axiom reports. | [Signed period argument](CrossBaseHalfPeriod.lean) · [Four predecessor steps](CrossBaseQuarterPeriod.lean) · [Original primes](external/CrossBaseQuarterPeriod.lean) |
| If 3ρ ± F(1/4) = A/(2ᵗQ) for Q positive dividing 4⁸ᴸ−1 with L odd, then Q divides 15A. At Q = 65535 this requires 4369 dividing A. | Independent Lean 4.36 elaboration and stock replay at b248802. Both original-prime declarations passed independent Lean 4.33 elaboration and stock replay at 38af7e8, standard axioms. Run `bash research/check-cross-base-half.sh`. | [Kernel checks](CrossBaseEighthCertificate.lean) · [Five predecessors](CrossBaseEighthPeriod.lean) · [Prime adapter](external/CrossBaseEighthPeriod.lean) |
| For Q positive dividing 3(4ᴺ+1) with N positive, 3ρ ± F(1/4) = A/(2ᵗQ) forces Q dividing 15A. At Q = 196611 this requires 65537 dividing A. | Independent stock replay on Lean 4.36 at 2679a6c and 4.33 at 2252795, standard axioms. Run `bash research/check-cross-base-half.sh`. | [Statement](CrossBaseOppositeTargets.lean) · [Complementary rotations](CrossBaseOpposite.lean) · [Path argument](CrossBaseOppositeGrid.lean) · [Prime adapter](external/CrossBaseOpposite.lean) |
| For positive N, M, Q with 2M dividing N and Q dividing (4ᴺ+1)(4ᴹ+1), neither 3ρ ± F(1/4) can equal A/(2ᵗQ) for any integer A. This includes Q = 327685 = 5·65537. | Independent stock replay on Lean 4.36 at 9f7df47 for the generic fifteenths conclusion. Lean 4.33 closes the prime case by excluding fifths, independent stock replay at fae2d25, standard axioms. Run `bash research/check-cross-base-half.sh`. | [Statement](CrossBaseQuartetTargets.lean) · [Weighted digit identity](CrossBaseQuartetWeights.lean) · [Difference](CrossBaseQuartetDifference.lean) · [Path argument](CrossBaseQuartetGrid.lean) · [Prime adapter](external/CrossBaseQuartet.lean) |
| If $Q>0$ divides $(4^{2^a L}+1)(4^L-1)$ with odd $L$, then $3ρ±F(1/4)=A/(2^tQ)$ forces $Q∣15A$. At Q = 4128831 this requires 1376277 dividing A. | Independent stock replay on Lean 4.36 at 237637a and 4.33 at 0b2aaa0, standard axioms. Run `bash research/check-cross-base-half.sh`. | [Statement](CrossBaseColumnGridTargets.lean) · [Last collision](CrossBaseColumnCollision.lean) · [Induction](CrossBaseColumnPath.lean) · [Prime adapter](external/CrossBaseColumn.lean) |
| For $3ρ±F(1/4)=A/(2^tQ)$, $Q$ odd and coprime to $A$, either $Q=15$ or there are three different prime factors in distinct layers $D_0=4^L-1$, $D_{i+1}=4^{2^i L}+1$ for one odd $L$. The highest layer is at least four, forcing a prime at least 193 and $Q≥2895$. | Independent stock replay on Lean 4.36 at 3fe7e62 and 4.33 at 3af7fce, standard axioms. The arithmetic predicate admits 2895 at $L=3$ by independent stock replay at 3e88f69. Run `bash research/check-cross-base-half.sh`. | [Statement](CrossBaseLayerTargets.lean) · [Extraction](CrossBaseLayers.lean) · [Bound](CrossBaseLayerBound.lean) · [Example](CrossBaseOrbitExample.lean) · [Prime adapter](external/CrossBaseLayers.lean) |
| With $Q$ odd and coprime to $A$, $3ρ±F(1/4)=A/(2^tQ)$ forces $Q=15$ or $Q≥9615$ with three distinct prime factors in different period layers. For every $Q=qR$ and $n$ with $R∣4^n-1$, either $Q∣4^n-1$ or a nonzero signed orbit modulo $q$ avoids the open middle third. | Independent stock replay on Lean 4.36 and 4.33 at e88ddad, standard axioms. The [signed test](CrossBaseOrbitFactor.lean) excludes 2895. The larger bound uses [certificates](CrossBaseOrbitSieve.lean) at 193 and 449. Neither endpoint is asserted attainable. | [Statement](CrossBaseOrbitBoundTargets.lean) · [Arithmetic](CrossBaseOrbitBound.lean) · [Prime test](external/CrossBaseOrbit.lean) · [Prime bound](external/CrossBaseOrbitBound.lean) · [Reproduction](cross-base-irrationality.md#reproduce-the-lean-checks-locally) |
| For either $3ρ±F(1/4)=A/(2^tQ)$, $Q>0$, one has $2^tQ>2^{6140}$, $Q>2^{120}$ if $t≤12032$, and $t≥12281$ if $Q=15$. No coprimality or parity premise. | Author 4.36 stock replays of the finite test, enclosures, certificate and endpoint at 7d40f55. Standard axioms, only propext for the certificate. Independent exact arithmetic and source review checked the 12,288 bits and both signs. Independent kernel replay pending. | [Target](CrossBaseFareyTargets.lean) · [Integer test](CrossBaseFareyTest.lean) · [Enclosures](CrossBaseFareyInput.lean) · [Checks](CrossBaseFareyCertificate.lean) · [Application](CrossBaseFarey.lean) · [Reproduction](cross-base-irrationality.md#reproduce-the-lean-checks-locally) |
| Under either $3ρ±F(1/4)=A/(2^t·15)$, any constant or alternating run of length $l≥3$ with $d_{n-1}≠d_{n+1}$ starts at $2^k∣n$ if $l+3≥3·2^k$ and $n≥(t+2)2^k$. Two such runs with the same initial pair and double these thresholds agree on the preceding $2^k$ bits. | Author stock replay of alignment and left context on 4.36 at 1f79ecc and 39731f3, and on 4.33 for the original primes at fdb78e6 and 461a574. Standard axioms. Independent stock replay passed for both pins. No violation for arbitrarily late runs is known. Run `bash research/check-cross-base-half.sh`. | [Runs](CrossBaseSyncTargets.lean) · [Alignment](external/CrossBaseSync.lean) · [Recovery](CrossBaseRunContext.lean) · [Prime context](external/CrossBaseRunContext.lean) |
| For either fifteenths relation there are two distinct residues modulo three, one for each parity of $i$. Whenever $2i≥t$, the three digits starting at $2i$ agree iff the prime-race lead after $i$ odd primes has the residue assigned to that parity. | Author stock replay on 4.36 at be14071 and 4.33 at 583a6ed with standard axioms. Independent stock replay passed for both pins. Run `bash research/check-cross-base-half.sh`. | [Target](CrossBaseRaceTargets.lean) · [Carry recurrence](CrossBaseRace.lean) · [Prime-race theorem](external/CrossBaseRace.lean) |
| For P = 2ᵃL with L odd, all periodic predecessor paths on a common phase have equal binary readings at depth a. A fixed reading exists. Every grid relation for a binary stream with both long runs supplies such a path from zero. | Independent Lean 4.36 elaboration and stock replay at ed66c57, standard axioms. This does not force equality at depth one. | [Statement](CrossBaseDescentTargets.lean) · [Proof](CrossBaseDescent.lean) · [Reproduction](cross-base-irrationality.md#reproduce-the-lean-checks-locally) |
| At period 16 the first two fixed-reading equations can hold with distinct readings and no third predecessor, even among nonperiodic candidates. | Independent Lean 4.36 elaboration and stock replay at 4b9ae22, standard axioms. | [Statement](CrossBaseDescentExampleTargets.lean) · [Exact readings](CrossBaseDescentExample.lean) |
| A two-row and a three-row test for periods 16L with L odd discard every candidate prefix in the finite searches. | Lean CLI diagnostic independently reproduced at 890a29a. No kernel coverage proof or real-tail reduction. Run `lean --run research/check-cross-base-sixteenth.lean`. | [Finite tests](check-cross-base-sixteenth.lean) |
| For either constant seed, every chain of periodic lifts at the fifteenths phases has period 2·6ʲ at depth j and exactly 6ʲ ± 1 ones per period. Every branch-label sequence occurs. Some prefix through two periods has absolute digit excess at least 2ʲ⁻¹. | Independent Lean 4.36 kernel replay at 4cf1586 with standard axiom reports. The lift theorems do not identify which branches occur in the prime digits or locate their blocks. | [Real-tail iteration](CrossBaseEscapeOrbit.lean) · [Existence and discrepancy](CrossBaseEscapeCheck.lean) · [Interpretation](cross-base-irrationality.md#what-the-escaping-branches-imply) |
| Integer relations A+Bρ = C F(2⁻ᵏ) with k ≥ 2 and B ≠ 0 imply P(kL) ≤ M P(L) for M = k(2(abs B+2ᵏ abs C)+1)² and all L, hence polynomial growth. The same inequality holds for the recurrent count R. Unbounded doubling of either P or R suffices; superpolynomial complexity, and separately binary normality, imply rational independence of 1, F(1/2), F(2⁻ᵏ). | K for the implications; both sufficient conditions remain open for the original prime sequence. | [Finite bound and independence](CrossBaseWordComplexity.lean) · [Carry identity and hypotheses](cross-base-relations.md#a-complexity-test-for-rational-independence) |
| With F(1/4) coefficient 341·2ᵛ, every integer relation A+Bρ = 341·2ᵛF(1/4) with B ≠ 0 requires 31 dividing B and exactly three ones in the five-bit representative of 3A modulo 31. This excludes A = 0. | K33 unconditionally. The 4.36 version takes both prime-run hypotheses. | [Two-scale obstruction](external/CrossBaseTwoScale.lean) · [Arithmetic certificates](CrossBaseGridCoverage.lean) |
| F converges absolutely exactly on the open unit disk, F(1/b) gives the base-b constant, and F is nonrational over ℂ. No identity F(z) = P(z) + G(z^d) holds as formal series for any polynomial P, any series G and any integer d ≥ 2. | K | `General/GeneratingSeries.lean`, `General/NaturalBoundary.lean`, `General/Dilation.lean` |
| The only polynomials A, B, C of degree at most eight with A(z)F(z) + B(z)F(z²) = C(z) are the three zero polynomials, over every field of characteristic zero. | K | `General/MahlerTest.lean` |
| For any positive modulus and any nonprincipal Dirichlet character, all-prime partial sums have unbounded distance from every affine function of the index. For nonreal characters every nonzero real projection has this property. The weight argument holds in any real normed space. | K with prime-run input; K33 unconditionally. | [Weighted discrepancy](../RokickiConstant/General/RunDiscrepancy.lean) · [Seven closed statements](external/RunDiscrepancy.lean) |
| Every integer base b ≥ 2 fails to generate the digits of ρ or the coefficients of F by a finite automaton reading the index. Both reading directions are covered. | K33 unconditionally. The Lean 4.36 corollary takes Shiu’s theorem modulo four. | [Finite-state proof](../RokickiConstant/General/Automatic.lean) · [Closed prime theorems](external/Nonautomatic.lean) |
| For every prime p, the series obtained by reducing F modulo p is transcendental over 𝔽ₚ(X). This holds for any binary coefficient sequence with a positive limiting mean and zero runs of every length. | K33 unconditionally for F, including its zero constant term. | [Lean statements and proofs](external/Christol.lean) |
| Over any characteristic-zero field K, F is transcendental over K(X). All the series 1, F(X), F(Xᵖ), F(X^(p²)), … are linearly independent over K(X) for each prime p. This excludes inhomogeneous linear Mahler equations of every order in all prime-power bases. | K33 unconditionally. | [Characteristic-zero prime series](external/CharacteristicZero.lean) · [Transfer from positive characteristic](../RokickiConstant/General/ReductionModP.lean) |
| For k = pᵉ, a nonzero polynomial relation over K(X) between U = F(X) and V = F(Xᵏ) must have U-degree at least k. This allows arbitrary V-degree. | K33 for the prime series, via independence of the mixed powers UⁱVʲ for 0 ≤ i < k. | [Mixed powers](external/CharacteristicZero.lean) |
| Over any characteristic-zero field F satisfies no linear Mahler equation in any integer base, of any finite order or polynomial degree. | K33 for all integer bases $k≥2$. The series 1 and all iterated dilates are independent over $K(X)$. [Generic proof](MahlerAllBases.lean) · [Original-prime theorem](external/MahlerAllBases.lean) | [Run obstruction, proof and hypotheses](transcendence.md#a-run-obstruction-to-automaticity-and-mahler-equations) |
| F has a singularity at 1. A natural boundary means failure of analytic continuation from inside the disk across **every** point of the unit circle. | K at 1 in the core. **Unconditional in Lean 4.36** for the entire circle with the separately built external proof. | `not_hasAnalyticContinuationAt_digitSeries_one`, `hasNaturalBoundary_digitSeries_rule30` in [the external adapter](external/Szego.lean) |
| For every integer A and 247 ≤ Q < 1749, the error of A/Q exceeds Q^(−7/3). The general cylinder bound also checks the deduction from integer growth bounds at a pair of adjacent convergents. | K, including the actual 26 prime bits in the concrete bound. | [Continued-fraction bounds](../RokickiConstant/General/ContinuedFractionBounds.lean) |
| For even Dirichlet characters modulo a prime p, the second-order coefficient summed over any two fibers equals the first-order coefficient times log(2π/p). | K with the three published identities for the coefficient matrix as premises. The prediction for actual prime counts is conjectural. | [Even-character aggregation](../RokickiConstant/General/CharacterBias.lean) · [Derivation, scope and longer words](higher-order.md#bias-coefficients-for-even-characters-of-prime-modulus) |
| At prime modulus p, for any binary partition into sets of sizes a and b, the two directed cross-class corrections each have coefficient ab·log(2π/p)/(2(p−1)²) in the predicted shares. Both repeat coefficients are the negative of that value. | K for the rank-matrix row sum and the binary-cut implication from the symmetric coefficient identities. The count asymptotic is conjectural. | [Lean proofs](../RokickiConstant/General/CharacterBias.lean) · [Quadratic comparisons at four moduli](higher-order.md#two-classes-including-odd-quadratic-characters) |
| Consecutive primes coprime to five, including quadratic and quartic character transitions. All sixteen exact counts below one billion compared with the first-order, second-order and refined integral predictions. | N. Independent sieves agree on every cell. The models use the Lemke Oliver–Soundararajan conjecture. | [Counts, model errors and published benchmarks](error-and-character-experiments.md#all-primes-below-one-billion) |
| The class-indicator generating series of the primes coprime to q are linearly independent over K(X) for every field K. Replacing any one class series by 1 preserves independence. | K33 unconditionally for q ≥ 1. The 4.36 theorem takes Shiu as a premise. | [Unconditional statements](external/ClassSeries.lean) · [Finite-alphabet proof](../RokickiConstant/General/ClassSeries.lean) · [Proof](higher-order.md#linear-independence-of-the-class-series-over-rational-functions) |
| At every integer base b ≥ 2 the actual complex sums for all distinct K-valued Dirichlet characters modulo q ≥ 1 are linearly independent over the imaginary quadratic field K. A K-valued weight sums to an element of K exactly when constant. For formal character series, independence holds over K(X) for every field K. | K33 unconditionally. The 4.36 theorems take Shiu as a premise. Includes explicit fields ℚ(i) and ℚ(√−3). | [Closed theorems](external/CharacterSeries.lean) · [Proof and hand checks](higher-order.md#character-sums-at-the-actual-inverse-integer-bases) |
| Exact dyadic-bin counts, finite biases and 116441 certified continued-fraction partial quotients from 400000 bits | N | [Cutoffs, exact counts and reproduction commands](error-and-character-experiments.md) |

Independent stock replay of the cross-base local tests through `fa17b6c`
covered 34 fresh Lean 4.36 modules with 15 generic endpoints and 32 fresh
Lean 4.33 modules using [the script at `9163dab`](check-cross-base-half.sh).
The six external endpoints were Sync, RunContext, Race, Local, Four and
LocalPrefix. Both checks exited successfully, including both prefix bounds
and the four-word tests. Infinite occurrence remains open.

The inherited quadratic theorem covers every nonprincipal quadratic character, including imprimitive ones. Its encoding is a map ℂ → ℕ bounded by b−1 and must separate +1 and −1. The cubic theorem assumes χ ≠ 1 and χ³ = 1. For the irrationality conclusion, the digit assigned to 1 must differ from that of each other cube root of unity. The two nonidentity roots may share a digit. The character-sum conclusion excludes O(n^(1/3−ε)) for every ε > 0.

## Coverage of the six program milestones

| Milestone | Checked outcome | Outstanding input or question |
|---|---|---|
| 1. Baseline | The 13 inherited declarations have a recorded 4.34.1 replay. The 4.36 default build and original comparator theorem pass, with only the three standard axioms for `rho_irrational`. [Inherited declarations](AuditInherited.lean) | External results use the pins and licensing arrangements in §6. |
| 2. Encoding | Exact digits, prime-race leads, gap residues, full-prime recovery below the bit cutoff, certified truncation, and error extrema, mean and exponential rate have Lean proofs. [Decoding](../RokickiConstant/General/Decoding.lean) · [Error rates](../RokickiConstantPNT/Errors.lean) | Limiting frequencies of the finer error bins depend on prime-word frequencies. |
| 3. Bases and characters | Rational weights at each integer base, the native/common enumeration correction, higher character encodings, quartic independence and the natural boundary of the digit series have proofs. Signed dyadic slopes are excluded for every sparse base. The coefficient 341 gives a proved two-scale obstruction with an odd part containing two distinct primes. [Character rank](external/CharacterCoordinateRank.lean) · [Common moduli](external/CommonModulusRelations.lean) · [Composite coefficient](external/CrossBaseTwoScale.lean) | Full numerical independence at rational slopes with odd denominator remains open. The formal Mahler theorem covers rational class weights. |
| 4. Original ρ | Normality is equivalent to equidistribution of prime words and normalized errors. Bias censuses, repeated-prefix bounds, certified convergents and all-radix formal Mahler exclusions address the proposed routes to transcendence. [Experiments](error-and-character-experiments.md) · [Exact hypotheses for each route](transcendence.md) | Normality and transcendence of ρ remain open. The Ridout route still requires infinite occurrence. The short-window transfer names its Maynard premise explicitly. |
| 5. Verification | The inherited and extended Lean audit entry points, the separate external-pin runs, and exact CLI tests exercise the declared statements and numerical conventions. The original comparator axiom report is reproduced by importing `Comparator.Solution` and running `#print axioms rho_irrational`. [Commands](../RESEARCH.md) · [Prime-start phases](../tests/test_cli.py) · [Stammering census](../tests/test_prime_stammering.py) | Each result below carries its own pin and hypotheses. |
| 6. Least nonsquares and the prime series | The actual rank distribution, conditional tails, mean, predictor spectrum and budget, finite sections, prime-count expansions at every fixed order, prime-power section thresholds, and H(i) and radial H′(1) have Lean proofs. The gap-tail equivalence, fixed-tuple rarity and finite rational-exclusion certificates also have proofs. [Mean](LeastNonresidueFullMean.lean) · [Prediction](PredictionBudget.lean) · [Thresholds and hand checks](prime-count-thresholds.md) · [Gap evidence](gap-wheel.md) | `rationalSumWithDisplacement_proof` realizes each prescribed proportional displacement in a rational countermodel. The secondary dyadic threshold law is unconditional on the prepared 4.33 pin and follows from the prime-window estimate on 4.36. [Closed adapter](external/ThresholdDisplacement.lean) The second moment is an external theorem. Irrationality of the true prime sum and arbitrarily fine approaches of its gap tails to six remain open. |

For hand checks, the first odd prime 3 contributes the first binary digit 1 of ρ. Keeping two bits of each odd prime gives \(S_2=3/2+\rho\). Through 13 the omitted mass at that depth is 19/16 and the bit-coordinate prefix is 13/32. Through 11 the prime-exponent polynomial has imaginary-unit value −1/2−7i/32 and derivative 101/32 at 1. [Finite calculations and exact limits](prime-count-thresholds.md)

## 1. Unconditional theorems

| # | Statement | Level | Lean name (file) |
|---|---|---|---|
| 1.1 | `ρ` is irrational; `S` is not bounded and not `c·n + O(1)` for any quadratic nonprincipal `χ` | A | `rho_irrational` (`Comparator/Solution.lean`); `IsQuadratic.not_exists_norm_sum_le`, `IsQuadratic.not_exists_norm_sum_sub_mul_le` (`CharacterSums.lean`) |
| 1.2 | Same digits, any base `b ≥ 2`; quadratic digit encodings; Legendre constants | A | `irrational_rokickiConstantBase`, `IsQuadratic.irrational_tsum`, `irrational_legendreConstant` (`Irrational.lean`) |
| 1.2′ | Residue constants for `q ≥ 3` and integer base `b > q` | L | `irrational_residueConstant` (`ResidueConstant.lean`) |
| 1.3 | Linear case excluded for every nonprincipal `χ` (complex slope) | L | `not_exists_norm_sum_sub_mul_le` (`HigherOrder.lean`) |
| 1.4 | Order 3: `S ≠ O(n^{1/3-ε})`; cubic digit constants irrational | A | `not_isBigO_rpow_one_third_sub_of_pow_three`, `irrational_tsum_of_pow_three` (`HigherOrder.lean`) |
| 1.4′ | Order 3: `S` unbounded; cubic residue constants irrational for prime ℓ ≡ 1 mod 3, base b ≥ 2 | L | `not_exists_norm_sum_le_of_pow_three`, `irrational_cubicResidueConstant` (`HigherOrder.lean`) |
| 1.5 | Quadratic `χ`: `|S| ≠ O(n^{1/2-ε})`; `S* ≠ O(√x/(log x)^A)` for `A > 1`; digit imbalance of `ρ` likewise | L | `not_isBigO_rpow_one_half_sub`, `not_isBigO_primesBelow_rpow_div_log_rpow`, `not_isBigO_card_rokickiDigit_rpow_div_log_rpow` (`Oscillation.lean`) |
| 1.6 | Landau's theorem (Laplace/Mellin form); one-sided `S* < -C√x/(log x)^A` infinitely often, `A > 1`; ones of `ρ` outnumber zeros by `> C√n/(log n)^A` infinitely often, `A > 1/2` | L | `exists_lt_integrable_exp_neg_mul`, `frequently_re_sum_primesBelow_lt_rpow_div_log_rpow`, `frequently_card_rokickiDigit_one_sub_card_zero_gt` (`Landau.lean`) |
| 1.7 | A single reduced class `[p_k ≡ a (mod q)]`, q ≥ 3 and base b ≥ 2: its constants are irrational | A | `irrational_classConstant` (`SingleClass.lean`) |
| 1.7′ | The same digit sequence is not eventually periodic | L | `Nat.not_eventuallyPeriodic_nthPrime_modEq` (`SingleClass.lean`) |
| 1.8 | Unions of unit classes with odd size `|A|`: constants irrational | A | `irrational_unionConstant_of_odd` (`Unions.lean`) |
| 1.8′ | Odd unions not eventually periodic; pairs `{1, a}` for q ≥ 3 and a square unit a ≠ 1 | L | `Nat.not_eventuallyPeriodic_nthPrime_mem_of_odd`, `Nat.not_eventuallyPeriodic_nthPrime_mem_one_pair_of_isSquare` (`Unions.lean`) |
| 1.9 | Rates: `π(x; q, a) − π(x)/φ(q) ≠ O(√x/(log x)^β)`, `β > 1`, every reduced class and every odd union of reduced classes, q ≥ 3 | L | `Nat.not_isBigO_card_primesBelow_modEq_sub_rpow_div_log_rpow` (`SingleClassRate.lean`) |
| 1.10 | A periodic stretch of digits gives a rational approximation | A | `exists_abs_tsum_sub_div_le_of_periodic` (`Diophantine.lean`) |
| 1.10′ | `π(2x) ≤ 28 π(x)` for `x ≥ 6`; digits versus dyadic approximation | L | `Nat.primeCounting_two_mul_le`, `one_div_two_pow_le_abs_tsum_sub_div_two_pow` (`Diophantine.lean`) |
| 1.11 | Rokicki digits at factorial positions give a Liouville, hence transcendental, number | L | `liouville_rokickiLacunary`, `transcendental_rokickiLacunary` (`Lacunary.lean`) |
| 1.12 | Beatty digits non-periodic for irrational `α`; squarefree words modulo 4; two-squares square and prime digits | L | `irrational_beattyConstant` (`Beatty.lean`); `exists_squarefreeNth_mod_four_eq`, `irrational_squarefreeConstant`, `irrational_sumTwoSqSquareConstant`, `irrational_sumTwoSqPrimeConstant` (`TwoSquares.lean`) |
| 1.13 | The [parity digits of sums of two squares](#parity-of-sums-of-two-squares) have unbounded discrepancy from every linear trend. Their constant is irrational in every integer base at least two. | L | [`parityDirectionLaw_proof` and `parityIrrationalLaw_proof`](TwoSquareParity.lean) |

What 1.1–1.6 do **not** say: none of them gives a sign change of `S`. "Unbounded" and `Ω₋` are
both compatible with `S ≤ 0` for all large `n`. Sign changes need `Ω₊`, which needs nonreal zeros
of `L(s, χ)` (`landau.md` §5).

## 2. Conditional theorems (the hypothesis is a Lean `Prop`)

| # | Conclusion | Hypothesis | Status of hypothesis | Level | Lean name |
|---|---|---|---|---|---|
| 2.1 | `|ρ − a/2^m| ≥ 2^{-(28m+55)}` | `BreuschFour` (a prime of each class mod 4 in `(x, 2x]`, `x ≥ 7`) | theorem (Breusch 1932), C; not in Mathlib | L | `one_div_two_pow_le_abs_rokickiConstant_sub_of_breuschFour` |
| 2.2 | `ρ` normal in base 2 | `ConsecutivePrimesEquidistributed 4` | open; predicted by a uniform form of the Hardy–Littlewood conjecture, not known to follow from its fixed-tuple form | A | `Real.isNormal_rokickiConstant_of_consecutivePrimesEquidistributed` |
| 2.3 | Even unions with `ν(A) ≠ |A|`: constants irrational | `ChowlaHypothesis q` (`L(1/2, χ) ≠ 0` for nonprincipal `χ` mod `q`) | open in general | A | `Real.irrational_unionConstant_of_chowla` |
| 2.3′ | The same digit sequences not eventually periodic | as 2.3 | as 2.3 | L | `Nat.not_eventuallyPeriodic_nthPrime_mem_of_chowla` |
| 2.4 | Alternative conditional proof of [1.13](#parity-of-sums-of-two-squares) for nonperiodicity and irrationality | `B(n)√(log n)/n → K > 0` | theorem (Landau 1908), C; not in Mathlib | L | `irrational_sumTwoSqParityConstant_of_landau` |

The Lean premise quantifies over every nonprincipal complex character at the specified modulus. A result for a positive proportion of quadratic characters does not supply this premise. Soundararajan discusses the historical quadratic conjecture in the introduction. [Nonvanishing of quadratic Dirichlet L-functions at the central point](https://www.maths.tcd.ie/EMIS/journals/Annals/152_2/soundar.pdf)

### Parity of sums of two squares

At `9664aa6`, [the unconditional proof](TwoSquareParity.lean) uses
the increasing sequence `Nat.sumTwoSq` of positive integers representable as
a sum of two squares. The [directional bound](TwoSquareDirectionTargets.lean)
holds at the exact cutoffs $K=B(2n)$ counting such integers through $2n$.
The number of odd terms among the first $K$, minus $cK$, is unbounded
above for $c<1/2$ and below for $c≥1/2$.
Hence [no eventual period and irrationality](TwoSquareParityTargets.lean)
of `Real.sumTwoSqParityConstant b` for every integer $b≥2$.
The [proof and controls](two-squares-squarefree.md#35-unconditional-parity-proof)
use the prime digit mean, divergence of both [prime reciprocal sums](TwoSquareReciprocals.lean)
and [disjoint dilates](TwoSquarePacking.lean). The counting asymptotic
in 2.4 is neither needed nor established.
Run `bash research/check-two-square-parity.sh` on Lean 4.36.0 (`611c117b`).
Author session 97177 passed all 14 local modules fresh and stock,
four standard-only reports and no diagnostics. Independent 4.36.0
session 40530 at `9664aa6` also exited 0 with 14 strict builds, 14 stock
replays, four standard-only reports and no diagnostics. All 15 source
and launcher hashes matched before and after. Independent enumeration
through 10 and 1000 confirmed the counts and discrepancy signs.
Logs in `.lake/scratch/two-square-parity-review.nVkqgG`.

### Dyadic dilates of the two-square count

At `275fc16`, [no nonzero real linear combination](TwoSquareDilation.lean)
of $B(n),…,B(2^h n)$ is bounded on the naturals. The
[truncated valuation digits](TwoSquareDilationTargets.lean) are
$g(\min(h,v_2(s_k)))$ on the increasing positive sums of two squares.
Every nonconstant assignment on $0,…,h$ with digits less than the
integer base $b≥2$ gives an [irrational constant](TwoSquareBin.lean).
The case $s_k≡2$ modulo four is explicit. See the
[argument and finite check](two-squares-squarefree.md#dyadic-dilates).
This is a statement about counts and individual valid digit series.
It gives no independence claim for real values.
Direct Lean 4.36.0 sessions 38930 and 2975 passed, four standard-only reports.
`bash research/check-two-square-dilation.sh` builds 18 local modules, including
12 compared with `9664aa6`, and stock replays the six new ones.
Author session 16320 exited 0 with all 18 fresh builds, six stock replays
and four standard-only reports without diagnostics. Independent Lean 4.36.0
(`611c117b`) session 4482 exited 0 with 18 strict fresh builds, six targeted
stock replays, four standard-only reports and no diagnostics. All 19 hashes
matched before and after, and the 12 earlier dependencies matched `9664aa6`.
The reviewer checked the hypotheses and the `2,10,18` example at `764c9bb`.
Logs in `.lake/scratch/two-square-dilation-review.WoRg9r`.

## 3. Literature inputs about the digits

| # | Claim | Level | Source and exact scope |
|---|---|---|---|
| 3.1 | `S(n)` changes sign infinitely often | C | Littlewood 1914 |
| 3.2 | Logarithmic density `≈ 0.9959` of `π(x;4,3) > π(x;4,1)` | C | Rubinstein–Sarnak 1994, **under GRH + LI** |
| 3.3 | For every `q ≥ 3`, every unit class `a` mod `q` and every `L`, some `L` consecutive primes all lie in class `a` | S | D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. 61 (2000), <https://doi.org/10.1112/S0024610799007863>. For `ρ`: `0^L` and `1^L` occur for every `L` |
| 3.3′ | Such strings with bounded span | S | For length m ≥ 2, modulus q ≥ 3 and (a,q) = 1, the span is at most q C_m, where C_m depends only on m. [Banks, Freiberg and Turnage-Butterbaugh, Corollary 3](https://arxiv.org/pdf/1311.7003) |
| 3.4 | For fixed length and a prescribed reduced class, strings of consecutive primes all in that class have positive lower proportion | S | J. Maynard, *Dense clusters of primes in subsets*, <https://arxiv.org/abs/1405.2593> |
| 3.5 | Runs starting near index n have length ≤ n^(7/12+ε) for every ε > 0 and large n | S + E | Specialization of Maynard, Theorem 3.4, with fixed admissible forms of slope four. The scaling argument is in [the transcendence note, §4](transcendence.md). [Primary source](https://arxiv.org/pdf/1405.2593) |
| 3.6 | Digit `1` has frequency `1/2` | K | `RokickiConstant.PNT.tendsto_rokickiDigit_mean` |
| 3.7 | Consecutive-prime pattern frequencies `φ(q)^{-r}(1 + c₁(log log x)/log x + …)` and the bias between patterns | conjecture, S | R. J. Lemke Oliver, K. Soundararajan, *Unexpected biases in the distribution of consecutive primes*, <https://arxiv.org/pdf/1603.03720>: Main Conjecture and Conjecture 1.3, derived from Hardy–Littlewood; conditional, not theorems. The finite-range bias is observed (N) |
| 3.8 | Recurrent mixed patterns for squarefree moduli | S | C. F. Lau, *Residue class patterns of consecutive primes*, [Acta Arithmetica, published online October 2026](https://doi.org/10.4064/aa240925-22-9), [preprint](https://arxiv.org/abs/2409.12819). For squarefree `q`, any sufficiently long prescribed list of classes contains a shorter ordered pattern of blocks, with block multiplicities bounded by `⌈log m⌉` (`m` as in the abstract), that recurs among consecutive primes. The abstract notes that Shiu with Dirichlet already gives at least `m·φ(q)` recurrent patterns. It does not assert that arbitrary words occur, and `4` is not squarefree, so it does not apply to modulus `4` as stated |

## 4. Elementary consequences recorded in the notes

| # | Statement | Level |
|---|---|---|
| 4.1 | For every `L ≥ 2`, the words `0^{L-1}1`, `10^{L-1}`, `1^{L-1}0`, `01^{L-1}` occur infinitely often in `(b_k)`. This follows from 3.3 and non-periodicity (1.1): every maximal run is finite and borders the other digit. All four length-2 words, and six of the eight length-3 words, are covered; `010` and `101` are not | K with input 3.3, `ShiuHypothesis.rokicki_run_boundaries` |
| 4.2 | `010` and `101` occur at least once: `p = 3, 5, 7` give `101`, and `p = 29, 31, 37` give `010` | K, `rokickiDigit_word_010` and `rokickiDigit_word_101` |
| 4.3 | Subword complexity p(n) ≥ n + 1; with both prime-run theorems, p(n) − 2n → +∞. | K for the first bound. K33 for the stronger result, [closed theorem](external/BlockComplexity.lean). |
| 4.4 | Dyadic exponent: `|ρ − a/2^m| ≥ 2^{-(m + m^{7/12+ε})}` for large `m` | E (from 3.5, `transcendence.md` §4), outside the Lean build |

The word-count proof has a published analogue in Dykstra, Ormes and Pavlov, §4.2. They count words with two possible following letters and use a constant block bounded by a change to gain an extra word at infinitely many lengths. The branch proves the binary statement directly for the one-sided sequence. Their Theorem 1.2 gives a stronger upper-limit lower bound under recurrence of a transitive point in a two-sided subshift with a prescribed finite number of minimal subsystems. Recurrence of every observed prime word would be an additional number-theoretic input. [Primary paper, Theorem 1.2 and §4.2](https://cs.du.edu/~rpavlov/DOPpaper.pdf)

## 5. Numerical evidence (N; `research/transcendence-evidence.md`)

* The numerical PSLQ search found no relation in its tested range. Independent exact replay at 35c54a8 excludes nonzero integer polynomials of degree at most 2 and coefficient height at most 10^1232, through degree at most 12 and height at most 10^283. [All eleven bounds](PolynomialHeightRokicki.lean) · [Verifier](check-polynomial-height.sh)
* Continued fraction: Gauss–Kuzmin, Khinchin and Lévy statistics consistent with a generic
  number.
* `S*(x) < 0` for `99.78%` of integers `x ≤ 15485867`; first `S* > 0` at `x = 26861`, which is
  index `n = 2946` in the scale used by `oscillation.md` and `landau.md`.
* Repeat probability of consecutive digits `≈ 0.437` at `10^6` digits (the LOS bias).

### Angular profile

For the [series defining $ρ$](../RokickiConstant/General/GeneratingSeries.lean#L15-L25),
the [profile and arc laws](DigitProfileTargets.lean) at `4863537`
are now [unconditional](DigitBoundary.lean). As $r→1^-$,
$(1-r)F(r\exp(it(1-r)))$ tends uniformly on each bounded interval to
$1/(2(1-it))$. [Full-circle integration](DigitParseval.lean) gives
$2πF(r^2)$, asymptotic to $π/(2(1-r))$. For fixed $T≥0$ the
[arc of half-width $T(1-r)$](DigitArc.lean) contains a limiting
fraction $\arctan(T)/π$, hence one quarter for $T=1$.
[Proof, normalization and finite controls](boundary-profile.md).
Author Lean 4.36.0 elaboration and targeted stock replay passed for
all seven local modules with ten standard-only axiom checks.
Independent session 40397 at `efa39b2` passed via
`bash research/check-digit-profile.sh` on Lean 4.36.0 (`611c117b`),
using the existing project, PNT and Mathlib build. All seven fresh
elaborations and seven stock replays passed, with ten standard-only
reports, no warnings or errors, and 28 matched hashes. The reviewer
confirmed the prime input, the case $T=0$ and the four-prime control
1011 with $11/16$ and $69/256$. See
`.lake/scratch/digit-profile-review.6N369b`.

[Fourier coefficients and wide arcs](boundary-profile.md#angular-modes-and-prime-pairs),
[statements](DigitFourierTargets.lean), [prime application](external/DigitModeLower.lean).
At `8c924f9`, `bash research/check-digit-fourier.sh` on Lean 4.36.0
passed twelve fresh author elaborations and twelve targeted stock
replays, fourteen standard-only axiom reports, session 21498.
This includes exact coefficients and the wide-arc lower limit, with
the simultaneous bound conditional on shell pair counts on this pin.
On Lean 4.33.0, author elaboration 83523 over the prepared
[prime theorem](external/PrimeLagNearLinear.lean) closes that input
for the actual series. Session 9994 exited 0 with
`bash research/check-digit-fourier.sh .lake/moments63/lag433/even-00d99e5`
on 4.33.0 (`d8b18978`). Ten fresh author elaborations and ten targeted
stock replays passed, eight standard-only reports and no warnings or errors.
This addendum checked the 299-source and 295-object manifests of the
separately replayed `00d99e5` snapshot and inherited those compiled
dependencies and the prepared 4.33 adapter, BoundedGaps and Mathlib.
Its threshold can depend on $ε,A$, while the positive constant depends
only on $ε$. At `84ad310` independent run 47536 passed the ten fresh
4.33.0 elaborations and ten stock replays, with eight standard-only reports.
The independent 299-source and 295-object receipts were unchanged
before and after. Reordered receipts passed and four duplicate or malformed
fixtures failed.

Before reusing a retained snapshot, run
`bash research/check-prime-lag-even-receipts.sh .lake/moments63/lag433/even-00d99e5`
with the corresponding snapshot path. This [standalone guard](check-prime-lag-even-receipts.sh)
at `f1470b2` checks the complete sorted source mapping and regenerates the
295 object rows from the pinned paths. It checks consistency and read-only
modes. Provenance still requires the separate source build and replay.
Author controls accepted reordered rows and rejected 15 modified fixtures
in scratch, including invalid paths, duplicate entries, symlinks,
writable objects and changed bytes. The original launchers remain separate.

[Bounded Tauberian recovery](DigitTauber.lean) at `794a9bd` passed
author elaboration on 4.36.0 with standard axioms. It uses
[polynomial tests](DigitTauberPolynomial.lean) and a
[continuous cutoff](DigitTauberCutoff.lean) with prefix error at most
$δN$ for $δ>0$, $N>0$, $|a_i|≤1$.
The [mode equivalence](DigitPairLimit.lean#L47) holds for every lag
$d≥0$ and proposed limit in $[0,1]$. The [weak law criterion](DigitWeak.lean#L72)
at `8fc3784` uses the actual digit density. The angular energy normalized
to probability converges to half a point mass at angle zero and half
uniform measure iff the pair products tend in mean to $1/4$ at every
positive lag. [Exact tests and limitations](boundary-profile.md#pair-limits-and-the-angular-probability-law).
Neither side is established. Pair tests do not give full normality.
On 4.36.0 author elaboration and targeted stock replay passed for all
eleven further modules (stock sessions 5611, 33862 and 26854), four
standard-only axiom checks, no warnings or errors. The combined
`bash research/check-digit-weak.sh` checks all 23 modules including
the 4.36.0 Fourier addendum, with existing project, PNT and Mathlib inputs.
At `84ad310` independent run 20560 passed all 23 fresh elaborations
and targeted stock replays with 18 standard-only reports. For the four
digits 1011 the coefficients multiplied by 256 at $r=1/2$ were 69, 2, 16, 8.

The [separate pair counterexample](DigitPairCounterTargets.lean) at
`84f5537` is a [Lean existence theorem](DigitPairCounter.lean#L35).
The cyclic parity stream has frequency $1/4$ for every specified pair
of bits at every fixed lag $d>0$ and fails binary normality.
`bash research/check-digit-pair-counter.sh .lake/moments63` on 4.36.0
passed six fresh elaborations, six targeted stock replays and six
standard-only reports in author session 34848. It reuses 69 prepared
modules whose sources match `fcee0d5`. Omit the argument to rebuild
those dependencies. At `84ad310` independent run 57598 matched the
69 inputs and passed all six fresh elaborations and targeted stock replays
with six standard-only reports. All three independent angular runs exited
0 with no warnings or errors. Logs in `.lake/scratch/digit-weak-review.mCfs6W`.
The separate [hand example](boundary-profile.md#a-nonnormal-stream-with-all-pair-frequencies-uniform)
with triple 111 frequency $1/12$ is outside this theorem.

### Peak localization

At `95b743e` the [original prime series](external/DigitPeak.lean#L14-L21)
has the [exact approach scale](DigitPeakSequenceTargets.lean). For unit
$z_j$ and $r_j→1^-$, $(1-r_j)|F(r_jz_j)|→1/2$ iff
$|1-z_j|/(1-r_j)→0$. The [uniform bounds](DigitPeakTargets.lean)
exclude near-maximal amplitudes of $G(w)=w/(1-w)-2F(w)$ everywhere
and of $F$ outside each fixed positive multiple of the radial scale.
See the [proof and alternating control](boundary-profile.md#where-the-maximum-can-be-approached).
The only prime inputs are digit density and a positive normalized lower
bound for the adjacent 11 mode. No normality or pair-limit assumption.
Lean 4.33.0 (`d8b18978`) author session 91103 passed on the prepared
overlay with standard-only reports. Run
`bash research/check-digit-peak.sh .lake/moments63/lag433/even-00d99e5`
at `b10259b` for three PNT, ten Fourier and nine peak modules over the
[verified lag snapshot](check-prime-lag-even-receipts.sh).
The 295 snapshot modules, adapter core, Wiener, BoundedGaps and Mathlib
are inherited. Author session 64067 passed 22 fresh and stock modules,
16 standard-only reports and both receipt checks without diagnostics.
Independent session 52907 exited 0, repeating all 22 strict builds and
stock replays with 16 standard-only reports and no diagnostics. The
`f1470b2` guard checked the 299 sources and 295 read-only objects
before and after. Receipts were byte-identical. The reviewer confirmed the
proof and alternating control in `a2e7765`. Log in
`.lake/scratch/digit-peak-review.7fQaVV/replay.log`.

### Signed angular orders

[Exact setup and proof](boundary-profile.md#higher-products-to-test).
At `ba99696`, [signed angular products](DigitSignedTargets.lean) of
$G(z)=z/(1-z)-2F(z)$ [characterize normality of the original $ρ$](DigitPrimeSigned.lean)
for each set $S$ containing positive multiples of every positive integer.
At every fixed set of $k∈S$ distinct nonnegative offsets containing zero,
$k≥2$, the normalized coefficient must tend to zero. This remains open.
The [universal classification](DigitSigned.lean) proves necessity of the
condition on $S$ only for tests required to work on every binary stream.
The [coefficient](DigitTurn.lean) and [Tauberian converse](DigitTurnLimit.lean)
work for general real weights bounded by one, with centered products bounded
by one for the converse. No continuous-test conclusion is used for $k>2$.
Author Lean 4.36.0 (`611c117b`) session 78811 exited 0 at `87bb2f6`,
27 fresh and stock, 17 standard-only reports, no diagnostics.
Independent 4.36.0 verification at `87bb2f6` reproduced all counts and
the finite controls. Both scripts passed in session 85084, exit 0 without
diagnostics. The guards before and after agreed, including the 69
inherited objects with sources checked against `fcee0d5`. Logs in
`.lake/scratch/angular-signed-raw-review.apTXYA/{before,signed,raw,after}.log`.
`bash research/check-digit-signed.sh .lake/moments63` uses the same
69 inherited modules as the pair control. Omit the argument to build them too.

### Uncentered angular orders

[Formula, proof and 1011 hand check](boundary-profile.md#uncentered-products-at-sparse-orders).
At `87bb2f6` the [raw test](DigitRawTargets.lean) for $F$ at every fixed set
of distinct offsets including zero, of order $k≥2$ in an unbounded set $S$,
[characterizes normality of $ρ$](DigitPrimeRaw.lean). The target limit
is $2^{-k}$, still open. Unboundedness is [necessary and sufficient for
a test valid on every binary stream](DigitRaw.lean). The [powers of two](DigitRawWeak.lean)
work here and fail for the universal signed test. For weights in $[0,2]$
the [two-order descent](DigitMomentDescent.lean) recovers every lower
product mean from any two distinct positive orders with all such means
one. For doubled prime bits, PNT supplies the first. Thus the limits at **every set of $m$ distinct offsets containing
zero**, for any single $m≥2$, imply the [weak angular law](DigitRawWeak.lean).
Author Lean 4.36.0 (`611c117b`) session 64758 exited 0 at `87bb2f6`,
49 fresh, 13 targeted stock, 36 standard-only reports, no diagnostics.
`bash research/check-digit-raw.sh .lake/moments63` reuses the same 69 modules,
builds 36 earlier dependencies and 13 raw modules, and stock replays those 13.
Omit the argument to compile all 118. The [independent run](#signed-angular-orders)
confirmed the 49 fresh builds, 13 stock replays and 36 standard-only reports.

## 6. External formalizations

**Clean adapter build.** At `8630127` run
`LEAN_NUM_THREADS=1 bash research/external/check-shiu.sh --fresh --with-christol`
on the prepared Lean 4.33 `d8b18978`, Mathlib `db584cd6`, Shiu `8822f7dd`
and BoundedGaps `ffbb65c2` environment. Author session 20715 exited zero
after 269 local prerequisites, 54 adapters and 16 digest-checked Christol
sources. It used no shared adapter objects. All 176 required adapter
reports passed. All 361 printed reports used only standard axioms.
The 297 warnings were linter and deprecation diagnostics. All 326 source
and 519 shared adapter and Christol cache file digests matched before
and after the run. The prepared upstream dependencies were reused.
Separate stock replay in session 86016 passed for GeneratingSeries,
CrossBaseErrorCurveTargets, CrossBaseErrorCurve, Shiu, RunDiscrepancy,
CharacterSeries, CharacterCoordinateRank, CharacterTraceRank,
CharacterOrbitRank, CharacterSubgroupRank, CommonModulusRelations and
CommonModulusGenerators.

Independent session 80395 exited zero at `8630127` and reproduced all
323 fresh project elaborations, 176 required reports and 297 warnings
without errors, `sorryAx` or project object reuse. Of 361 reports, 353
used the standard three axioms, seven used `propext` and `Quot.sound`,
and one used only `propext`. Session 79374 passed stock replay of the
same 12 modules. Session 92215 resolved all 60 probed project imports
to regular files inside the private build. Session 54280 checked all
16 Christol sources against `d449384e` and their fresh objects.
The 326 project inputs and tools matched the pin. Before and after the
run, 521 prepared cache files, binaries, dependency fingerprints and
BFT and Wiener object hashes matched. The [order test](external/test-shiu-order.sh)
at `5517dd0` rejected late, missing and duplicate GeneratingSeries inputs.
The independent order check covered 529 edges across 323 entries.
Private outputs were removed. The independent logs are under
`.lake/scratch/shiu-sol.6xYkpe/`.

* The external Lean 4.33 proof of the Banks–Freiberg–Turnage-Butterbaugh bounded-span theorem implies Shiu’s prime runs. The local adapter checks the closed weighted classification, linear relations, character encodings, quartic independence and the extrema of the original errors. The classification adapter checks nine axiom reports. The discrepancy adapter checks seven more. The nonautomaticity adapter checks six declarations for the digits and the generating series. Three further declarations cover the growth of block complexity. Six declarations check the independence of the class series over rational functions, with both prime-enumeration conventions and the original binary coefficients. Nine more check character independence at actual inverse bases, constant-weight classification over imaginary quadratic fields and formal character-series independence. The [joint input theorem](external/PrimeDigitInputs.lean) checks density one half and arbitrarily long zero runs for the same zero-indexed sequence. It compiles this branch’s density proof against the pinned upstream Wiener module. All of these checks report only the standard three axioms. Redistribution rights for the external implementation are unclear. Verification compiles the pinned upstream code in a separate local checkout. [Upstream theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Util/MaynardTao/BFT/Result.lean) · [Combined theorems](external/Shiu.lean) · [Local commands](../RESEARCH.md)

* Szegő's theorem (a power series with finitely many distinct coefficients is rational or has
  the unit circle as natural boundary) is formalized in Lean in
  `WolframInstitute/Rule30PrizeKit`, revision `fe21c6e1d73fe7cc27072bdd764d0242c99fb727`. No
  licence permitting redistribution has been verified. The local check compiles the original source without changes and audits the combined Lean 4.36 theorem. [Pinned source](https://github.com/WolframInstitute/Rule30PrizeKit/tree/fe21c6e1d73fe7cc27072bdd764d0242c99fb727/equivalents) · [Checker](external/check-szego.py)

* The finite-field theorem uses the general Christol equivalence in `WolframInstitute/Rule30PrizeKit`, revision `d449384ea027f29c4f944bae7c0e3681113567b6`. All 16 upstream modules compile unchanged with the prime proofs on Lean 4.33. The axiom check includes the exact unconditional theorem for arbitrary prime p. The source verifier records content digests and keeps upstream source in the ignored local build directory. [Pinned equivalence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d449384ea027f29c4f944bae7c0e3681113567b6/equivalents/Rule30Equivalents/Christol.lean) · [Primary theorem](https://www.numdam.org/articles/10.24033/bsmf.1926/)

## 7. Open questions

1. Does every `0/1` word occur in `(b_k)`, and does each occur infinitely often? 4.1 covers the
   run-boundary words; for `010` and `101`, occurrence is known (4.2) but infinite recurrence is
   not covered by 3.3, 3.4, 3.8 or 4.1.
2. Does any word of length `≥ 2` have a limiting frequency? Is `ConsecutivePrimesEquidistributed 4`
   true, even for `L = 2`?
3. `Ω₊` and sign changes of `S` within this framework (needs zeros of `L(s, χ)`).
4. For individual characters of order at least four, how large must the discrepancy be as a function of the prime index? Prime runs rule out bounded discrepancy for every nonprincipal character. [Run argument](higher-order.md#a-prime-run-proof-for-individual-characters-of-every-order)
5. Irrationality measure: is `μ(ρ) < ∞`? Is `μ(ρ) = 2`?
6. Can any [sufficient criterion](transcendence.md) be established for the original value $ρ$?
7. For even unions with `ν(A) = |A|`, which prime-counting discrepancy bounds hold? The classification settles irrationality for every nonempty proper union of reduced residue classes. The parity argument for quantitative bounds covers a narrower family.

For every fixed L ≥ 1 and either bit a, the words aᴸ(1−a) and (1−a)aᴸ each have at least a constant times X^(14/15−ε) starting primes below X for every ε > 0 and sufficiently large X. This is a deduction on paper from Maynard's Theorem 3.3 and Koukoulopoulos's Theorem 1.3 with Q = 4. Counting each completed transition once requires controlling the number of short intervals that witness it. Positive lower proportion for either mixed pair remains a separate target. [Counting argument and hypotheses](transcendence.md#how-many-mixed-words-can-be-proved-to-occur)

For each fixed 0 < δ < 5/12, the counting form of Maynard’s Theorem 3.4 gives at least a constant times Y/(log P)ᵏ distinct starts of bounded-gap consecutive prime pairs in each fixed reduced residue class, inside every sufficiently large interval [P,P+Y] with P⁷⁄¹²⁺ᵟ ≤ Y ≤ P. Lean proves the full implication from the fixed common-slope, two-prime counting specialization of Theorem 3.4, including interval scaling and a reporting multiplicity of at most k. The analytic input itself is supplied on paper. For modulus four this gives counts for both 00 and 11. Their limiting frequencies and binary normality remain open. [Quantifiers and interval scaling](transcendence.md#counting-consecutive-equal-pairs-inside-every-short-interval) · [Standalone statement and proof from the analytic input](LocalPrimePairCounts.lean)

### Follow-up targets

| Question | Evidence that would settle the next step |
|---|---|
| Which quantitative discrepancy bound follows from runs of growing length? | Combine the exact two-endpoint inequality with Maynard’s Theorem 3.3 for m growing with x. Specify the dependence on the character, the projection and the drift. |
| How quickly does p(L) − 2L grow? | The divergence proof counts 01ʳ at realized lengths r of maximal one-runs. A quantitative count of distinct such lengths up to L would bound the excess explicitly. Whether p(L)/L diverges remains open. |
| How frequently do the normalized errors approach the ends of the interval? | For fixed L, Maynard’s Theorem 3.3 gives positive lower proportion for each of the constant residual words of length L. Transfer this quantitative input to the two extreme dyadic bins of width 2⁻ᴸ. The size of each bin’s limiting frequency remains an open question. [Primary theorem](https://arxiv.org/pdf/1405.2593) |
| How is the energy distributed beyond the shrinking arc? | The [angular profile](#angular-profile) controls fixed multiples of the radial deficit. The full angular law depends on the remaining lag correlations. |

The disk plot also suggests an angular test. With Haar probability measure on the circle, Parseval gives the exact mean square of the centered series F(z) − z/(2(1−z)) at radius r as r²/(4(1−r²)). Each squared coefficient equals 1/4. For the uncentered series the mean square is F(r²). A stronger target is the weak limit of (1−r²)|F(reⁱᵗ)|² times Haar measure. Under binary normality, the zero-lag digit product has mean 1/2 and each positive-lag product has mean 1/4. Their Abel means suggest the limiting measure (δ₀ + Haar)/4, where δ₀ is the point mass at angle zero. The two-point statistics alone would give this prediction; higher word frequencies would still require separate tests.

For the **original real number** ρ and every fixed positive integer q, the Nth root of its distance to the nearest fraction with denominator q·2ᴺ tends to 1/2. This includes q = 1, even and odd q, and every fixed power of two. The [prime-modulus proof](external/PowerRate.lean) gives this unconditionally on the prepared 4.33 pin. A separate implication uses a short-interval cluster of a fixed size L satisfying 2q ≤ 2ᴸ. Maynard’s Theorem 3.4 supplies that input on paper. This cluster argument fixes q. [Full fixed-grid theorem](FixedGridPrimeClusters.lean) · [Proof and source](transcendence.md#fixed-odd-factors-in-dyadic-denominators)

For every ε > 0 and fixed bound B, only finitely many reduced rationals a/d have both odd part of d at most B and error |ρ−a/d| ≤ d⁻⁽¹⁺ᵋ⁾. Hence the odd parts of the denominators tend to infinity along every injective sequence of such approximants and along the continued-fraction convergents of ρ. Lean checks the first finiteness statement for any real satisfying all fixed-grid rates. The generic lemma applies directly to the 4.33 fixed-grid rates. The separate 4.36 prime adapter uses the Maynard input. The convergent proof uses the quadratic error bound with the reduced denominator and convergence to the known irrational ρ. The cutoff depends on B and ε. [Finite-set and sequence theorems](GridDenominators.lean) · [Actual convergents](ConvergentOddParts.lean)

For the original digits read in any integer base B ≥ 2, fix q ≥ 1 and K > 0. For all sufficiently large n, every approximation a/(qBⁿ) has error greater than K/(qBⁿ)². For B = pʰ with p prime and h ≥ 1, the factor coprime to p in the reduced convergent denominator tends to infinity. For composite B the checked conclusion is a bound on D² for each quadratic-quality denominator D dividing qBⁿ. The prepared 4.33 adapter supplies the prime inputs unconditionally. [All-base theorem and denominator bounds](external/BaseGridEscape.lean)

For the base-six prime-digit reading, the scan of all dyadic depths 1 through 65,536 finds one reduced quadratic-quality endpoint, 11/64. Lean proves its strict quadratic error and excludes it from the ordinary convergents. The six-prime hand check identifies it as an intermediate fraction. The other endpoint, 0/2, is unreduced. Successive distinct reduced hits at positive depths must at least double their depths under the checked spacing condition. Infinitude remains open. [Finite certificate](BaseSixHandCheck.lean) · [Census and exact endpoint tests](transcendence.md)

The [two-adic test and finite counts](#approximations-to-the-original-value) distinguish the required infinite family from denominator lower bounds.

For q = 3, Lean proves an exact criterion for the full root limit. It holds if and only if the number of alternating transitions from digit N before the first equal pair is o(N). Either equal pair suffices. Every alternating prefix of length L transitions gives a third-grid error at most 2⁻ᴺ⁻ᴸ. Lean also checks the deduction of the full root limit from one explicit short-interval prime-cluster input. This includes construction of an admissible tuple, a sieve ensuring consecutivity and the change from prime height to prime index. Maynard’s Theorem 3.4 supplies that input on paper with m = 2 and exponent 2/3. [Checked short-interval adapter](ThirdGridPrimeClusters.lean) [Formal equivalence](ThirdGridApproximation.lean) · [Quantifiers and hand check](transcendence.md#an-exact-test-for-the-factor-three)

For each divisor q of 2ᵐ−1 with m odd, digit density alone suffices for the exponential rate Dₙ(q)^(1/n) → 1/2. Any repeating word of odd length has digit mean separated from 1/2. An excessively close approximation would copy that word along a block of length proportional to n. The first case beyond dyadic denominators is q = 7. The general and prime-specific statements are checked in Lean 4.36. [Proof and scope](transcendence.md#an-infinite-family-accessible-from-digit-density-alone)

Over any field K, the class-indicator formal series satisfy a stronger linear independence statement over K(X). After omitting one class, its long runs give arbitrarily long zero blocks in any polynomial combination of the other series. Removing common factors of X−1 ensures another class supplies nonzero terms. A rational recurrence cannot exhibit both. Lean 4.36 checks the finite-alphabet theorem. The separate Lean 4.33 build checks the actual prime family with Shiu supplied. [Argument and character corollaries](higher-order.md#linear-independence-of-the-class-series-over-rational-functions)

The normalized errors have further accumulation points accessible from Shiu alone. Take arbitrarily late zero runs of length j preceded by a one. The binary tail beginning at that one lies between 1/2 and 1/2 + 2⁻⁽ʲ⁺¹⁾, so 1/2 is a subsequential limit. Going back k−1 digits and choosing a fixed preceding word along a subsequence gives a limit a/2ᵏ for some odd 0 < a < 2ᵏ, for every k ≥ 1. This forces infinitely many distinct interior limits. Determining which numerators occur at a given level is a finer question about the words bordering long runs. [Run-boundary input](../RokickiConstant/General/PrimeWords.lean)

The odd-period hypothesis in the digit-density theorem has a sharp converse on paper. For each odd q with even order of 2, a balanced rational orbit admits sparse digit changes giving a Liouville number of digit density 1/2, exceptionally close to grids of denominator q·2ᴺ. The counterexamples describe the limitation of this input. [Construction and formal targets](transcendence.md#which-denominator-grids-can-digit-density-alone-control)

### A noninteger base with a contracting conjugate

Fix a number field $K$ with a chosen real embedding. Suppose $β$ is
integral, its real image exceeds one, and $|σβ|<1$ at **every** other
embedding into $ℂ$. [These hypotheses](PisotTargets.lean) force
[$K=ℚ(β)$](PisotField.lean). They exclude enlarging the field, for
example taking $β=2$ in $ℚ(√5)$.

For every modulus $q≥1$, enumerate primes coprime to $q$ in order
from index zero. The [weighted reading](external/Pisot.lean#L15-L29)
with powers $β^{-n-1}$ belongs to the embedded field iff its weights on
the units are constant. Weights can be zero or negative. For the
individual class readings $X_u$ the [only relations](PisotRelationTargets.lean)
$a+∑_u w_u X_u=0$ have $w_u=t$ for every $u$ and $a=-t/(β-1)$.
For the actual binary digits starting at prime 3 the reading lies outside
the field. In particular [the golden-ratio reading](external/PisotField.lean)
satisfies $F(1/φ)∉ℚ(√5)$, $φ=(1+√5)/2$. The same exclusion holds
[at each positive reciprocal power](external/PisotPower.lean) using
the actual [complex digit series](PisotPowerTargets.lean). This does not prove
transcendence or change the status of $ρ=F(1/2)$.

The [finite-alphabet argument](Pisot.lean) uses prescribed digits without
a greedy expansion assumption. Clear a common denominator in the
remainder recursion $T_{n+1}=βT_n-w_n$. Geometric bounds at the chosen
embedding and contraction at all others give [finite range](PisotFinite.lean)
by Mathlib's finiteness theorem for bounded algebraic integers.
A long run of a minimum weight would give too many strictly increasing
remainders unless the least remainder is a fixed point. All later
weights then attain that minimum, forcing [constancy](PisotRuns.lean).

Author elaboration through `24ef6de` passed on Lean 4.36.0 for
the 13 portable modules and Lean 4.33.0 for those modules plus
the Shiu adapter and three prime applications. All axiom checks
reported only the standard three. Author incremental stock replay passed
on all 13 and 17 modules respectively. Independent fresh elaboration
and stock replay passed on the same modules, with only the standard
three axioms in 7 and 23 checks respectively. The logs for this review
and the mixed spacing checks are in
`.lake/scratch/pisot-spacing-review.FTXXSo` (session 86364 exited 0).
Run `bash research/check-pisot.sh 4.36`
and `bash research/check-pisot.sh 4.33` with the prepared
[Shiu dependencies](external/check-shiu.sh).

For a numerical check at this base, the first 100 odd primes end at 547. Their partial sum is 759006063933586502299 − 469091545178232170258φ. The geometric bound on the remainder is φ⁻⁹⁹. Comparing both endpoints in ℤ[φ] by squaring gives 1.06777061596673416848 < F(1/φ) < 1.06777061596673416849.

### Negative and complex integer bases

There is a different argument on paper for integer bases B ≤ −2. For a finite rational weight function on the reduced residues, the value of the series at 1/B is rational exactly when the weights are constant. With B a Gaussian integer satisfying |B| > 1 and |B−1| > 1, the same argument applies to weights in ℚ(i) and membership in ℚ(i). In particular it predicts F(i/2) ∉ ℚ(i), since B = −2i qualifies. The targets concern prescribed prime coefficients, which can take arbitrary weights. The digit algorithms for negative bases studied by Ito and Sadahiro give a different way of assigning digits. [Ito and Sadahiro](https://doi.org/10.1515/INTEG.2009.023)

Here is a proof covering both ℤ and ℤ[i]. Shift every weight by one fixed weight, clear the denominators, and divide by the greatest common divisor of the resulting weights. For nonconstant weights this gives integral weights with one zero and greatest common divisor one. If the sum belongs to the fraction field, every normalized tail belongs to one fixed denominator lattice, by the recursion Tₙ₊₁ = BTₙ − wₙ₊₁. The tails are bounded by the convergent geometric series, so they take finitely many values. A run of L occurrences of a single weight v after position N gives

    T_N − v/(B−1) = B⁻ᴸ (T_(N+L) − v/(B−1)).

Arbitrarily long runs therefore give an exact visit to v/(B−1). For every weight these visits occur arbitrarily late, by taking long runs arbitrarily late. Starting from a visit to the fixed point zero, the recursion stays in the integer ring forever. Consequently every v/(B−1) belongs to the integer ring. The nonunit B−1 divides every normalized weight, contradicting their greatest common divisor one. For a constant weight v the value is v/(B−1). Shiu provides the late runs of every reduced residue. An independent Lean implementation can start with the bounded-lattice lemma and the two fixed points for the actual binary series. The Gaussian integers with |B| > 1 and |B−1| = 1 are exactly 2, 1+i and 1−i.

For the original binary digits one can include **every** Gaussian integer B with |B| > 1. Two exact visits to zero enclose a finite word whose polynomial in B vanishes. If the word contains a one, divide out every trailing factor B. The remaining polynomial has constant term one, so its value modulo B is one, contradicting its vanishing. Since zero visits are arbitrarily late and ones recur, such a word must exist. This covers the exceptional bases 1+i and 1−i for the original F, and yields the precise target F(1/B) ∉ ℚ(i) at every such lattice point. The integer analogue already gives irrationality at every −1/b with b ≥ 2. This additional argument uses binary coefficients. For general weights with B−1 a unit the classification remains a separate question.

A stronger consequence at z = i/b concerns the two coordinates separately. For each fixed stride h ≥ 1 and index offset r, the stream d_(hk+r) still has arbitrarily late runs of zeros and of ones of every length. An interval of hL consecutive original indices contains L consecutive indices of each chosen congruence class. The negative-base binary argument therefore applies to each such stream. Index d₁, d₂, … by the exponent of z, so d₁ belongs to the prime three and equals `Real.rokickiDigit 0`. For integer b ≥ 2 the real part of F(i/b) reads d₂, d₄, … in base −b². Its imaginary part is −b times the series reading d₁, d₃, … in that base. Both series begin at power (−b²)⁻¹. Hence both coordinates are irrational on paper. No joint equidistribution assumption about even and odd prime indices enters the argument. The discreteness proof for the whole complex value also works in every imaginary quadratic integer ring for binary digits, since a bounded subset of its denominator lattice is finite and every algebraic integer B with |B| > 1 in that ring is a nonunit.

For every nonempty sample E₀,…,Eₙ₋₁, its mean Mₙ and star discrepancy Dₙ each generate ℚ(ρ). Both are irrational and each is transcendental exactly when ρ is. For A > 1/2, the absolute deviation |Mₙ−1/2| and the discrepancy Dₙ each fail the upper bound O(1/(√n (log n)ᴬ)). Lean 4.36 verifies these statements and the exact three-point value D₃ = 2ρ−1. The finite maximum theorem allows ties. The separate argument for uniqueness of the winning signed candidate at every irrational starting point is on paper. [Finite error samples](../RokickiConstant/General/FiniteErrorSample.lean) · [Numerical certificates](error-and-character-experiments.md#what-a-finite-sample-of-normalized-errors-retains)

For each fixed dyadic threshold, the first-order bias in the conjectured distribution of the original normalized errors is H(t) = −T̃(2t)/4, where T̃ is Kobayashi's Gray Takagi function. Its sup norm 2/15 gives a conditional lower limit for the star discrepancy divided by (log log x)/log x, from the fixed-word conjecture alone. The finite coefficient calculation, its continuous extension and the prime-frequency assumption are distinguished in the [derivation](tail-discrepancy.md).

### Independence of the coordinates that reconstruct the primes

Let ρⱼ be the constant formed by bit j of each odd prime, with ρ₀ = 1 and ρ₁ = ρ. Lean 4.36 proves that the entire countable family is linearly independent over ℚ under the prime-run hypothesis for each modulus 2ᵏ with k ≥ 2. Lean 4.33 verifies the unconditional theorem by supplying Shiu at those moduli. [Unconditional coordinate theorems](external/CoordinateIndependence.lean) Given a finite rational relation, choose k larger than every participating bit index. The primes coprime to 2ᵏ are exactly the odd primes in their original order. The relation thus evaluates a single rational weight on the odd residues modulo 2ᵏ. The checked weight classification forces that weight to be constant. Its sum in base two equals that constant, so a zero relation makes it zero. At the residue 1 one reads off the constant coefficient. At 1+2ʲ one then reads off the coefficient of the jth bit, for each j ≥ 1. In particular at most d−1 of the positive-index coordinates can lie in any given number field of degree d. The checked statement is `Real.linearIndependent_primeBitCoordinate`. The degree bound includes a separate proof that the set being counted is finite. [Coordinate independence](../RokickiConstant/General/CoordinateIndependence.lean) [Prime-bit definitions and reconstruction](../RokickiConstant/General/BitCoordinates.lean) · [Weight classification](external/Shiu.lean)

Lean checks the rational independence of the entire family of bit products, including the empty product. The following spanning and dimension statements for rational residue weights at power-of-two moduli are on paper. For each finite set S of positive bit indices, form the real number whose nth prime digit is the product of its bits in S. For the empty set use the all-ones stream. At level 2ᵏ these squarefree Boolean monomials form a basis of the rational functions on the k−1 free bits. Indeed their matrix, with a row for each set of positions equal to one, has entry 1 exactly when S is contained in that row set. Ordering by size gives a triangular matrix with diagonal ones. Evaluation by the prime series is an injective linear map by the weight theorem. Thus the level spaces have dimension 2ᵏ⁻¹, refine by summing the two lifts of each residue, and their union has this countable basis. The products here are taken between digits at the same position. The ordinary real products of the coordinates are a separate algebraic-independence question.

This gives a sufficient criterion for transcendence of the original ρ. If infinitely many distinct higher coordinates belonged to ℚ(ρ), then ℚ(ρ) would have infinite dimension over ℚ. No such membership has been proved. The countable linear independence itself is compatible with all coordinates being algebraic in different fields.

### The size of a coordinate recovers a prime count

For j ≥ 1 set a = π(2ʲ) and L = π(2ʲ⁺¹) − π(2ʲ), where π counts all primes up to its argument, including 2. The first one of ρⱼ occurs at position a in its one-based binary expansion. Indeed, a−1 odd primes are at most 2ʲ, all have bit j equal to zero, and Bertrand's theorem puts the next prime strictly between 2ʲ and 2ʲ⁺¹. For j = 1 the endpoint 2 itself is omitted from the odd-prime stream. All L primes in this interval have bit j equal to one. Dirichlet's theorem supplies both bits again in the tail. Thus

    2^(−a) < ρⱼ < 2^(1−a),       1 − 2^(−L) < 2^(a−1) ρⱼ < 1.

In particular, π(2ʲ) = 1 + floor(−log₂ ρⱼ). The coordinates decrease strictly from ρ₀ = 1. The prime number theorem gives L ∼ 2ʲ/(j log 2), so ρⱼ / 2^(1−π(2ʲ)) tends to 1 and −j log(ρⱼ)/2ʲ tends to 1 for the natural logarithm. Lean 4.36 proves these statements. For j = 4 the first one is position six, from the prime 17, and all five primes 17, 19, 23, 29, 31 contribute ones. Finite checks through j = 16 agree with the first-position formula. For j = 8 the coordinate begins with 53 zeros followed by at least 43 ones, since π(256) = 54 and π(512) = 97. [Exact bounds and floor identity](../RokickiConstant/General/CoordinateSize.lean) · [Unconditional limits](../RokickiConstantPNT/CoordinateSize.lean)

A further consequence to check concerns the higher prime-bit coordinates at the same cutoff. For fixed B > 0 take a power of two Q comparable with (log X)ᴮ. Koukoulopoulos gives every reduced residue class modulo Q within nearly every window of length H = ⌈Q² X^(1/15+δ)⌉. Its bound for exceptional pairs is O(QX/(log X)ᴬ), so a larger fixed A absorbs Q and restriction to prime starting points. In each good window, all low bit positions 1 through log₂ Q−1 therefore take both values. This suggests simultaneous lower bounds for dyadic approximations to this growing family at the same index. The fixed-coordinate conclusion and uniformity in the bit position are proposed formal targets. [Short-interval input, Theorem 1.3](https://arxiv.org/pdf/1405.6592)

The gap-indicator constant γ has digits equal to the successive gaps of the odd primes modulo four divided by two. It loses one initial bit, which for these primes is known. Lean proves γ irrational and proves binary normality of γ equivalent to binary normality of ρ. A finite second-moment estimate controls the frequency of each individual residue word from upper bounds for longer gap-word frequencies across the same starting positions. Both normality assertions remain open. [Formal equivalence and finite transfer](GapWordNormality.lean) Proving that half the gaps change class would settle all four length-two frequencies. [Proof and proposed formal target](transcendence.md#is-normality-visible-in-the-gaps-alone)

### Reassembling the coordinates gives an Erdős prime series

Erdős asked whether S = ∑ₙ≥₁ pₙ/2ⁿ is irrational, where p₁ = 2. This is problem 251 in Bloom's collection. The odd-prime coordinates give an exact expression for this particular number. With rₙ = pₙ₊₁ and ρⱼ the binary stream for bit j of rₙ,

    S = 1 + (1/2) ∑ⱼ≥₀ 2ʲ ρⱼ.

The first term is 2/2. For every odd prime the sum of its bit values times their place weights is exactly rₙ. All terms are nonnegative, so the two sums can be interchanged. Convergence of the prime-weighted sum follows from pₙ = O(n log(n+1)). [Erdős, *On the irrationality of certain series: problems and results*, p. 103](https://renyi.hu/~p_erdos/1988-22.pdf) · [Problem 251](https://www.erdosproblems.com/251)

Let Sₖ keep the initial term 1 and replace each odd prime by its residue in [0,2ᵏ). The finite-coordinate identity gives S₁ = 3/2 and **S₂ = 3/2 + ρ**. At every k ≥ 2, Sₖ is irrational by the classification of nonconstant rational weights on odd residues. The numbers 1, S₂, S₃, … are rationally linearly independent, since Sₖ₊₁−Sₖ = 2ᵏ⁻¹ρₖ and each finite change of basis is triangular with nonzero diagonal. For a hand check, summing the first 401 primes yields approximately 2.200400138, 3.027751807 and 3.416277343 for the first three nonconstant truncations, and 3.674643966 for S. The same 401-term prime sum agrees exactly, as a dyadic rational, with the sum formed by collecting every bit coordinate in that finite sample.

The truncation error by bit position satisfies the Lean-verified asymptotic S−Sₖ ∼ 2^(k−π(2ᵏ)). Indeed, ρₖ ∼ 2^(1−π(2ᵏ)) by the initial run calculation above. The ratio of successive 2ʲρⱼ tends to zero because π(2ʲ⁺¹)−π(2ʲ) tends to infinity. A positive series whose successive-term ratio tends to zero has tail asymptotic to its first omitted term, here 2ᵏ⁻¹ρₖ. The open arithmetic step is to control rational approximation or carries in the *infinite* weighted sum. The finite-dimensional independence theorem alone does not decide whether S is irrational. Lean 4.36 checks the exact infinite identity, the finite-bit formula, S₂ = 3/2 + ρ, and convergence Sₖ → S. Lean 4.33 also checks the irrationality of every individual Sₖ for k ≥ 2 with the prime-run input discharged. The 4.36 triangular change of basis proves joint rational independence of 1 and all sections from depth two under the prime-run input. The 4.33 adapter closes it unconditionally. [Joint independence](external/ReplacementSectionFamily.lean) Lean 4.36 proves the asymptotic size of the remainder without hypotheses. [Reassembly theorems](../RokickiConstant/General/ErdosPrimeSeries.lean) · [Unconditional finite-section irrationality](external/ErdosPrimeSeries.lean)

A small independently reproducible denominator certificate uses the first 101 primes, ending at 547. Call their weighted partial sum A/D, with D = 2¹⁰¹ and A = 9316329258278604653134747666625. Lean proves 0 < S−A/D ≤ 176432/D using the bound rₙ ≤ 16(n+3)² for the one-based odd primes. Both endpoints lie strictly between 778360816001/211819382558 and 16924636070687/4605789357345. The cross determinant of these fractions is one. For any integer fraction between them with positive denominator, its denominator is at least the sum of theirs, 4,817,608,739,903. The mediant lies inside the certified dyadic interval, so that particular enclosure permits this denominator. The theorem leaves all sufficiently large denominators to investigate. Cook reports a much larger numerical exclusion using more primes. [Kernel-checked certificate](PrimeSeriesCertificate.lean) · [Cook's computation](https://wcook04.github.io/practical-formal-verification/maths/papers/erdos-251-prime-gap-dyadic-series.html)

Two external conditional results give comparison targets for the full prime series. At commit `495dbfee`, Johan Land's Lean declaration `erdos251_conditional` has one explicit uniform prime-tuples hypothesis. Its number is exactly S, including 2/2. The hypothesis gives a power-saving error O(x^(1−ε)) uniformly over nonempty admissible shift sets contained in [0,(log x)²] of size at most (log log x)³, once x is large. A weaker sufficient target in the same development is that future weighted prime gaps take values arbitrarily close to 6 from above. At commit `d2c92e27`, Stefan Ringer's repository reports base-B normality for its prime-position series under a uniform prime-tuples hypothesis. Both cited arguments require uniformity beyond a separate asymptotic for each fixed tuple. These are external conditional results with author-reported builds. This branch has checked Land's endpoint and number in source and the audit entry for Ringer's result. Local reproduction of either external build is pending. A route for milestone 6 is to identify the minimum prime-gap pattern and tail estimates needed by the deterministic implication and test those directly. [Land's conditional endpoint](https://github.com/beetree/math_erdos_251/blob/495dbfee3f947af3fd64b0fd723715ea566c2fb0/Erdos251/Conditional.lean) · [Land's gap criterion](https://github.com/beetree/math_erdos_251/blob/495dbfee3f947af3fd64b0fd723715ea566c2fb0/Erdos251/Main.lean) · [Ringer's project and verification record](https://github.com/StefanRinger/erdos-251/tree/d2c92e2795154b5410f6f534fb9037baed6bc6d5)

For a numerical check of the gap criterion define gₙ = pₙ₊₁−pₙ and Gₙ = ∑ⱼ≥₀ gₙ₊ⱼ/2ʲ⁺¹, with p₀ = 2. The following counts concern starting primes strictly below X. The minimum is taken only over **positive** excesses Gₙ−6. Each last interval shown has width 10⁻¹². All endpoints are computed with integer arithmetic, and an independent local prime enumeration verifies each minimizing witness.

| X | Starting primes | Starting prime giving the minimum | Certified interval for Gₙ−6 | Starts with 0 < Gₙ−6 < 2⁻¹⁵ |
|---:|---:|---:|---|---:|
| 10,000 | 1,229 | 9,199 | (0.005222513238, 0.005222513239) | 0 |
| 100,000 | 9,592 | 44,491 | (0.000326541707, 0.000326541708) | 0 |
| 1,000,000 | 78,498 | 994,559 | (0.000028541846, 0.000028541847) | 1 |
| 10,000,000 | 664,579 | 994,559 | (0.000028541846, 0.000028541847) | 1 |
| 100,000,000 | 5,761,455 | 79,244,741 | (0.000016868224, 0.000016868225) | 2 |
| 200,000,000 | 11,078,937 | 196,447,033 | (0.000004888356, 0.000004888357) | 5 |

There are no starts below 200,000,000 with excess in (0, 2⁻²⁰). At 79,244,741 the first nine gaps are 6, 2, 12, 10, 6, 2, 4, 14, 16. This witness takes a different route to six from Land's sufficient pattern 2, 6, 10, …. To enclose the infinite tail, gₘ₊ⱼ ≤ pₘ₊ⱼ₊₁ ≤ 16(m+j+4)² gives Gₘ ≤ 16((m+4)²+2(m+4)+3) by the first two moments of the geometric weights. The scan reads 192 extra gaps, uses this bound at the far end, and propagates both endpoints backward using Gₙ = (gₙ+Gₙ₊₁)/2 with outward rounding on a 2⁻⁹⁶ grid. It compares every interval against the thresholds and the winning upper endpoint against every competitor's lower endpoint. The independent check sums 192 gaps forward using trial division and bounds the remainder from the final prime. Run `python3 -I -B research/check-gap-tails.py --full` to reproduce every row. These finite comparisons leave the arbitrarily-small-excess hypothesis open. [Reproduction script](check-gap-tails.py) · [Land's precise criterion](https://github.com/beetree/math_erdos_251/blob/495dbfee3f947af3fd64b0fd723715ea566c2fb0/Erdos251/Assembly.lean)

Lean 4.36 verifies a strictly increasing integer sequence that preserves every prime's residue modulo four, encodes exactly the repository’s ρ, and gives a weighted sum of exactly four. Every successive gap is the true prime gap or that gap plus four. Lean also proves that one can preserve every fixed modulus eventually with any prescribed diverging allowance on the displacement. It allows an interval of values for the weighted sum. Lean checks the converse for a bounded displacement. These constructions identify information missing from a proof that uses only congruences and prime growth. [Construction, numerical example and proof](erdos-series-countermodels.md) · [Lean targets](ErdosResidueTargets.lean)

Lean verifies the five individual infinite tails in the table using short local windows, including the strict interval 0.000004888356 < Gₙ−6 < 0.000004888357 at 196,447,033. The 192-gap forward sum gives the narrower numerical enclosure (0.000004888356998, 0.000004888356999). It also excludes every prime start above seven in classes 1, 113 and 199 modulo 210 from the range Gₙ ≤ 6+3/8. The cutoff minima are verified by exhaustive numerical comparison. [Certificates, hand check and reproduction commands](gap-wheel.md)

For every positive modulus W and every start beyond its prime divisors, Lean proves that the actual weighted prime-gap tail exceeds the discounted gap value for the walk visiting all integers coprime to W. Their difference is exactly the convergent discounted sum of the walk values at skipped coprime composites. Such contributions are positive in arbitrarily late prime gaps. The proof bounds every coprime step by W. When the walks agree for L steps, Lean gives the exact remaining difference scaled by 2⁻ᴸ. For fixed W and any a > 1 coprime to W, the surplus is at least 2^(−aW) once the starting prime reaches a and exceeds the prime factors of W. Refining a wheel increases its value weakly, and one reduced odd denominator serves all phases of the same wheel. [Uniform separation](FixedWheelSurplus.lean) · [Reduced denominator](WheelDenominator.lean) For the product of primes below the start p, the first skipped composite is p². With L = π(p²)−π(p) and Δ = Gₙ−f_W(p), the checked bounds are L−7−4log₂p ≤ −log₂Δ ≤ L+1. Lean proves the limit −log₂Δ ∼ p²/(2 log p) using its pinned prime number theorem. The wheel’s reduced denominator remains relevant to rational separation. [Finite bound](PrimorialWheel.lean) · [Sharp logarithmic rate](PrimorialWheelRate.lean) Establishing that starts realize positive excess arbitrarily close to zero remains open. [Formal identity and strict bound](GapWheelIdentity.lean) · [Example at 23 modulo six](gap-wheel.md#how-much-does-sieving-leave-unexplained)

### Mean over consecutive prime-gap blocks

The [short gap test](gap-mean.md#short-gap-test) uses a strictly positive
representative even for a zero residue. The [Lean criterion](GapCarryMeanTargets.lean)
requires a fixed proportional excess over $bN\log N$ on arbitrarily
late shells for **every** integer $b≥1$, allowing the excess and the
sublinear packet depth to depend on $b$. The [scale theorem](GapMeanScale.lean#L28-L38) proves the
implication on Lean 4.36. The prime input remains open. The
[orbit comparison](gap-mean.md#binary-orbit-comparison) separates
finite residues from unknown binary phases. The [threshold bounds](GapTracking.lean)
control the discrepancy at 1/4. The [lower threshold](GapSparseSwitch.lean)
allows a comparison even when an o(N) error would swamp a sparse signal.
The [edit estimate](GapPrimeEdit.lean) bounds how much changing a few
gaps can affect the centered mean.

[Exact reading](GapModelDigits.lean) and [coordinate comparison](GapCoordinate.lean)
give a rational weighted sum of strictly increasing natural numbers
starting at two with the first K bit coordinates exactly preserved,
for any fixed K. With K ≥ 2 this includes ρ. Each higher coordinate
differs from the prime coordinate by a dyadic rational. [All coordinates
together](GapCoordinateRecovery.lean) recover the sequence within the
class with fixed first entry and eventual agreement with primes at each
binary precision. The [sparse construction](gap-sparse-model.md) also
preserves each fixed bounded gap in both directions eventually, changing
only O(N/log H(N)) entries on [N,2N) for a suitable diverging displacement
ceiling H. The [full interval](GapSparseModel.lean)
and [joint corollary](GapJoint.lean) have author Lean 4.36 proofs at
`7343525`. One sequence preserves all requested coordinates and ρ,
has rational sum q greater than S with non-dyadic difference, and changes
infinitely many entries and higher coordinates. Run
`bash research/check-gap-sparse-model.sh` for the 41 modules and sixteen
axiom checks. Independent review passed on paper and in Lean.
Stock replay covers all 41 modules, 36 freshly checked and five
identical to the independent `e22169a` run. All sixteen axiom
checks reported only the standard three.

Run `bash research/check-gap-mean.sh` on the prepared 4.36 checkout
for the 23 modules and twelve axiom checks. Independent fresh elaboration and stock
kernel replay passed for all 23 modules at `e22169a`, including all twelve
listed axiom checks with only the three standard axioms.
The included `python3 -I -B research/check-gap-mean.py` independently
reproduced both rational controls and 84 finite comparisons. At
$N=262144$, $L=17$, $b=1$ the residue sum is $17218587856$.

### One future gap and matching packets

The [uncapped test](gap-prediction.md#one-future-gap) charges a
class-specific price and a surcharge for each half-gap above that price.
One minimum above the shell budget excludes every reduced denominator
through B. The [proof](GapThreshold.lean) and [exact capacity
comparison](GapForecastWrap.lean) use the extended positive residue.
The [pair certificate](GapPairFixture.lean) checks two open lower
endpoints and excludes through 41 by kernel reduction.
Author elaboration at `ad94dda` passed on Lean 4.36 with only the
three standard axioms for all ten endpoints. Run
`bash research/check-gap-prediction.sh` for 21 modules and the CLI.
Independent stock replay and the finite CLI checks passed at
`5cdde6b` as part of the combined audit below. The [finite shell checks](gap-prediction.md#checks)
at `b0ba5d9` exclude through 173 at $N=262144,L=12$ with one future
gap, using a separate upper bound on the shell budget. The required
[conditional spread](gap-prediction.md#where-prime-information-is-missing)
over preceding residues remains open.

### One weighted count of future primes

For every positive shift $h$ at every sufficiently large prime cutoff
$X$, the [uniform pair bound](PrimePairUniform.lean) costs
$O(X\sum_{d∣h}d^{-1/2}/\log^2 X)$ with a common constant. Averaging
this [divisor loss](PrimePairLoss.lean) proves [positive mean deviation](PrimePairBand.lean#L114-L134)
of the actual gaps from $\log N$ on every sufficiently late index
shell. Together with the [finite recurrence](GapIntensity.lean), this
gives an [irrationality criterion](PrimePairBand.lean#L136-L144)
requiring only a weighted count upper bound. The [centered Mangoldt
estimate](GapMangoldtTargets.lean) suffices by [direct comparison](GapMangoldt.lean).
The upper estimate remains open. [Quantifiers, controls and hand check](gap-intensity.md)

Author elaboration passed at `8bbd187` on Lean 4.36, including the
three direct callers of the generalized sieve. All twelve listed
endpoints had only the three standard axioms. The independent
Lean 4.36 stock audit at `5cdde6b` covered 52 modules for this and
the preceding section, with 42 fresh replays and ten identical files
carried over from prior checks. All 22 endpoints used only the three
standard axioms and both command-line tests passed.

At `63f15ad` the [uniform triple estimate](PrimeTripleUniform.lean) and
[second moment](PrimeTripleMoment.lean) give $F^2≤CNW$ for every
depth $L≤N$ and all large $N$. This proves the desired count upper
bound on subsequences with $W=o(N)$. Whether such subsequences
exist for every required multiplier and power is open. Author Lean
4.36 elaboration passed with the same three axioms. Run
`bash research/check-gap-intensity.sh` for 142 modules, 69 axiom checks and
`python3 -I -B research/check-gap-intensity.py` for the finite
checks alone. At `63f15ad` six additional triple modules passed
fresh independent stock replay. All four additional axiom checks
reported only the three standard axioms.

The [factorial moment](PrimeTripleMoment.lean) at `e3a7bec` bounds
$∑ M_i(a)(M_i(a)-1)$ by $CN(a/\log N)^2$ for all $a≥0$, $L≤N$
and all large $N$. The [small-tail estimate](GapSmallTail.lean)
bounds the number of $G_{i+L}≤y$ by $8CN(y/\log N)^2$ uniformly in
$y≥0$. Author Lean 4.36 elaboration passed with all eighteen standard
axiom checks.

For each fixed positive $b$ the [logarithmic-scale equivalence](GapLogEquivalence.lean)
at `d0e8ce9` identifies positive upper binary-switch frequency of $bS$
with a successful raw mean test on arbitrarily late shells at
$A b\log N≤2^L≤2A b\log N$ for some fixed $A>0$ and fixed
positive excess. The [uniform comparison](GapLogScaleTargets.lean)
uses the quadratic small-tail estimate. All twenty axiom checks
passed author elaboration on 4.36.
[Sharpness for substitutes](gap-mean.md#the-logarithmic-factor-can-be-attained-by-a-sparse-model)
is on paper. The prime switch frequency remains open.

The [moving tuple sieve](PrimeMovingTuple.lean) at `14d61c7` has no
diameter restriction. For fixed cardinality $r>0$, multiply $O_r(X/\log^r X)$
by $V_3(d)=∑_{e∣d}e^{-3/4}$ for each distinct positive difference $d$.
[Large divisor factors](PrimeDifferenceCutoff.lean) occur at most
$O(NH/(R\log N))$ times among prime anchors below $p_{3N}$ followed by
a prime at some distance $d≤H$ with $V_3(d)>R>0$. Author Lean 4.36
elaboration passed with 22 standard axiom reports.

For each fixed $h>0$ the [packet theorem](GapPacketThin.lean)
at `712034e` bounds the mass of **any** $o(\log N)$ integer values of
$∑_{j<h}2^{h-1-j}g_{i+j}$ by $o(N)$ on $N≤i<2N$.
The [quantifiers](GapThinTargets.lean) allow choosing the set after
seeing the primes. Author Lean 4.36 elaboration passed all 23 standard
axiom checks.

The [moving-center bound](GapMovingTail.lean) at `ec4ee6c` excludes
positive shell density in any interval of width $o(\log N)$ for $G_i$.
A [close pair](GapPacketPairs.lean) restricts an integer packet.
Author Lean 4.36 elaboration passed all 24 standard axiom checks.

The [cover bound](GapMovingCover.lean) at `b4d2b89` is uniform
in $m$ centers and common radius $r≥0$. For every fixed $k≥1$ and
$ε>0$ some $c>0$ makes $m^{k+1}(r+1)^k≤c(\log N)^k$ sufficient for
at most $εN$ visits for all large $N$. The [dimension bound](GapCoverDimension.lean)
allows $m≤δ^{-s}$ at $r=δ\log N≥1$ for every $s<1$ and sufficiently
small $δ$. Neither absolute continuity nor fractional dispersion follows.
All 26 standard axiom checks passed author 4.36 elaboration.

For a uniform index $N≤i<2N$, let $H$ denote [empirical Shannon entropy](GapEntropyTargets.lean)
in nats. The [entropy theorem](GapEntropy.lean) at `aaedf17` proves
$H(⌊G_i/w_N⌋)∼\log(\log N/w_N)$ whenever $w_N≥1$ eventually and
$w_N=o(\log N)$. In particular $H(⌊G_i⌋)∼\log\log N$.
Author 4.36 elaboration passed all 28 standard axiom checks.

Fresh independent Lean 4.36 stock replay passed the `712034e` baseline
and affected callers through `AveragedRace` (110 modules including
the 74-module launcher), the 13-module extension at `b4d2b89`, then
the five entropy modules at `aaedf17`. The combined 28 axiom queries
reported only the three standard axioms.

Write $Y_i=⌊G_i⌋$. At `6bf9e1b`, $Y_i\bmod2$ is the [binary digit](GapTailParity.lean)
at one-based position $i≥2$ of $S$. For $i≥1$, $g_i=2Y_i-2⌊Y_{i+1}/2⌋$
[recovers every odd prime and $ρ$](GapTailDecode.lean) starting at 3.
Rationality would imply, for some fixed positive $t$,
$H(Y_i\mid i\bmod t)≤\log\log N+1-\log2+o(1)$.
The [criterion](GapEntropyPhase.lean) asks for every $t≥1$ to beat this
bound by a fixed positive margin depending on $t$ on arbitrarily late
shells. This additive lower estimate is open. All 32 standard axiom
checks passed author 4.36 elaboration. Independent stock replay at `6bf9e1b`
passed all six added modules and 32 standard axiom queries.

For every fixed $k≥1$, form $Y_i,…,Y_{i+k-1}$ with $N≤i<2N$
and no wraparound. The [block entropy theorem](GapBlockEntropy.lean)
at `8465977` gives $H(Y_i,…,Y_{i+k-1})/\log\log N→k$.
The [finite product comparison](GapProductCost.lean) uses a common
empirical reference sample without assuming independence. The
[tuple bound](GapWordFiber.lean) controls each word on good starts.
Author elaboration and independent 4.36 stock replay passed all six
added modules and 34 standard axiom checks.

Let $n_{ry}$ count starts with $i≡r\pmod t$ and $Y_i=y$, and $n_r=∑_y n_{ry}$.
The [conditional collision probability](GapPhaseCollisionTargets.lean)
is $C_t(N)=N^{-1}∑_{r:n_r>0}∑_y n_{ry}^2/n_r$, with replacement.
At `370f070`, [the strict gap](GapCollisionGain.lean) gives some $η>0$
such that rationality implies, for some fixed $t≥1$ and all large $N$,
$(\log N)C_t(N)≥8/9+η$. Thus $\liminf_N(\log N)C_t(N)≤8/9$
for every fixed $t≥1$ suffices. This upper estimate is open. A
[shifted tent](GapCollisionTent.lean) uses the quadratic small-tail bound
to include equality. The five added modules and 37 standard axiom
checks passed independent 4.36 stock replay.

At `a507da8`, the [single moving test](GapMovingPhase.lean)
takes $t=T_N=(⌊\log_2⌊\log_2 N⌋⌋)!$. Every fixed $t$ divides $T_N$
eventually and $T_N^3≤N$ eventually. [Refining a phase](GapCollisionRefinement.lean)
only increases collisions. Thus $\liminf_N(\log N)C_{T_N}(N)≤8/9$
suffices. The [equivalent diagonal test](GapAdaptivePhaseTargets.lean)
for the fixed family allows choosing shells where $k!$ may lag behind $T_N$.
The converse for the explicit schedule is not claimed.
The five additional modules and 41 standard axiom queries passed
independent 4.36 stock replay.

The [finite packet criterion](GapPacketCollisionTargets.lean#L13-L38)
at `b5c001b` uses $m=1+⌊\log_2⌊\log_2 N⌋⌋$, $B=2^m$, $L=4m$,
$t=T_N=(m-1)!$ and $\widehat Y_i=⌊(A_{i,L}+B^3)/B^4⌋$ for
$A_{i,L}=∑_{j<L}2^{L-1-j}g_{i+j}$. Draw a uniform index in $[N,2N)$
and a second with replacement uniformly in its phase. Write $\widehat C_N$
for the probability of equal packet labels. The [Lean theorem](GapPacketCollision.lean#L51-L67)
needs **for every $ε>0$, arbitrarily late shells with
$(\log N)\widehat C_N≤8/9+ε$**. This is open. Under rationality
the [scaled discrepancy](GapPacketCollision.lean#L17-L49) is eventually
at most $4/\log N$. No unconditional comparison is claimed.
All 46 axiom checks passed author elaboration. Independent Lean 4.36
stock replay passed the five final modules and all 46 queries reported
only the three standard axioms. The staged replays through `b5c001b`
cover all 115 launcher modules at that pin and
36 additional modules through `AveragedRace`. Both numerical scripts
passed independent checks.

Run `python3 -I -B research/check-gap-entropy.py` for [finite checks](check-gap-entropy.py)
at `b5c001b`. At $N=262144$, $L=20$, $t=24$, the prime data give
$(\log N)\widehat C_N=0.583745…$ versus $0.910120…$ for the rational control
with [sum $9/2$](gap-intensity.md#finite-collision-control). True integer tails give $0.583813…$ and $0.910120…$.
The decoder, integer enclosures and entropy samples are numerical checks
only. No finite comparison settles the liminf.

At `6965d7b`, put $s_i=A_{i-L,L}\bmod 2^L$ for terminal indices
$N≤i<2N$, $2L≤N$. Within each $T_N$-phase, rationality would
[determine](GapSignaturePhase.lean) every such $s_i$ from $⌊Y_i/2⌋$
eventually. [Signature collision](GapSignatureCollision.lean) at most
$(8/9+ε)/\log N$ for every $ε>0$ on arbitrarily late shells therefore
suffices. This [implies](GapSignatureCompare.lean) the weaker
[rank hypothesis](GapSignatureTargets.lean) that the optimal average
zero-based rank reaches $(1/2-ε)\log N$ on arbitrarily late shells.
Both allow choosing $L$ on each shell. Both are open. Under rationality,
[rotating the smallest ranks](GapSignatureRank.lean) using the quadratic
small-tail bound gives strict saving below $1/2$. Author 4.36 elaboration
and the entropy CLI passed. See the independent audit below.

The [single short statistic](GapRankTargets.lean#L13-L30) at `185bd42`
uses $L=m+1$ and $U_N=T_{⌊\log_2 N⌋}$. Let $R_N$ be the minimum average
zero-based rank for $s_i$, coding separately within each $U_N$-phase.
For every fixed $s<1$, [eventually](GapRankLower.lean#L83)
$R_N≥(\log N)^s$ unconditionally. The [even alphabet](GapRankCeiling.lean#L27)
at `a3536a6` gives $R_N≤2^L/4-1/2≤\log N/\log 2$ for all large $N$.
The [sufficient condition](GapRankScale.lean#L49) for irrationality,
$\limsup R_N/\log N≥1/2$, is open. Author Lean 4.36 elaboration passed
all 56 standard axiom checks at `a3536a6`.
Run `python3 -I -B research/check-gap-entropy.py` for the
[short rank sample and controls](gap-intensity.md#past-signature-rank).

At `ae5a8b8`, the [minimum is attained](GapRankMinimum.lean) and
the exact [statements](GapRankMinimumTargets.lean) give
$\log R_N/\log\log N→1$ unconditionally and the implication from
$\limsup R_N/\log N≥1/2$. The author stock replay at `185bd42`
covered twenty modules with 54 axiom checks, followed by four modules
and 59 checks at `ae5a8b8`. All reported only the standard three axioms.

At `e879e65`, the [packing bound](GapRankWord.lean) holds for every
stride. Write $k=h+1$ for the number of letters. The [second moment
criterion](GapRankMoment.lean#L51) asks for some $c>e/2$ and arbitrarily
large fixed $h$, each with arbitrarily large $N$ and
$(c\log N)^kU_N∑_{r,w}n_{r,w}^2≤N^2$ for stride two. This is open.
The [consecutive obstruction](GapRankFixed.lean#L22) proves the opposite
at stride one even for arbitrary fixed $c>0$ and any fixed positive
multiple of $N^2$. The [local two-step construction](GapRankLocal.lean#L27)
preserves coprimality alone. [Exact definitions, boundary and finite checks](gap-intensity.md#fixed-signature-words)
include `python3 -I -B research/check-gap-rank-words.py`.
Author Lean 4.36 elaboration and all 69 standard axiom checks passed.
The independent Lean 4.36 audit at `e879e65` passed all 142 modules.
Fresh strict elaboration and stock kernel replay covered 29 modules
including `GapCollisionEdit` and the dependent `GapPacketCollision`.
The other 113 matched the independently closed `b5c001b` baseline
in both sources and imports. All 69 endpoint queries reported only
`propext`, `Classical.choice` and `Quot.sound`. All three CLIs passed.
The review of `efde561` checked ties, the order of the two limits
and the coprimality scope. The local construction permits composites.

The [untagged criterion](GapRawStrideTargets.lean) at `d63b42b`
removes the phase tag from the data. Put $x=\log N$. For every
$ε>0$ and $0<c<e/2$, seek arbitrarily large fixed $h$, each with
arbitrarily late $N$, some $2L≤N$ and a subset of at least $(1−ε)N$
starts in $[N,2N−2h)$ such that
$(cx)^{h+1}∑_w n_w^2≤N^2$. Count raw words of $h+1$ preceding
$L$-gap signatures at stride two, including self-pairs.
[The proof](GapRawStride.lean) fixes a single period $t$ under
rationality, uses the strict rank saving to choose $a<1/2$ and
$ea<c<e/2$, then absorbs $t(ea/c)^{h+1}$. No bound on $t$ is needed.
[Cauchy–Schwarz](GapTrimCriterion.lean) bounds the raw sum by
$U_N$ times the tagged sum on the same starts.

**Proved range.** At `4fa7b43` and `cc76cf4`, for every fixed
stride $d≥1$, length $k=h+1$ and $s<k$, any $x^s$ words cover
$o(N)$ starts, [uniformly](GapWordSpread.lean) for $L≤N$ and
$2^L≥x$. For every $ε>0$, all sufficiently late $N$ admit at least
$(1−ε)N$ starts in $[N,2N−dh)$ at the short rank depth with
$x^s∑_w n_w^2≤N^2$ [without tags](GapRawTrimTargets.lean) and
$x^s U_N∑_{r,w} n_{r,w}^2≤N^2$ [with tags](GapWordTrim.lean).
The missing step is the **critical exponent and constant**. The
subcritical result holds even at stride one. Author Lean 4.36 strict
elaboration passed through `cc76cf4` including the generic packing
change and its callers. Author stock replay at `4fa7b43` passed
seven modules and three standard axiom checks. The nine-module
author replay at `d63b42b` passed through `rawStrideCriterion_proof`,
including callers of the phase packing lemma.

At `5867afb` the [conditional two-gap test](GapInnovationTargets.lean)
suffices for the [raw moment](GapInnovation.lean).
At step $j=0,…,h$, group retained starts by their first $j$ labels.
For the empty prefix only, subdivide once by the label two indices
before the start. Within a group let $p$ be the empirical distribution
of $n=2g+g'$ for the two gaps leading to the next label. Let $q$ be
the reference law from independent even geometric gaps of mean $x$.
Seek average $∑_n p(n)^2/q(n)≤5/4$, weighting prefixes by squared
size and the initial subdivisions by visits. Use one common retained
set at all steps. At $x≥200$ and $(1−2/x)^{2^{L−2}}≤1/16$, $L≥2$,
[folded reference mass](GapFoldResidue.lean) is at most $0.58/x$
per residue. [Weighted Cauchy](GapInnovationStep.lean) yields a
collision factor at most $0.725/x$ per step. The empirical bound is
**open**. Author Lean 4.36 strict elaboration and stock replay passed
through `5867afb`, including the raw–tagged comparison and all six
two-gap modules. All seven endpoint queries in this delta used only
the standard three axioms.

At `644a657`, [posterior_model](GapWheelBudget.lean) gives a **finite
benchmark** for every fixed odd squarefree wheel $W$, $x≥300W$ and
all sufficiently large finite truncations. The [wheel weights](GapWheelTilt.lean)
model two fresh independent uniform nonzero residues at each prime.
Their normalized squared mass is at most $6/5$ even after mixing
over arbitrary posteriors of the exceptional classes. A [positive
lift](GapWheelPosterior.lean) realizes both residues. The resulting
innovation law has cost at most $5/4$. This verifies a single
conditional distribution, with no assumption that real prime
residues follow the model. See [the distinction and exact samples](gap-intensity.md#the-empirical-two-gap-test)
and run `python3 -I -B research/check-gap-innovation.py` at `f69c589`.
At `644a657` the launcher `bash research/check-gap-intensity.sh` covers
168 modules and 90 queries. Author strict elaboration and stock replay passed
all seven benchmark modules at `644a657`. Of the nine new queries,
`modelValue_inj` used only `propext` and `Quot.sound`. The other eight
used those plus `Classical.choice`.

Independent Lean 4.36 replay passed through `644a657`.
At `5867afb` the reviewer ran fresh strict and stock checks on 25
modules, matched 136 previously verified modules, checked all 81
axiom queries and matched the three launcher CLIs to the passing
`e879e65` files. At `644a657` the seven fresh wheel modules and
161 matched modules covered the full launcher. All 90 axiom queries
used only the standard set, with the two-axiom exception above.
Both jobs exited 0. The standalone `f69c589` CLI separately exited 0
and reproduced all rows including the 256800 retained prime starts.
The reviewer also checked the `77577e9` folded-peak note on paper.
The empirical input remains open.

The [Shannon criterion](GapWordShannonTargets.lean) at `d26651d`
follows from the raw collision input. Under rationality there are
$B$ and $η>0$ such that on all late shells every retained nonempty
sample of $m$ starts has word entropy in nats [bounded](GapWordShannon.lean)
by $B+k(1−η+\log(N\log N/(2m)))$ for $k$ signatures at any
stride with $2L≤N$. One shared period costs $B$ once. It suffices
to approach $1+\log(N\log N/(2m))$ from below per letter for
arbitrarily large lengths on arbitrarily late shells. The retained
fraction can be chosen with the data.

[Conditioning](GapPredictive.lean) on the label two indices before
the word gives exactly the same entropy for the word and for its
sequence of two-gap innovations modulo $2^L$. The [unmodded
test](GapUnfoldedTargets.lean) at `0229019` uses only consecutive
$2g_i+g_{i+1}$ with $i$ advancing by two. The gap pairs are disjoint
and consecutive prime triples share one endpoint. For $k$ pairs
the test charges $k+1$ letters and uses starts in $[N,2N−2k)$.
[The proof](GapUnfolded.lean) takes $L=⌊N/2⌋$ internally to recover
each pair value exactly. The entropy lower bounds required for
irrationality are open.

For the full $N−2k$ starts write $H_k$ for the [pair-word entropy](GapPairRateTargets.lean)
in nats and $ℓ=\log\log N$. At `5510a76` [both bounds](GapPairRate.lean)
hold for actual primes. For each fixed $k>0$, $H_k/ℓ→k$. The
[lower bound](GapPairLower.lean) uses the subcritical moment theorem
and pays for one initial label to decode the entire signature word.
Uniformly for all late $N$ and all $k$ with $2k<N$,
$(N−2k)H_k≤kN(ℓ+1+\log(3/2)−η)$ for some $η>0$.
The [mean of the half-values](GapPairScale.lean) is asymptotic to
$(3/2)\log N$. The sieve bounds the fraction below $c\log N$ by
$O(c^2)$, allowing a [rank permutation](GapPairRanks.lean)
that strictly improves the geometric upper bound.

At `0d5af76` the [actual additive bound](GapPairAdditive.lean) is
$H_k≥kℓ−B_k$ for each fixed $k$ and all sufficiently large $N$.
Write $D=k+2(2k+1)^2$. The [small-set estimate](GapPairSmallSets.lean)
gives one $C_k≥1$ such that for all late shells, every $u≥1$ and
every finite set $S$ of words, at most
$N/u+|S|C_ku^D N/(\log N)^k$ starts in $[N,2N)$ give words in $S$.
The [span and divisor cutoffs](GapPairScales.lean) leave at most
$N/u$ exceptional starts. Each fixed word leaves [only k free
offsets](GapPairLifts.lean). [Summing dyadic tails](GapInformationLayers.lean)
gives $B_k=\log C_k+8(D+1)\log 2$ on the actual $N−2k$ starts.
Author strict and stock Lean 4.36 checks passed for all six new
modules, the exposed `primeOffset_sum` and its two wheel callers.
The five new queries use only standard axioms.

At `499d9b5` the [tuple sieve](PrimeMovingTuple.lean) exposes
`variable_tuple_bound` before fixing dimension or level.
The isolated public declaration passed strict and stock Lean 4.36
checks with only standard axioms. The downstream refresh covers
44 affected modules of `bash research/check-gap-intensity.sh` on
4.36 plus the 4.33 `bash research/check-prime-lag.sh --power`
chain. Both author refreshes passed. The 4.36 job checked all
44 affected modules, 112 queries including the wrapper and four
launcher CLIs. The 4.36 independent refresh is included below.

The [variable-dimensional sieve](PrimeTupleVariable.lean) at `8b7634a`
counts prime anchors $n<X$ with $n+t$ prime for $r$ distinct
nonnegative shifts $t$. The translated primes may exceed $X$.
The upper bound is
$e^{128r^6} X (\log X)^{-r}\prod_{d>0}\mathrm{tripleLoss}(d)$.
Here $d$ runs over distinct positive differences, $X>1$, $r>0$,
and $r\log\log X≤(\log X)/2$. The shifts have no diameter limit.
[Counting positive differences](GapPairOrdered.lean) once per
unordered pair improves the above exponent to $D=k+2k(2k+1)$.
The [uniform spread estimate](GapPairSmallSets.lean) uses
$C_k=6e^{128(2k+1)^6}(2B(2k+1))^D$ for one absolute $B≥1$,
simultaneously for $2k≤N$ and $2k+1≤3ℓ$ on all late shells.

At `8dbf4a9` the [polynomial loss](GapPairPolynomial.lean) is
$H_k≥kℓ−(100000+42B)k^6$ simultaneously for $1≤k≤ℓ$.
The [entropy ratio](GapPairGrowing.lean) $H_k/(kℓ)$ tends to one
uniformly for $1≤k≤ℓ^{1/6}$, and along every eventually positive
sequence with $k^5=o(ℓ)$. All [statements](GapPairGrowingTargets.lean)
passed strict author Lean 4.36 elaboration and stock replay.
The 10-module addendum to the wrapper refresh exited 0. Of 119
queries, 118 use exactly `propext`, `Classical.choice`, `Quot.sound`
and `modelValue_inj` omits choice. Independent Lean 4.36 verification
passed at `8dbf4a9` with 56 fresh strict and stock replays, 141
verified unchanged modules and all 119 standard-only reports.
All four CLI trees including helpers matched the passing `5510a76`
files. The review confirmed the retained length requirements and
the growing-length ratio.

The leading loss comes from using only one progression modulo
$(2r^2+r^4)!$ for the harmonic mass and then raising to power $r$.
At `defb7a0` the [short-tuple theorem](PrimeShortTuple.lean)
instead bounds the same count by $(320rB)^r X/(\log X)^r$ under
the preceding size condition and $B≥2r^2$, provided the product
of the distinct positive differences has at most $B/2$ distinct
prime divisors. [Removing primes through B](PrimeFactorialMass.lean)
keeps at least $1/B$ of logarithmic mass. All remaining factors of
the differences cost [at most half](PrimeDifferenceMass.lean).
The [finite denominator](PrimeShortDenominator.lean) uses squarefree
ordered factorizations. Author Lean 4.36 strict and stock checks
passed for all six modules with four standard-only reports.

At `0e47f60` the [finite bound](GapPairFinite.lean) applies for
$N>1$, $ℓ=\log\log N≥200$ and $p_{3N}≤6N\log N$. For any
$L≥ℓ$, $1≤k≤L^2$ and any retained set of at least $N/2$ starts
in $[N,2N)$, the pair entropy is at least $k(ℓ−38\log L)$.
The last observed prime may lie beyond the shell. When this lower
bound is positive the [difference budget](GapShortBudget.lean)
$B=⌊L^6⌋$ suffices for spans up to $L^4\log N$. At most $24/L^2$
of retained starts exceed this span. Each word on the remaining
starts has [count at most](GapShortAtoms.lean)
$N L^{36k}/(\log N)^k$.

On the exact $N−2k$ starts, [the same bound](GapPairExtended.lean)
holds on all late shells simultaneously in $L,k$. Only a nonpositive
right side is possible if $2k≥N$, in which case the defined entropy
is zero. Taking $L=ℓ$ proves the [requested range](GapPairLongTargets.lean)
through $k≤ℓ^2$. For every fixed $0<α<1/19$, all late shells have
$4k≤N$ and $H_k≥k(1−19α)ℓ$ uniformly for $1≤k≤(\log N)^α$.
Thus [the ratio](GapPairExtendedTargets.lean) tends to one along
every eventually positive sequence with $\log k=o(ℓ)$.
At `0e47f60` author strict Lean 4.36 elaboration and stock replay
passed for all twelve additions to the verified `8dbf4a9` modules.
Of 133 reports, 132 use the standard three axioms and
`modelValue_inj` omits choice. Independent Lean 4.36 verification
at `12a7334` includes the title correction in
[the target file](GapPairLongTargets.lean). All twelve additions
passed fresh strict elaboration and stock replay, 197 modules matched
the verified baseline and all 133 reports used only standard axioms.
Seven source and helper hashes matched the four passing CLI trees.
Run `bash research/check-gap-intensity.sh` for all 209 modules,
133 queries and four CLIs.

For full retention the sufficient lower target is
$H_k≥(k+1)(ℓ+1−\log 2+\log(N/(N−2k))−ε)$ for each $ε>0$
and arbitrarily large $k$ on arbitrarily late shells. The difference
between the upper and target additive constants per letter is
$\log 3−η$ before charging the extra letter. The fixed-length
limit alone supplies no additive lower constant. Taking $ℓ=o(k)$
would make the extra cost per pair vanish. For $k∼cℓ$ with $c>0$,
the target per pair is $ℓ+1−\log 2+1/c−ε+o(1)$. The proved
$ℓ−38\log ℓ$ reaches these lengths but lacks additive precision.
The elementary constraint
$H_k≤\log(N−2k)$ limits candidate lengths to $O(\log N/ℓ)$.

**Sharp edit rate for intervals of targets.** At `337026f`, for every
fixed $M≥1$ and prefix length $N$, the [interval theorem](GapLiftCritical.lean)
gives $a<b$ such that each $y∈[a,b]$ is $\sum_{i≥0} x_i/2^{i+1}$
for strictly increasing natural numbers with $x_i=p_i$ for $i<N$,
$x_i≡p_i\pmod M$, $x_i≥p_i$ and eventually $x_i−p_i≤\log i$.
For $E_n=\#\{n≤i<2n:x_i≠p_i\}$ the [same sequence](GapLiftCriticalTargets.lean)
satisfies $E_n\log\log n≤cn$ eventually for every $c>\log 2$.
This gives a limsup bound and leaves the eventual cap at equality open.
With modulus $4M$, prefix length at least one and a rational target
in the interval, the [rational replacement](GapLiftSharp.lean)
has $x_0=2$ and preserves every bit of the
[original reading](GapModelDigits.lean). Its entries need not be prime.

For a common finite offset set $D_n⊆[0,n]$, at most
$|D_n|(E_n+E_{2n})$ shell starts have even one differing observation.
Thus [offset agreement](GapLiftOffsets.lean) holds outside $o(n)$ starts
for $|D_n|=o(\log\log n)$. This controls bounded empirical tests with
arbitrary such offsets varying by shell. It leaves exceptional starts
and additive entropy errors uncontrolled.

The [converse](GapLiftConverse.lean) covers every natural-valued
sequence with eventual $|x_i−p_i|≤A\log i$ for some $A>0$.
No monotonicity or congruence assumption is needed.
The [shell count](GapLiftShell.lean) for rate $c$ is at most
$\exp((c+o(1))n)$, while the [tail error](GapLiftCover.lean)
relative to the prime sum is at most $A(n+1)2^{-n}$. Thus a single
Lebesgue-null exceptional set suffices for the [lower bound](GapLiftSharpTargets.lean).
Outside it, every realization has $\limsup E_n\log\log n/n≥\log 2$.
The bound is sharp for almost every target in the constructed interval.
It supplies no lower bound for a prescribed rational target.

For a local check, $p_{59},…,p_{62}=281,283,293,307$. With $M=2$ the
[baseline](GapLiftBase.lean) started at 281 is $281,287,293,307$.
Take a local displacement bound 4 and width two. Gap 10 fails the
strict cutoff $4+2·2^2=12$, so take the first bit alone. Gap 14
succeeds. Bits 111 add $2,0,6$ to the first three baseline entries,
the same weighted sum as $2,2,2$. This checks the fallback and the
[compression](GapLiftPlan.lean) on a finite segment.
At `337026f` author strict elaboration and stock replay passed
on Lean 4.36 for all 18 additions. All 155 axiom queries reported
only standard axioms. The remaining 209 modules from `12a7334` and
16 from `7343525` matched exactly. Run
`bash research/check-gap-intensity.sh` for 243 modules and four CLIs.
Independent Lean 4.36 verification at `337026f` passed on all 18 fresh
modules through `GapLiftSharp` with strict elaboration and stock replay,
plus 225 unchanged modules matched to their verified baselines. The 155
reports use only standard axioms, with `modelValue_inj` omitting choice.
Seven source and helper hashes matched all four previously passing CLI
trees. The independent check reproduced the local output 283,287,299,307.

**How often are replacements composite?** At `e6178cf` the
[critical rational construction](GapLiftComposite.lean) chooses a
rational $q>S$ with $q−S$ non-dyadic and preserves the full reading
modulo four. It gives infinitely many $p_i<x_i<p_{i+1}$, since a last
edit before agreement [falls inside the prime gap](GapLiftBetween.lean).
A successful block can compress only at the terminal index, where
$x_i<p_{i+1}$. Baseline and retry displacements are bounded by a fixed
constant $B$. Hence a changed prime value needs $p_{i+1}≤x_i≤p_i+B$.
The [pair sieve](GapLiftSieve.lean) bounds their number by $Cn/\log n$.
For [the constructed interval](GapLiftTypicalTargets.lean), every
output realizing a typical target has normalized composite count
[of limsup $\log 2$](GapLiftTypical.lean). This lower bound leaves
individual rational targets open. A lower bound on composite counts
for arbitrary increasing replacements with sublinear edits might
follow by encoding the changed prime positions and their increasing
values as two sparse subsets. That extension remains open.

Author strict elaboration and stock replay passed in Lean 4.36 for
seven affected modules. All 165 queries used only standard axioms.
At `e6178cf` independent Lean 4.36 verification passed with seven
fresh strict and stock replays, 241 modules matched to `337026f`
and five to `7343525`. All 165 reports used only standard axioms.
Seven hashes matched four passing CLI trees. The review confirmed
the finite control and the distinction between individual rational
and typical targets.

**One replacement for all fixed moduli.** At `5ece7f4`,
[one construction](GapLiftWheel.lean) gives a nondegenerate interval
at prescribed modulus $M≥1$ and prefix length $N$. Each target has a
single strictly increasing replacement $x$ with $x_i=p_i$ for $i<N$,
$x_i≡p_i\pmod M$ for all $i$, and $x_i≡p_i\pmod m$ eventually
for each $m≥1$. The cutoff may depend on $m$. It has
$0≤x_i−p_i=o(\log i/\log\log i)$ at late indices and the same
$\limsup E_n\log\log n/n≤\log 2$. Changed prime-valued entries
number $o(n/\log\log n)$ per shell. The sharper fixed-modulus
$O(n/\log n)$ bound is not asserted here.

[Stage boundaries](GapLiftSeam.lean) finish an old block at an
unchanged next baseline. Factorial moduli increase only after the
next displacement bound holds. [Exact sums](GapLiftStitch.lean)
agree at every boundary. Across all stages together, full blocks
remain [separated](GapLiftCharge.lean) and
[short gaps](GapLiftChargeRate.lean) absorb the exceptional edits.
For any $M,K,N$ the [rational specialization](GapLiftWheelTargets.lean)
fixes $p_0$ through $p_N$ and achieves a rational total $q>S$ with
$q−S$ not dyadic. It preserves the complete original reading $ρ$ and
the first $K$ bit coordinates. Every coordinate differs by a dyadic
rational, with infinitely many nonzero differences.
[Eventual digit agreement](GapCoordinateRecovery.lean) allows finite
cancellation of equal coordinates. Equality at all high coordinates
would force eventual equality of entries. Infinitely many replacement
entries lie strictly between consecutive primes.

At `a30c42e` the [all-index comparison](GapLiftRead.lean) uses a single
prefix length per modulus for every rational weight function and every
integer base $b≥2$. Including all entries from index zero gives an
[explicit rational difference](GapLiftReadTargets.lean), preserving
irrationality. In particular reading $x_i\bmod m$ is irrational for
$m≥3$, $b>m$ by the [prime theorem](../RokickiConstant/General/ResidueConstant.lean).

Author strict elaboration and stock replay passed on Lean 4.36 for
nine new modules. All 182 axiom queries used only standard axioms.
At `a30c42e` independent Lean 4.36 verification passed with nine fresh
strict elaborations and stock replays. The remaining 253 modules from
`e6178cf` and `GapHighBits` from `7343525` matched verified sources and
import closures. All 182 reports used only standard axioms, with
`modelValue_inj` omitting choice. Seven source and helper hashes
matched the four passing CLI trees.

At `09a4883` the [filtered transfer](GapLiftFilterTargets.lean#L37)
holds for each `wheelOutput M N x y`, modulus $m≥1$, integer base $b≥2$
and rational weights on units modulo $m$. Take any $k$ from which
$x_i≡p_i$ modulo $m$ and $p_i$ is coprime to $m$. Such a $k$ exists.
For $z=x,p$, let $a_z$ count retained indices $i<k$ and $P_z$ sum
their weights in retained order with factors $b^{-j-1}$ starting at $j=0$.
The [enumeration](GapLiftIndex.lean#L50) and [affine formula](GapLiftFilter.lean#L42)
give $X=P_x+b^{a_p-a_x}(Y-P_p)$ for the filtered reading $X$ and
$Y=$ `Real.weightedResidueConstant`. They have the same membership in
every intermediate field over $ℚ$, with explicit irrationality and
transcendence equivalences. [Field equality](GapLiftField.lean#L13)
also holds for arbitrary mixed families of filtered and all-index
readings, with any common additional generators.

If every prime divisor of $m$ lies in the unchanged prefix, $a_p≥a_x$.
For $m∣M$ the counts and readings [agree exactly](GapLiftFilter.lean#L67).
[One rational example](GapLiftShift.lean#L32) with unchanged $ρ$ replaces
$p_8=23$ by $27$, adding $1/128$ to a rational total. The common prefix
now ends at $19$, and $x_9=29$. At cutoff $9$, modulus $3$ loses one
retained letter and modulus $23$ gains one, giving factors $b$ and
$1/b$ respectively. Neither congruence holds at index eight.
Author strict elaboration and serial stock replay passed for six new
modules on Lean 4.36. All 189 queries used only standard axioms.
Independent Lean 4.36 review at `09a4883` passed six fresh strict and
stock checks. The remaining 263 modules and import closures plus seven
CLI source and helper hashes matched `a30c42e`. Launcher syntax and all
189 standard-only queries passed, with `modelValue_inj` omitting choice.
The cutoff-nine example was checked at base five for moduli 1, 3 and 23.
**Balanced switches and all higher bases.** At `e28cfaa`, put
$F_b(x)=\sum_{i≥0}x_i/b^{i+1}$, with $p_0=2$. For any $M≥1,N≥0$,
the [interval theorem](GapLiftIndependent.lean#L13) gives $l<r$.
For each $y∈[l,r]$ and each countable subfield $K⊂ℝ$ there is a
[`wheelOutput M N x y`](GapLiftWheelTargets.lean#L15) for which the
whole family $F_3(x),F_4(x),…$ is algebraically independent over $K$.

The [rational specialization](GapLiftSourceTargets.lean#L38)
chooses $q>S$ rational with $q-S$ not dyadic **before** an arbitrary
countable $T⊆ℝ$. The witness $x$ may depend on $T$. It has $F_2(x)=q$,
$x_i=p_i$ for $i≤N$, and $x_i≥p_i$ with congruence modulo $M$ and
4 everywhere. The [reading](GapSparseModelTargets.lean#L18) starting
at $x_1$ is exactly $ρ$. Here $K$ is generated over $ℚ$ by $T$, $ρ$,
all actual prime sums $F_b(p)$ for $b≥2$ and all rational residue
readings of the primes, both unfiltered and coprime-filtered, at every
positive modulus and integer base $b≥2$. The [field proof](GapLiftSource.lean)
counts restrictions to finite alphabets and places both kinds of
replacement readings in that same field. Independence concerns the
replacement full sums in bases $b≥3$ only.

The same strictly increasing witness preserves each fixed modulus
eventually, has $x_i-p_i=o(\log i/\log\log i)$ and retains the
$\log 2$ upper limsup on edits in $[n,2n)$ normalized by
$\log\log n/n$. The prime-valued edits have normalized limit zero.
The existing [between-primes lemma](GapLiftBetween.lean#L21) then
gives infinitely many composite entries strictly between $p_i,p_{i+1}$.

The [prime-pair selection](GapLiftSlots.lean#L13) leaves space to
place $(a_i,0)$ or $(0,2a_i)$ at sparse pairs $i,i+1$ with
[at most two extra edits per shell](GapLiftReserve.lean#L18).
[One switch](GapLiftAmplitude.lean#L71) changes $F_b$ by
$±(b-2)a_i/b^{i+2}$. In any putative polynomial identity on an
open set of switches, divide the change by that for the least
base involved. The [limit](GapLiftDirection.lean) forces the
corresponding partial derivative to vanish there too. Minimal
degree and [Baire's theorem](GapLiftScales.lean#L47) exclude all
nonzero polynomial relations simultaneously on a dense set.
Author strict Lean 4.36 elaboration and serial stock replay passed
on all twelve new modules. All 205 reports used only standard axioms.
Independent Lean 4.36 replay at `e28cfaa` passed all twelve new modules,
269 matched modules with their import closures, seven CLI hashes and
205 standard-only reports. At $i=281$ the primes $1831,1847,1861$
allow increments $(4,0)$ and $(0,8)$ on the first pair, both strictly
increasing and congruent to the primes modulo four. The first reading
minus the second is $4(b-2)/b^{283}$, zero at base two.

**Simultaneous prescribed full sums.** At `d8eb709`, for any
coprime integers $b,c≥2$, $M≥1$ and $N≥0$, [two nondegenerate closed
intervals](GapBoxTargets.lean#L29) can be chosen so that **every pair**
in their product occurs as $(F_b(x),F_c(x))$ on one strictly increasing
replacement $x$ per pair. It agrees with the primes through $i=N$,
including $p_0=2$. At every index $x_i≥p_i$ and the residues modulo
$M$ and four agree, hence the reading starting at $x_1$ is $ρ$.
Congruence modulo each fixed positive integer holds eventually.
The [output bounds](GapBoxTargets.lean#L20) give
$x_i-p_i=o(\log i/\log\log i)$ and
$\limsup E_n\log\log n/n≤\log(bc)$ for the number $E_n$ of edits in
$[n,2n)$. The changed prime-valued entries have normalized limit zero.

The [rational choice](GapBoxRational.lean#L55) has both totals
rational and strictly above their prime sums. Neither difference
becomes integral after multiplication by any nonnegative power of
the corresponding base. There are infinitely many $p_i<x_i<p_{i+1}$
with $x_i$ composite. [Bases 2 and 3](GapBoxRational.lean#L69) give
the rate $\log 6$. This does not decide either true prime sum.
[Field membership](GapBoxReading.lean#L42) and [equality of generated
fields](GapBoxReading.lean#L65) for mixed rational residue readings use
only eventual congruence, with no rate hypothesis.

Each length-$L$ block adds a digit times a modulus at its last index,
with $0≤d<(bc)^L$. [Backward division](GapBoxGrid.lean#L75) uses CRT
on the two scaled numerators modulo $b^L,c^L$. Earlier moduli divide
later ones. [Closed lattice translates](GapBoxLattice.lean#L100) and
[Baire](GapBoxCoding.lean#L13) give a rectangle. The [prime schedule](GapBoxRoute.lean)
uses a singleton if the planned last gap is too short. The
[spacing argument](GapBoxRectangle.lean#L41) charges failures to
short gaps. For a finite check take bases 2 and 3, lengths 1 and 2,
moduli 2 and 6, and digits 3 and 23. The increments 6 and 138 at
indices 0 and 2 give sums $6/2+138/8$ and $6/3+138/27$.
Adding the lattice offsets $-18,-6$ gives $18/8,30/27$.
This tests the code alone, without a prime placement claim.

[Sharpness for area](GapBoxVolume.lean#L73) requires no coprimality.
For arbitrary natural sequences with eventual $|x_i-p_i|≤A\log i$
and $E_n\log\log n≤r n$ eventually for a fixed $0≤r<\log(bc)$,
the attainable set of pairs has Lebesgue measure zero. A common
[prefix count](GapBoxCover.lean) covers both values at once by
boxes of area $O((n+1)^2/(bc)^n)$. The null bound cannot exclude
individual rational pairs.

Author strict Lean 4.36 and serial stock replay passed on 15 new
modules. Independent Lean 4.36 review at `d8eb709` passed 15 fresh
strict and stock replays, 281 matching prior modules and import
closures, seven CLI hashes and 867 exact signed grid pairs. Launcher
syntax passed. All 228 reports used only standard axioms.

**All ordered distinct bases.** At `7716c88`, the [same rectangle and
rational conclusions](GapLatticeTargets.lean#L45) hold for **every**
$2≤b<c$ with the same single-sequence bounds and sharp area threshold
$\log(bc)$. [The proof](GapLatticeRectangle.lean#L13) uses the same
digits for both sums. [Equal bases](GapLatticeRectangle.lean#L45)
force the diagonal. [Controls](GapLatticeRectangle.lean#L53) cover
$(2,4)$ and $(4,6)$ separately.

Write $b=gu$, $c=gv$ with $g=\gcd(b,c)$ and $D=v-u$.
Use the **strictly next** length $L≡1\pmod{g!}$ above the starting
width, even when that width already qualifies. Allow $L=1$ retries.
The [divided difference](GapLatticeUnit.lean#L79)
$(v^L-u^L)/D$ is a unit modulo $g$.
[Backward division](GapLatticePeel.lean#L27) takes scaled integer
coordinates differing by a multiple of $Dg^L$ to a pair differing
by a multiple of $Dg^h$, where $h$ is the previous length.
The digit lies in $[0,b^Lv^Lg^h)$. At $h=3,L=1$, the signed carries
$(-1,7)$ give digits 31 for input $(29,59)$ in bases $(2,4)$ and
95 for $(91,137)$ in bases $(4,6)$. In each case subtracting one
ordinary alphabet size $bc$ changes the carry difference by $b-c=-2$,
so no smaller nonnegative digit works.

Both lengths fit the [monotone allowance](GapLatticeSchedule.lean#L89).
A [first retry after a long block](GapLatticePad.lean#L86) inherits no
padding because the previous gap was large. Padding after a short gap
absorbs that retry. [The count](GapLatticeCharge.lean#L71) charges
padding to preceding short gaps and failed blocks to short gaps at
distinct proposed endpoints. [One witness](GapLatticeOutput.lean#L40)
retains strict increase, the fixed prefix and every residue bound.
This concerns replacements with no requirement that edits be prime.

Author and independent Lean 4.36 strict and serial stock replay passed
on all 11 new modules at `7716c88`. Independent review matched 296
prior modules and their import closures plus seven CLI source and helper
hashes. Launcher syntax, the two exact retry digits and 6,930 signed
inputs passed. Of 245 axiom reports, 242 use the standard three,
`retry_controls` uses only `propext`, and `Bases.period_le` and
`modelValue_inj` omit choice.

**One replacement at every integer base.** At `b8b811f`, fix $M>0$,
$N≥0$, **any** set $A⊆ℕ$ and a countable $T⊆ℝ$. [One sequence
$x$](GapChannelTargets.lean#L32) works simultaneously for all $b≥2$.
For $F_b(x)=\sum_{i≥0}x_i/b^{i+1}$ the [exact classification](GapChannelControls.lean#L14)
is
$$ F_b(x)∈ℚ \iff F_b(x)\text{ is algebraic over }ℚ \iff b∈A. $$
On $A$, no $b^k(F_b(x)-F_b(p))$ with $k≥0$ is integral, even in the
[all-rational specialization](GapChannelControls.lean#L31). Off $A$
these sums are jointly algebraically independent over the [countable
field](GapLiftSourceTargets.lean#L22) generated over $ℚ$ by $T$, $ρ$,
all the prime sums and both families of rational residue readings.
The witness can depend on all four inputs. There is no implication of
independence among the prime sums themselves.

The [same increasing sequence](GapChannelTargets.lean#L18) satisfies
$x_i≥p_i$, agrees through $N$ including $p_0=2$, and agrees modulo
$M$ and four everywhere. The reading from $x_1$ equals $ρ$. Each fixed
modulus agrees eventually, so the [mixed field equality](GapBoxReading.lean#L65)
still applies. We have $x_i-p_i=o(\log i/\log\log i)$ and $o(n)$ edits
on $[n,2n)$, including only $o(n/\log\log n)$ prime-valued edits.
There are infinitely many composite $x_i$ strictly between $p_i$ and
$p_{i+1}$. No common logarithmic bound on all edits is asserted.

For row $k$, [integer coefficients](GapChannelPulse.lean#L14) of
$\prod_{j=2}^{k+1}(1-jz)$ annihilate every earlier base. All active rows
share one block. At stage $s$, rows $0$ through $s$ use only its first
$s+1$ positions out of $(s+1)^2$. Negative coefficients start with a
fixed reserve. [Wheel slack](GapChannelFrame.lean#L98) covers every digit
choice while [counting occupied slots](GapChannelDensity.lean#L97)
gives density zero. At row two, changing one digit by one adds
$(1,-5,6)$ times the block amplitude $a$ starting at $i$. The
[responses](GapChannelControls.lean#L39) vanish at $1/2$ and $1/3$ and
equal $1/8$ at $1/4$, giving a change of $a/(8·4^{i+1})$ at base four.
The [successive weight bound](GapChannelGreedy.lean#L90) gives an
[interval](GapChannelPattern.lean#L15) in each new coordinate with
earlier rows fixed. [Selecting each row](GapChannelDiagonal.lean#L12)
uses rational grid avoidance or avoidance of a countable algebraic
closure. [The theorem](GapChannelPattern.lean#L46) handles finite and
infinite subsets alike.

Author and independent Lean 4.36 strict and serial stock replay passed
on all 13 new modules at `b8b811f`. Independent review matched the 307
prior modules and closures and seven CLI hashes. The launcher passed
syntax checks. Of 270 reports, 267 use the standard three axioms,
`retry_controls` uses only `propext`, and `Bases.period_le` and
`modelValue_inj` omit choice. Exact controls covered 11 rows across
14 bases and four digit choices.

**A growing modulus and the cost per edit.** Take $p_0=2$ and write
$u_i=\log\log i$. At `9fb4f51`, let the [modulus](GapModTargets.lean)
$Q:\mathbb N\to\mathbb N_{>0}$ be nondecreasing. For some absolute
$c>0$, every $Q(i)≤c u_i$ eventually gives this [unconditional
interval](GapModInterval.lean#L33). Choose any initial segment through
$N$. A nondegenerate interval of totals $\sum x_i/2^{i+1}$ can be
realized by strictly increasing natural numbers $x_i≥p_i$ preserving that
segment and agreeing modulo $Q(i)$ at **every** index. Each realization
can satisfy $x_i-p_i=o(\log i/u_i)$ and
$$\limsup_{n\to\infty}\frac{u_n}{n}\#\{n≤i<2n:x_i≠p_i\}≤\log 2.$$
The analogous rate for changes to a prime value is zero. There is
[one such modulus](GapModWheel.lean#L95) comparable to $u_i$, always
a multiple of four and eventually divisible simultaneously by every
$m≥1$ with $\operatorname{lcm}(1,\ldots,m)≤a u_i$ for some $a>0$.
It admits a rational total $q>S$ with $q-S$ non-dyadic, the exact
reading $ρ$ from index one, and infinitely many composites strictly
between $p_i$ and $p_{i+1}$.

The [sieve](GapModSieve.lean#L52) counts every integer start $0≤n<X$,
without requiring $n$ prime. It gives
$\#\{n<X:a+n\text{ prime}\}≤CX/\log X$ for every $a≥0$ and
all large $X$. The resulting [span estimate](GapModRoom.lean#L34)
$p_j+D(i-j)≤p_i+X_0+\lfloor e^{CD}\rfloor$ for $j≤i$ pays for
[rounding](GapModBase.lean#L15) each raised entry on its own grid.
For $0≤θ<1$ and $Q(i)≤C' u_i(\log i)^θ$ eventually, the
[interval theorem](GapModInterval.lean#L15) holds with rate
$R_θ=\log 2/(1-θ)$ **assuming** the [span condition](GapModTargets.lean#L21)
with $D=4Q(i)$ and uniform error $o(\log i/u_i)$. This condition
remains open for the higher scales here.

Conversely, assume $\log Q(i)≥b u_i$ eventually for every $b<θ$.
At any fixed eventual rate cap $0≤r<R_θ$, the attainable totals form a
[null set](GapModConverse.lean) even for unordered natural replacements,
eventual congruence and $|x_i-p_i|=O(\log i)$. Quotients by $Q(i)$
reduce the [shell exponent](GapModShell.lean#L56) to any number above
$(1-θ)r$. This lower bound concerns positive-measure sets of targets.
It leaves open every specific rational.

**A local obstruction without edit counts.** Assume the [cluster
condition](GapModClusterTargets.lean#L15). For every $A>0$, arbitrarily
large $k$ admit $n≥k$ and one $q>0$ dividing $Q(i)$ throughout
$[n,n+k)$ with $\log(n+k)≤(11/10)^k$ and
$$8(p_{n+k}-p_n+2A\log(n+k)+q)≤qk.$$
Then increasing replacements with the same eventual congruence and
two-sided displacement have a null set of totals. The ordered quotients
$\lfloor x_i/q\rfloor$ give [at most $(5/3)^k$ possible
words](GapModBlock.lean#L40). For totals at most $D$, displacement
multiple $A$ and cutoff at most $n$, even allowing all $D2^n+1$
prefix numerators, [volume is bounded](GapModLocal.lean#L18) by
$4(D+1)A(11/12)^k$ for integer $D$. No such clusters are assumed
known at intermediate powers of $\log i$.

**Aligned binary congruences at the logarithmic scale.** At
[2374e1d](GapModDyadicTargets.lean) take a nondecreasing sequence
$a_i$ of natural exponents increasing by at most one per step, with
$\log i≤C2^{a_i}$ eventually for some $C>0$. Under the eventual
condition $x_i≡p_i\bmod 2^{a_i}$, the possible totals for strictly
increasing natural $x$ with $|x_i-p_i|=O(\log i)$ form a null set.
No bound on the number of changes or agreement on a prescribed prefix
is required. Any modulus divisible by this moving grid eventually
also works. Eventual agreement for each fixed modulus alone does
not give the moving congruence.

For a cutoff $m$, the [divisor](GapModDivisor.lean#L19)
$q=2^{\max(0,a_n-a_m-1)}$ divides every earlier scaled modulus
$2^{n-1-i}Q(i)$ for $m≤i<n$, divides $2^{n-m}$, and divides every
block modulus for $i≥n$. These are the actual divisibility requirements
of the [finite bound](GapModGrid.lean#L14) for general $Q$.
The [prefix numerators](GapModPrefix.lean#L28) lie in a single class
modulo $q$, including the contribution of arbitrary earlier entries.
Under the same span bound the volume estimate becomes
$$2(D+1)A\frac{1+\log(n+k)}q(5/6)^k.$$
For fixed $m$ the quotient is bounded uniformly when $n≥k$ is large.
Use arbitrarily late bounded spans for each fixed $k$ and then take
$k$ to infinity. The [simpler finite-rate result](GapModPrefix.lean#L15)
already excludes positive measure for **any** eventual rate cap when
$\liminf\log Q(i)/u_i≥1$, without requiring order or alignment.

For a finite check, $n=64,k=16,m=57,A=1,Q(i)=q=128$ gives
$p_{64}=313,p_{80}=419$ counting two at index zero. Since
$\log 80<9/2<(11/10)^{16}$, the left side of the span bound is
below $8(106+9+128)=1944<2048$. The prefix is fixed modulo
$2^7$ and the monotone quotient count is at most
$\binom{18}{16}=153$. This illustrates the bounds for one block.

Lean 4.36 proves the [implication from fixed clusters](GapModDyadic.lean#L43).
The [4.33 theorem](external/GapModDyadic.lean#L27) closes this input
in one kernel. It specializes the pinned
[bounded-span theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Util/MaynardTao/BFT/Result.lean#L20)
to length $k+1$ and residue one modulo one. The separate bound of
600 for pairs would not suffice. Run `bash research/check-gap-grid.sh`
with the existing Shiu checkout and prepared `ErdosPrimeSeries`.
The script [checks hashes](gap-grid-sources.sha256) and assembles
complete project declarations using two proof-only compatibility
changes, the former `StrictMono.range_inj` name and `convert!`.
It imports the external result without redistributing its source,
whose redistribution terms are unclear. Author and independent
Lean 4.33 (`d8b18978`) strict and stock checks passed on both modules
at `6817710`. The independent check matched all 18 source checksums,
verified the actual BFT import and recovered the endpoints 313 and 419
and the bound of 153 words. All five reports used the standard three
axioms. The upstream objects were reused without a fresh kernel replay
of those imports.

At `6817710`, the Lean 4.36 (`611c117b`) launcher
`bash research/check-gap-intensity.sh` covers 345 modules and the four existing CLIs. Author strict checks passed
for all 25 new modules, with stock replay through `GapModLocal` at
`9fb4f51`. Independent strict and serial stock replay at `6817710`
passed all 25 including the five-module addendum at `2374e1d`. The
320 earlier modules and their import closures matched the verified
baseline, as did seven CLI and helper hashes. Launcher syntax passed
and all 299 reports used only standard axioms.

**Open.** For intermediate powers of the logarithm, test the
uniform span bound or its failure on clusters with an aligned grid.
Repeating polynomial factors in the countable construction to control
derivatives at reciprocal integers also remains open.

**Where the loss occurs (paper analysis).** Each observed value
$w=2g+g'$ leaves at most $w/4$ choices for the first even gap.
Bounding the mean log of this count by the log of its mean should
remove the common span-box loss. A larger obstruction remains in the
[sieve](PrimeShortTuple.lean). It takes $r=2k+1$ independent harmonic
factors of size at most $Y$ with $Y^r$ at the sieve level. The
fourth-power error is bounded by discarding its denominator, so
$\log Y$ is only of order $(\log X)/r$. Even without bad primes
this construction pays $r\log r$ in log count. Averaging the same
bound over short shifts cannot remove that common factor. A useful
replacement would control concentration on small sets of observed
words and use the absence of intervening primes, which an upper
bound counting all prime translates ignores.

At `ec5f220` the [retained bound](GapPairRetained.lean) takes
geometric scale $3N\log N/(2m)$ for a sample of $m>0$ starts.
For some $η>0$, on all late shells any such sample meeting
the [pair test](GapUnfoldedTargets.lean) at $ε>0$ must satisfy
both [length constraints](GapPairRetainedTargets.lean).
Writing $B=ℓ+1−\log 2+\log(N/m)−ε$, these are
$B≤k(\log 3−η+ε)$ and $(k+1)B≤\log m$.
Thus even with trimming, fixed small tolerance requires order at least
$\log\log N$. Author strict and stock checks passed for both new
modules and the refactored `GapPairRate` on Lean 4.36 with the standard
three axioms. Independent replay passed through `8dbf4a9`.

Run `python3 -I -B research/check-gap-word-shannon.py`. At
$N=65536$, $L=5$, three letters and $65532$ starts, the raw Shannon
excess per letter is $0.024803$ and the collision entropy excess is
$−0.004484$. The same rational control gives $−1.548955$ and
$−1.649495$. Exact interval floors, with the identical retention
penalty, distinguish the finite tests only. The two unmodded values
per word give excess $−0.279341$ on actual primes. At $N=262144$,
$L=6$ and four letters the three unmodded pairs give $−0.088813$
against $−1.857796$ in the control.

At `5510a76` the launcher `bash research/check-gap-intensity.sh`
covers 181 modules and 104 queries. Author Lean 4.36 strict and
stock checks passed for all 13 additions to the 168 matched
modules at `644a657`. The 14 new queries used exactly `propext`,
`Classical.choice` and `Quot.sound`. Independent Lean 4.36 strict and
stock replay passed for the same 13 fresh modules, 168 matched
modules and all 104 standard-only queries. Only `modelValue_inj`
omitted choice. The Shannon CLI passed and separate Eratosthenes
and 55-digit decimal calculations reproduced the raw, conditional,
collision and unmodded scores on the same 65532 starts at $N=65536$,
$L=5$ and three letters. For primes these were
$(0.024803,−0.155441,−0.004484,−0.279341)$ and for the rational
control $(−1.548955,−2.310646,−1.649495,−1.548955)$.

### Rational differences on a growing binary grid

Write $S=\sum_{i≥0}p_i/2^{i+1}$ with $p_0=2$. The
[family](GapGridUnionTargets.lean#L17) consists of all totals
$u=\sum_{i≥0}x_i/2^{i+1}$ for strictly increasing natural $x$ with
$|x_i-p_i|≤A\log i$ eventually, where for every sufficiently large
$i$ one can choose **some** $e_i≥0$ with
$$\log i≤C2^{e_i},\qquad x_i≡p_i\pmod{2^{e_i}}.$$
Both positive constants and all divisors may depend on the realization.
There is no step restriction on the exponents and no edit count bound.
[Arbitrary moduli](GapGridUnion.lean#L55) with sufficiently large
power-of-two divisors qualify. Agreement eventually at each fixed modulus leaves this scale
uncontrolled.

In the [native theorem](external/GapGridFamily.lean#L14) this entire
union has measure zero and its rational differences are exactly
$\mathbb Z[1/2]$. For any two totals $u,v$ in the family and every
$ε>0$, arbitrarily large **common** $\ell$ make both
$2^\ell(u-S)$ and $2^\ell(v-S)$ less than $ε$ from integers.
Thus if $u-v$ is rational it is dyadic. In particular this applies to
$v=S$. The two totals need not themselves be rational. No single
rational value of $S$ is excluded.

For any integer $J≥C$, the [smaller exponent](GapGridMinorant.lean#L43)
$\lfloor\log_2\lfloor(\log i)/(J+1)\rfloor\rfloor$ with the natural-number
convention $\log_2 0=0$ has the required growth and
increases by at most one. This gives a countable cover and a shared
grid for each pair. Take the prefix divisor $q=2^e$ from the
[grid argument](GapModDivisor.lean#L19) at a cutoff $m$.
On an arbitrarily late cluster of fixed length with span at most $q$,
the [signed displacements](GapGridFlat.lean#L47) divided by $q$ are
bounded monotone integers. A downward step would contradict strict
increase. The two sequences have a [common constant run](GapGridFlat.lean#L14)
$[j,j+L]$ for any prescribed $L$ if the cluster length is large enough.
With $A$ bounding both displacement constants, the [tail estimate](GapGridSigned.lean#L49) gives errors at most
$2AB/2^L$ when $1+\log(j+L)≤Bq$. The exponent
$\ell=j-e≥m$ follows from $q∣2^{n-m}$ for cluster start $n≤j$.
This covers arbitrarily fast growth of the original divisors.

[Sharpness](GapGridSharp.lean#L77) holds after every prescribed
finite prime prefix. Every dyadic occurs as a difference of two
sequences eventually identical to the primes and disagreeing with
one another at most once. For $1/2$, take $(2,3,9,12,13,14,17,\ldots)$
and $(2,3,5,12,13,14,17,\ldots)$, both using $p_i$ from $i=6$
onward. The sole difference gives $4/2^3$. Their mutual disagreement
is at one index even though several entries differ from primes.

### A finite obstruction for a rational correction

This part uses no prime-cluster theorem. Let $u$ be the binary total
of a natural sequence $x$, and suppose that $u-S$ is rational of
reduced denominator $b$. Fix $n≥1$ and require
$0≤x_i-p_i≤A\log i$ for every $i≥n$, with infinitely many terms strictly
above $p_i$. Let $x_i=p_i$ on $[n,n+L)$. If $q∣2^n$ and
the two [prefix numerators](GapLift.lean#L12)
$\sum_{i<n}x_i2^{n-1-i}$ and $\sum_{i<n}p_i2^{n-1-i}$ agree modulo $q$, the
[finite bound](GapGridWindow.lean#L37) is
$$q\,2^L≤bA\,(1+\log(n+L)).$$
Indeed, after scaling the remaining difference by $2^n/q$, it is
strictly positive and has denominator dividing $b$. Eventual equality
with the primes would break strict positivity.

For a hand check set $M=n+L≥2$, take $x_i=p_i$ before $M$ and
$x_i=p_i+1$ from $M$ onward. The correction is $2^{-M}$. With
$q=2^n$ and $A=1/\log M$, the two sides are $2^M$ and
$2^M(1+1/\log M)$. This makes the leading constant sharp across
these examples. The unit shift does not meet the growing grid condition.

For a family member with these eventual one-sided bounds and
infinitely many changes, arbitrarily long unchanged runs arbitrarily
far out make [the correction irrational](GapGridQuiet.lean#L16).
Thus a **rational** such total would prove Erdős #251. It suffices to
have [zero lower shell density](GapGridQuietTargets.lean#L30) of
changes $E_n=\#\{i∈[n,2n):x_i≠p_i\}$, in particular
[any bounded shell edit rate](GapGridQuiet.lean#L41)
on the $n/\log\log n$ scale. No such rational witness has been found.
The constructions with $o(\log i/\log\log i)$ displacements would
be eventually unchanged under this divisibility requirement.

At `4d384e8`, run `bash research/check-gap-intensity.sh` on Lean 4.36
for 358 modules, 338 axiom reports and four CLIs. Author strict and
serial stock checks passed for all 13 new modules in two groups. The
reports used only standard axioms. The [uniform theorem](GapGridUnion.lean#L37)
takes fixed clusters as an input here. The witness criterion does not.

Run `bash research/check-gap-grid.sh` in the prepared Lean 4.33
environment for the unconditional [common-grid](external/GapGridRigid.lean)
and [full family](external/GapGridFamily.lean) proofs. The same BFT import
and license boundary apply. Author strict and stock checks passed for
all six modules in two groups, the second using the four byte-matched
predecessor sources and their compiled objects. All 30 checksums passed
and all 16 reports used the standard three axioms.

Independent replay of both launchers at `4d384e8` passed syntax and
both finite controls. Lean 4.36 passed 13 fresh strict builds and
serial stock replays, with 345 prior modules and import closures
plus seven CLI hashes matched and 338 standard-only reports. Lean
4.33 passed 30 source hashes, six fresh strict builds, six stock
replays and 16 standard-three reports. The generated sources and
actual BFT theorem were confirmed against the prepared upstream imports.

### Individual rational corrections and the exact edit rate

Let $E_n=\#\{i∈[n,2n): x_i\ne p_i\}$. Suppose the binary series
for the natural sequence $x$ has total $u$, with $u-S$ rational of
reduced denominator $b$. Suppose there are infinitely many positive
edits and $0≤x_i-p_i≤A\log i$ eventually for some $A>0$.
The [shell bound](GapGridCost.lean#L31) for every $n≥1$ from which
the displacement condition holds is
$$n\log 2 ≤ (E_n+1)\bigl(\log(bA(1+\log(2n)))+\log 2\bigr).$$
Each edit interrupts at most $L$ windows of length $L$. Take $L$
to be the least positive integer with $2^L>bA(1+\log(2n))$.
The finite bound at $q=1$ rules out an unchanged window of that
length inside the shell. The extra unit covers the right boundary.

[Consequently](GapGridRate.lean#L41) for every $c<\log 2$,
eventually $c n≤E_n\log\log n$. No monotonicity, congruence or
cluster hypothesis is used. Finitely many changes would give
a dyadic correction with eventual $E_n=0$, so infinitely many
changes are essential. A [rational total](GapGridRate.lean#L64)
with the stated infinite raises and $E_n\log\log n<c n$
arbitrarily late for one such $c$ would prove Erdős #251.
No such total has been found.

For an elementary control, add seven at indices $i≡2\bmod 3$.
The correction is $7\sum_{k≥1}8^{-k}=1$. At $n=2048$ we can take
$A=1$ and there are $683$ edits. The two sides round to $1419.57$
and $2000.75$. This control only tests the shell bound.

**Exact attainment.** For each $M≥1$, $N≥0$ there is a positive
interval $[a,b]$ with $a<b$ containing non-dyadic rationals.
For every such rational $r$ in the interval the
[checked theorem](GapGridExact.lean#L50) gives one strictly
increasing natural sequence $x$ of total $S+r$. It retains $p_0$
through $p_N$, the whole mod-4 reading $ρ$ and indeed each entry
modulo $4M$. It agrees eventually modulo each fixed positive modulus,
with a cutoff depending on the modulus. All [wheel bounds](GapLiftWheelTargets.lean#L15)
hold, including $0≤x_i-p_i=o(\log i/\log\log i)$.
Both $E_n$ and the number of composite entries in $[n,2n)$,
multiplied by $\log\log n/n$, **tend** to $\log 2$.

Here the rational number prescribed is the difference $r$.
The arithmetic of the total $S+r$ depends on that of $S$.
A non-dyadic correction forces infinitely many edits. Applying the
individual lower bound to [the same sequence](GapGridExact.lean#L13)
as the wheel upper bound gives the limit. Changed entries that are
prime have negligible normalized count. Infinitely many replacements
are composite and strictly between their original prime and the next one.
This example does not give growing dyadic divisibility at scale $\log i$.

At `c4bd889`, `bash research/check-gap-intensity.sh` covers 363
modules on Lean 4.36, 345 axiom reports and four CLIs. Author
strict builds and serial stock replay passed all five additions in
two groups. Independent replay on Lean 4.36.0 (`611c117b`) passed
launcher syntax, all five strict builds and serial stock replays in
order. The 358 earlier modules and import closures matched the checked
baseline, as did seven CLI source and helper hashes. Of 345 reports,
342 used the three standard axioms, two omitted choice and
`retry_controls` used only `propext`. The periodic check independently
confirmed correction 1, 683 edits and the displayed shell bound.

### Individual costs on growing dyadic grids

Keep the hypotheses on an individual rational correction $u-S$ above.
No monotonicity of $x$ is needed. The following bounds use natural
logarithms. For $0<θ<1$, write $Y_n=\log\log n$ and
$e_n=\lfloor θY_n/\log 2\rfloor$ for large $n$.

**Prefix bound.** Suppose that for every sufficiently large $j$, some
$q_j∣2^j$ satisfies $q_j≥c(\log j)^θ$ for a fixed $c>0$ and the two
prefix numerators agree modulo $q_j$. The $q_j$ can vary independently.
The [individual lower rate](GapGridAligned.lean#L30) becomes
$\liminf E_nY_n/n≥\log 2/(1-θ)$.

**Entrywise bound.** Let $B_n(e)$ count positions $i∈[n,2n)$ with
$x_i\not\equiv p_i\bmod 2^e$. The same exponent tests every position
in that shell. The [finite estimate](GapGridCharge.lean#L36) for
$n≥1$ with the one-sided bounds in force from $n$ says
$$2^{e+L}>bA(1+\log(2n))\quad\Longrightarrow\quad
n≤(E_n+1)L+(B_n(e)+1)e.$$
A length-$L$ unchanged window cannot follow $e$ compliant positions.
They would make the two prefix numerators agree modulo $2^e$ at
the window start. Each edit can interrupt at most $L$ windows and
each failure can spoil at most $e$ preceding-position tests.

For example, repeat shifts $0,2,3$ from index zero. The correction
is $(2/4+3/8)/(1-1/8)=1$. For $n=1024$, $A=3/\log n$ and $e=L=1$,
the cutoff is about $3.733<4$. The 683 edits include 341 odd shifts.
Thus $1024≤684+342=1026$. Dropping the failures would give the false
bound $1024≤685$.

The [tradeoff](GapGridAligned.lean#L13) holds without an alignment premise.
$$\liminf_{n\to\infty}\frac{Y_n}{n}
\bigl((1-θ)E_n+θB_n(e_n)\bigr)≥\log 2.$$
In particular if $\limsup E_nY_n/n≤\log 2$, then
[$B_n(e)/E_n\to1$](GapGridFailure.lean#L25) for any integer schedule
$e=e(n)≥e_n$ eventually. This ratio statement holds for every fixed $θ>0$.
Agreement eventually modulo every **fixed** integer is compatible with
this conclusion. For each prescribed prime prefix and fixed modulus,
[the same increasing examples](GapGridShare.lean#L38) with corrections
at non-dyadic rational points of a positive interval have both properties.

**Erdős #251.** For a [sufficient witness](GapGridShare.lean#L13)
take any natural sequence of **rational total** $u$ with infinitely
many positive edits, $0≤x_i-p_i≤A\log i$ eventually and
$\limsup E_nY_n/n≤\log 2$. It would suffice to find fixed $θ,δ>0$
such that $B_n(e_n)≤(1-δ)E_n$ for arbitrarily large $n$. No such
witness is known. The examples just described prescribe a rational
difference, leaving the arithmetic of $u$ open.

**Conditional attainment.** Set $Q_i=4·2^{e_i}$ with negative exponents
clamped to zero and Lean's $\log 0=0$. The [remaining span hypothesis](GapModTargets.lean#L21)
asks for $H_i=o(\log i/\log\log i)$ such that eventually, for all $j≤i$,
$$4Q_i(i-j)≤p_i-p_j+H_i.$$
For $0<θ<1$ this yields [exact attainment](GapGridPower.lean#L51)
for all non-dyadic rational corrections in a positive interval. For each
requested finite prime prefix, one interval works for all those
corrections. Each has an increasing realization preserving the prefix,
$ρ$ and every entry modulo its own $Q_i$, with
$E_nY_n/n\to\log 2/(1-θ)$. The span hypothesis at these powers
remains open. The unconditional construction for moduli up to a small
multiple of $\log\log i$ does not reach any fixed $θ>0$.

At `d8b35ae`, `bash research/check-gap-intensity.sh` covers 371
modules on Lean 4.36, 357 axiom reports and four CLIs. Author strict
builds passed all eight additions. The 357 reports use only standard
axioms. Author serial stock replay passed all eight modules in two
groups. The control above was also tested over 27,936 cases with
periods one through four, shifts from zero through four excluding
the all-zero word, $n$ in $\{2,3,7,19,128,1024\}$ and $0≤e≤5$.
Take $A$ as the largest shift divided by $\log n$ and $L$ as the
least nonnegative integer meeting the strict cutoff.

Independent replay on Lean 4.36.0 (`611c117b`) passed launcher syntax,
eight fresh strict builds and eight serial stock replays in order. The
363 prior modules and their import closures matched the baseline,
as did seven CLI and helper hashes. All 357 ordered axiom reports
matched, with 354 standard triples and the same three subsets as
at `c4bd889`. The reviewer reproduced all 27,936 cases and checked
the periodic example with 683 edits and 341 failures separately.

### How rare can the prime-gap witnesses be?

Use zero-based primes p₀ = 2. Let Tₙ be the weighted average of pₙ, pₙ₊₁, … with weights 1/2, 1/4, … . Then 2ⁿS differs from Tₙ by an integer, and Gₙ = Tₙ − pₙ. Thus all three numbers have the same fractional part. If S = a/b, those parts lie on the grid of multiples of 1/b. Conversely, if two fractional parts repeat at distinct indices u and v, then (2ᵘ−2ᵛ)S is an integer, so S is rational. Lean also proves that arbitrarily close approaches to an integer from either fixed side force an infinite set of fractional parts. The special case of approaches to six from above gives the criterion used in the scan. At n = 0 one can check the normalization directly, since T₀ = S and G₀ = S−2. [Lean proof](../RokickiConstant/General/ErdosTailOrbit.lean)

Lean proves pairwise distinctness of the first 72 gap-tail fractional parts directly from the certified 101-prime interval for S. For each i < 71, the interval for (2⁷¹−2ⁱ)S lies strictly between consecutive integers. This excludes a collision with the last value. Any earlier collision would propagate to the last value by doubling. [Kernel certificate](PrimeSeriesCertificate.lean) · [Finite-orbit implication](../RokickiConstant/General/ErdosTailOrbit.lean)

Two exact numerical checks extend this to all **11,078,937** starting primes below 200,000,000. Backward gap intervals separate the last fractional part from each predecessor. Independently of that recurrence, carrying the prime coefficients in base two gives a 64-bit window at every position of the finite prime sum. The omitted true tail changes each value by less than one grid unit, and the discarded window suffix adds less than another. Sorting these windows and checking every circular neighbor, including across zero, gives pairwise circular separation strictly greater than 326619/2⁶⁴. Run `python3 -I -B research/check-gap-tails.py --full --orbit` to reproduce both calculations. The short test independently enumerates primes and forms one exact dyadic numerator. A rational S with reduced denominator 2ᵃd, d odd, would have a doubling orbit of length a + ord_d(2), counting the period as one when d = 1. Thus this sum would need a preperiod plus period of at least 11,078,937. The numerical bound is finite. [Numerical certificate](check-gap-tails.py) · [Independent CLI test](../tests/test_gap_tails.py)

On paper, for each fixed real B > 0 and each fixed integer k ≥ 1, the number of starting primes pₙ ≤ X with Gₙ ≤ B is $O_{B,k}(X/(\log X)^{k+1})$, where the implied constant may depend on B and k. Indeed, each of the first k gap weights is at least 2⁻ᵏ, so pₙ₊ₖ−pₙ ≤ 2ᵏGₙ. Every counted start therefore gives k+1 distinct primes at offsets 0 = a₀ < ⋯ < aₖ ≤ ⌊2ᵏB⌋. There are only finitely many such tuples for fixed B and k. For each admissible tuple the upper-bound sieve bounds its count by a constant times X/(log X)ᵏ⁺¹. For an inadmissible tuple some prime divides at least one translated entry at every start. Since all the entries are prime, that entry must equal the divisor, leaving only finitely many starts. Summing over tuples gives the claim. [Green and Tao, equation (1.8)](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.538.pdf)

In particular, among prime starts the proportion with 6 < Gₙ < 7 tends to zero faster than any fixed inverse power of log X, by choosing k larger than the desired exponent and using the prime number theorem. The bound allows infinitely many exceptional starts. Proving the required approach to six still needs an existence argument at every precision. Lean proves the span inequality, including the stronger bound pₙ₊ₖ−pₙ+Gₙ₊ₖ ≤ 2ᵏGₙ. Lean 4.36 proves unconditionally that the fraction of prime starts with Gₙ ≤ B tends to zero for every fixed real B. Each fixed positive shift h has prime-pair density zero: PNT in fixed progressions gives the exact density after sieving p+h by finitely many auxiliary primes exceeding h, and the divergence of prime reciprocals drives that density to zero. The one-gap span bound then uses only finitely many h. [Unconditional zero-density theorem](PrimeGapDensity.lean) The same density-zero statement holds for the first N prime indices, n=0 through N−1, by putting X=p_N. For example, for h=2 the sieves at 3 and 5 leave three of the eight reduced starting classes modulo 15, namely 2, 11 and 14. The surviving fraction 3/8 equals (1−1/2)(1−1/4). Lean 4.36 also proves the stronger logarithmic rate unconditionally. An independent fresh stock replay checked the full 4.36 proof. The square sieve proves the fixed-tuple upper bound, including the logarithmic exponent equal to the number of distinct shifts, using independent residue coordinates and harmonic weights on squarefree products. [End-to-end fixed-tuple and bounded-gap theorems](PrimeTupleUpperBound.lean) The tuple contains precisely the offsets of the first k+1 primes from the start, including zero. An inadmissible tuple has only finitely many starts. No starting point with Gₙ arbitrarily close to six follows from either bound. [Fixed-tuple reduction and exact normalization](PrimeGapSieveRate.lean) [Span theorem](GapWheelTargets.lean)

There is also a necessary recurrence property. If infinitely many starts satisfy Gₙ ≤ B, then a single infinite increasing list of offsets starting with zero has every finite prefix occurring at infinitely many of these starts as consecutive primes. For each k the span bound leaves finitely many choices for the next offset. Choose one that extends the previously chosen prefix at infinitely many starts, then repeat. Every finite prefix of the resulting list is admissible by the same divisibility argument. Applied to starts approaching six from above, the selection can begin with a sequence whose excess tends to zero. Every finite weighted gap sum along the selected list is then at most six, so its full weighted gap sum is at most six. Equality would require additional control of the tails. This gives a necessary condition on recurring prime patterns for that approach to problem 251.

### The original constant as a density of primes

For an odd prime P let ℓ(P) be the least positive integer that is a quadratic nonresidue modulo P. This integer is prime, since a product of squares modulo P is a square. Erdős proved that for each **fixed** t ≥ 1, the proportion of primes P ≤ X with ℓ(P) equal to the t-th prime tends to 2⁻ᵗ. His stronger mean-value formula identifies the average of ℓ(P) with the full prime series S. The density formula alone suffices for the following bounded statistics. [Erdős (1961), equations (3) and (7)](https://www.renyi.hu/~p_erdos/1961-23.pdf)

Among primes P for which 2 is a square modulo P, the limiting proportion with ℓ(P) ≡ 3 (mod 4) is exactly ρ. In one-based indexing, the odd prime rₙ is prime number n+1, so its mass among all primes is 2⁻⁽ⁿ⁺¹⁾. The total mass of the odd values is 1/2. Conditioning on ℓ(P) > 2 therefore gives mass 2⁻ⁿ to rₙ. For any set of odd primes one may sum these masses. Indeed, the empirical fraction omitted after the first N odd primes is at most the conditional fraction with ℓ(P) > r_N, whose limit is 2⁻ᴺ by finite subtraction. This proves the passage to an arbitrary set without any uniform-in-n prime asymptotic. In particular each ρⱼ is the conditional density that bit j of ℓ(P) is one. Each Sₖ for k ≥ 1 is the unconditional limiting mean of ℓ(P) modulo 2ᵏ, with the single value ℓ(P) = 2 counted at its full value 2.

Below one million, 39,221 of the 78,497 odd prime moduli have 2 as a square, and 27,493 of these have ℓ(P) ≡ 3 (mod 4). Their ratio is 0.7009765, compared with the predicted limit 0.7004001. The count uses Euler's criterion at successive primes; direct enumeration of the nonzero squares gives the same least nonresidues for all odd moduli below 1,000 that are prime. As a hand check, the six eligible primes below 50 are 7, 17, 23, 31, 41 and 47. Their least nonresidues are respectively 3, 3, 5, 3, 3 and 5.

Lean 4.36 proves the fixed-rank law from the prime number theorem in arithmetic progressions and quadratic reciprocity. In each reduced class c modulo a multiple m of four, every prescribed square/nonsquare pattern on k distinct odd primes coprime to m has density 1/(φ(m)·2ᵏ) among all primes. The supplement for 2 then gives the rank law. The countable transfer proves the law for an arbitrary fixed set of values. The staged statements for ρ, its tails and each prime-bit coordinate are proved for their original counts with strict cutoffs X. For a hand check, ℓ(P) = 3 has limiting proportion 1/4 among all odd primes and 1/2 among eligible primes. The same binary-tail law holds in each individual unresolved class of the prediction modulus. [Prime-density theorems](../RokickiConstantPNT/LeastNonresidue.lean) · [Checks against the original statements](LeastNonresidueTargets.lean) · [Discrete-law transfer](../RokickiConstant/General/DiscreteLawTransfer.lean)

One numerical quantity measures the approximation for *every* set of odd-prime values simultaneously. At cutoff X write uₙ for the observed fraction of eligible moduli with ℓ(P) = rₙ and vₙ = 2⁻ⁿ. Their total variation distance is δ_X = ∑ₙ max(uₙ−vₙ,0). This is the largest absolute difference between the empirical and geometric proportions over all sets of odd primes. The finite set where uₙ > vₙ attains it. In particular δ_X bounds the error in every prime-bit proportion at once. Exact enumeration gives the following values.

| Strict cutoff X | Eligible primes | Exact δ_X | Odd primes with excess empirical mass |
|---|---:|---:|---|
| 100,000 | 4,783 | 1167/153056 | 3, 5, 7, 11, 13 |
| 1,000,000 | 39,221 | 1381/627536 | 3, 5, 7, 11 |
| 10,000,000 | 332,213 | 6011/6074752 | 3, 5, 7, 13, 17, 19 |

For fixed K the distance is at most ∑ₙ₌₁ᴷ |uₙ−vₙ| + 2⁻ᴷ. To see this, sum the deficits max(vₙ−uₙ,0), whose total equals the sum of the excesses. The atom law makes each of the first K discrepancies tend to zero. Sending K to infinity gives uniform convergence across sets, even when the set changes with the cutoff. This is an on-paper strengthening of the checked fixed-set transfer. Convergence of the mean of the unbounded statistic ℓ(P) also requires control of its large values.

### Which part of Erdős's mean needs a tail estimate?

**Erdős’s classical mean formula is proved unconditionally on Lean 4.36.** The odd-prime mean of the genuine least nonsquare tends to $S=\sum_{n\ge1}p_n/2^n$. Restricting to odd prime moduli at which two is a square gives $2(S-1)$. The final declarations `fullMean_proof` and `eligibleMean_proof` passed independent fresh compilation and stock kernel replay with only `propext`, `Classical.choice`, and `Quot.sound`. On the prepared research pin, run `bash research/check-least-nonresidue-mean.sh` from the project root to compile the research prerequisites in an isolated local directory and replay the endpoint. [Formal statements and proof](LeastNonresidueFullMean.lean) · [Reproduction script](check-least-nonresidue-mean.sh)

Below $L=\lfloor(\log X)/160\rfloor$, every rank under consideration can be tested using a modulus at most $\lfloor X^{1/16}\rfloor$. A square sieve in each allowed progression gives the geometric rank factor $2^{-(N+1)}$ for the $N$th odd prime (index zero gives three). After weighting and summing, the additive error normalized by $X/\log X$ is at most $384(\log X)^3/\sqrt X$ eventually. The weighted geometric rank tail tends to zero. The middle- and high-range bounds below account for all larger values. [Uniform progression sieve](LeastNonresidueProgression.lean) · [Sieve denominator](LeastNonresidueSmallSieve.lean) · [Actual prime ranks](LeastNonresidueLowRank.lean) · [Low first moment](LeastNonresidueLowTail.lean)

For the mean over all odd prime moduli below X, write μ_X for the empirical mean of ℓ(P). Write μ_X,k for the mean after keeping ℓ(P) = 2 intact and replacing every odd value r by its lowest k bits. For each fixed k the resulting statistic takes only finitely many values. Summing its possible values times their frequencies proves μ_X,k → Sₖ from the checked fixed-set law, including k = 0 with S₀ = 1. As k grows, the empirical sections increase to μ_X. Hence for every ε > 0, eventually μ_X > S − ε. This lower bound follows from the fixed-rank law and the checked convergence Sₖ → S.

Lean proves that μ_X → S is equivalent to the following condition. For every ε > 0 some K makes μ_X − μ_X,k < ε at **every** cutoff X and depth k ≥ K. Such a bound gives the upper estimate by fixing K and taking X to infinity. Conversely, assuming the full mean formula, choose a fixed depth k₀ with S − Sₖ₀ < ε/2. The difference μ_X − μ_X,k₀ then tends to S − Sₖ₀, so it is below ε at every sufficiently large X. Increasing the depth can only decrease the difference. At the finitely many smaller cutoffs all sampled prime values fit exactly once the depth is large enough. Erdős's 1961 paper proves the full mean using a large-sieve argument for the large least nonresidues. Lean 4.36 proves the bounded-section limits for every k, the unconditional eventual lower estimate, and the equivalence with uniform tails. It also bounds the discarded mean at each X by 2⁻ᵏ times the empirical second moment of ℓ(P). An eventual bound on that second moment therefore suffices. [Formal mean and tail theorems](LeastNonresidueMean.lean) For a hand check, below 8 the least nonresidues at 3, 5 and 7 are 2, 2 and 3. The full mean is 7/3 and its one-bit section is 5/3. [Lean target statements](LeastNonresidueMeanTargets.lean) · [Erdős, equations (3), (7) and (15)](https://www.renyi.hu/~p_erdos/1961-23.pdf)

For a growing threshold $y$, let $E(X,y)$ count odd prime moduli $P<X$ with $\ell(P)>y$. If $D$ is any nonempty family of distinct squarefree products at most $z$ of primes $q\le y$ congruent to one modulo four, then $E(X,y)\le X/|D|+z^2$. Reciprocity makes every test character equal to one at those moduli. Distinct products have zero correlation over a complete joint period, and the last partial period costs at most $z^2$. For every fixed nonnegative integer $r$, the pinned prime number theorem modulo four gives $E(X,y)\le Xr!(8\log y/y)^r+y^{2r}$ for every sufficiently large $y$, simultaneously for all $X$. Multiplying by $2y$ bounds the unnormalized first moment restricted to $y<\ell(P)\le2y$. At $X=5000$, $y=13$, independent enumeration gives precisely 1559 and 2999, both with least nonresidue 17. The finite and growing count estimates passed independent stock kernel replay on Lean 4.36. [Finite sieve](LeastNonresidueSieve.lean) · [Growing threshold and first-moment range](LeastNonresidueSieveRange.lean)

Lean 4.36 also proves that every sufficiently large prime satisfies $\ell(P)^{100}\le P^{33}$. For shifts $A$ in a finite field of odd characteristic, the exact quadratic-character second moment is $|A|(|F|-|A|)$. Translating a prefix of length $n$ by each of $H$ short shifts gives $H\sum_{j<n}\chi_P(j)\le H^2+\sqrt{nHP}$. Smooth-number counting gives the competing lower bound when all small primes are squares. Two reciprocal-prime windows contribute at most $49/100$, via an elementary weighted Mangoldt estimate. The genuine first moment above the integer ninth root of $X$ is $o(X/\log X)$. The same conclusion holds from any growing $L(X)$ with $\log X\le C L(X)$ eventually up to that ninth root. All these results passed independent kernel replay. The bound for the middle interval before taking limits is $9216X/(L\sqrt L)+2U^7$. [Pointwise exponent](LeastNonresiduePointwise.lean) · [Exact shift moment](QuadraticCharacterShift.lean) · [Prime windows](MangoldtReciprocalWindow.lean) · [High range](LeastNonresidueHighTail.lean) · [Middle range](LeastNonresidueMiddleTail.lean)

The full identity is classical. Montgomery and Vaughan’s Theorem 19.11 proves it directly with moment exponent γ=1, and supplies the stronger second-moment input at γ=2. Their hypothesis is ℓ(p) < p^(δ+ε) for every ε > 0 and all sufficiently large primes p, with fixed γ < 1/δ. Burgess’s Theorem 2 gives ℓ(p) = O(p^α) for every fixed α > 1/(4√e), which implies the hypothesis with δ = 1/(4√e) by absorbing the constant into the exponent. Formula (19.13) bounds the number with ℓ(p) ≥ pⱼ by O(x/(2ʲ log x)) uniformly for pⱼ ≤ (log x)/2. Theorem 19.9 bounds the count with ℓ(p) > (log p)ᵃ by x^(2/a+o(1)) for fixed a > 2. The moment proof combines the moderate range and this exceptional-prime estimate with the individual bound. Its first and second empirical moments both tend to ∑ⱼ≥₁ pⱼ^γ/2ʲ. The paper sums over 2 < p ≤ x and normalizes by π(x). At strict integer cutoff X use x=X−1; the odd-prime denominator is π(x)−1 and π(x)/(π(x)−1) tends to one. These published estimates give a separate proof of the mean. The Lean first-moment proof uses the finite progression and quadratic-character estimates above. [Montgomery–Vaughan, §19.2, equations (19.13)–(19.15)](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) · [Burgess, Theorem 2](https://www.cs.umd.edu/~gasarch/TOPICS/res/burgess.pdf) · [Erdős, original mean formula](https://www.renyi.hu/~p_erdos/1961-23.pdf)

The full population consists of all odd prime moduli. The eligible half consists of the odd prime moduli where two is a square. Let qₓ be the fraction having ℓ(P) = 2. For X ≥ 4 the eligible mean equals (μₓ − 2qₓ)/(1−qₓ), with Lean’s zero-denominator convention at the smallest cutoffs. Since qₓ → 1/2, the eligible mean tends to 2(S−1). At X=8, qₓ=2/3 and the only eligible modulus is 7, with ℓ(7)=3. Lean 4.36 supplies both limits unconditionally. The implication `means_of_secondMomentLaw` also records the classical alternative using the second moment. [Population and normalization](LeastNonresidueMean.lean)

On Lean 4.36 the empirical rank distribution converges in total variation weighted by the prime value. Every real statistic bounded in absolute value by that prime shares the same finite-cutoff error bound. The mean conditional on the least nonsquare being 3 modulo 4 has limiting denominator ρ/2 among all odd primes. At cutoff 8, precisely modulus 7 qualifies, with least nonsquare 3. Complex statistics bounded in norm by the prime value also converge, including the statistic qχ(q) for every Dirichlet character. [Weighted law](LeastNonresidueWeightedLaw.lean) · [Conditional mean](LeastNonresidueClassMean.lean) · [Character mean](LeastNonresidueCharacterMean.lean)

### Prime counts at evenly spaced thresholds

Write M = 2ᵏ with k ≥ 1 and aₘ = π(mM) for m ≥ 1. [Proofs and hand check](prime-count-thresholds.md) Two identities checked on Lean 4.36 and 4.33 express the bit-section remainder and the individual coordinate using exactly the same counts.

    S − Sₖ = M ∑ₘ≥₁ 2^(−aₘ),        ρₖ = 2 ∑ₘ≥₁ (−1)^(m+1) 2^(−aₘ).

For the first identity write rₙ − (rₙ mod M) as M times the number of positive thresholds mM below rₙ. The first one-based odd-prime index beyond threshold mM is aₘ. This includes the threshold 2. Interchange the nonnegative sums and use ∑ₙ≥ₐ 2⁻ⁿ = 2¹⁻ᵃ. The factor 1/2 comes from the initial prime in S. The second identity follows by subtracting the corresponding remainder at 2M, using Sₖ₊₁ − Sₖ = (M/2)ρₖ. Absolute convergence follows from the positive identity. With G(z) = ∑ₘ≥₁ 2^(−π(2m)) zᵐ this gives S = 3/2 + 2G(1) and ρ = −2G(−1).

At every fixed h ≥ 1, the tail starting at m = h is asymptotic to its first term as M tends to infinity through powers of two. The prime number theorem gives π((h+1)M) − π(hM) → ∞ and π(2u) − π(u) ≥ 2 for every sufficiently large u. Grouping m ≥ h+1 into intervals [2ᵗ(h+1), 2ᵗ⁺¹(h+1)) bounds that entire tail by 2(h+1)·2^(−aₕ₊₁). In particular the second term M·2^(−π(2M)) gives the asymptotic size of the positive error after subtracting the leading term of S−Sₖ. The alternating coordinate has the same second correction in relative units, with opposite sign. Both fixed-h limits and the two exact sums have independent kernel checks on both pins, including the sign and normalization of the second correction. [Relative limits](PrimeThresholdRemainders.lean)

For a finite check, retain N odd primes and stop the threshold sums at m = ⌊r_N/M⌋. Scale the remainder by 2ᴺ⁺¹ and the coordinate by 2ᴺ. Each threshold contributes the integer 2^(N+1−aₘ)−1, multiplied by M for the remainder and by (−1)^(m+1) for the coordinate. These identities agreed with direct prime-bit sums in 816 cases covering k = 1,…,12 and N = 1,…,64, 100, 256, 1000, 4000. With k = 2 and N = 5 the thresholds are 4, 8 and 12. Their contributions are 15, 3 and 1. The remainder is 4(15+3+1)/64 = 19/16 and the coordinate prefix is (15−3+1)/32 = 13/32.

### Testing the Erdős question against its prime-power variants

For a positive integer t, Erdős also asked about the sum with numerator pₙᵗ. The closed prime theorem locates its first irrational finite-bit section for **every t**. Keep the first numerator 2ᵗ intact. For odd t the first nonconstant section is at two bits and equals 2ᵗ⁻¹ + 1/2 + ρ. For even t write t = 2ᵉu with u odd and set h = e+3. Every odd t-th power is 1 modulo 2ʰ⁻¹. Modulo 2ʰ its other possible value is 1+2ʰ⁻¹, occurring exactly at odd residues 3 and 5 modulo 8. Indeed, for odd r > 1 we have v₂(rᵗ−1) = v₂(r−1)+v₂(r+1)+e−1, by factoring successive differences of squares. The first two valuations sum to three exactly for r ≡ 3,5 (mod 8). Thus the first nonconstant section equals 2ᵗ⁻¹ + 1/2 + 2ʰ⁻² C, where C uses the binary digits [rₙ mod 8 ∈ {3,5}]. This is the indicator of quadratic character value −1 for the character (2/r). In both parity cases the classification gives irrationality at every bit depth from the first nonconstant section onward. Irrationality of each infinite prime-power sum remains a separate target. [Erdős (1988), p. 103](https://renyi.hu/~p_erdos/1988-22.pdf)

More generally, for an integer polynomial P of positive degree d, the exact last constant depth is v₂(g), where g is the positive greatest common divisor of P(1+2j)−P(1) for 1 ≤ j ≤ d. At least one of these differences is nonzero by the root bound. To see that these d evaluations suffice, expand Q(x) = P(1+2x)−P(1) in the binomial polynomials with coefficients ΔⁱQ(0). Each coefficient is an integer combination of the d evaluations and Q(0) = 0. Thus g divides every Q(x) for natural x. Every odd residue is represented by such an input, and Dirichlet's theorem supplies primes in every odd residue class modulo 2ᵏ. The weighted-sum classification applies at each nonconstant depth. The general integer-polynomial characterization remains on paper. The power case has an independent Lean proof by successive squaring. [Power residues](PrimePowerSections.lean) · [Closed prime theorem](external/PrimePowerSections.lean)

The generating function H(z) = ∑ₙ≥₁ 2⁻ⁿz^(pₙ) packages the limiting law of the least quadratic nonresidue. It gives H(i) = −1/2 + i(1/2−ρ), since the first prime contributes −1/2 and each odd prime contributes ±i times its mass. Its first derivative from inside the disk at 1 gives S. More generally each prime-power sum is the boundary value at 1 of (z d/dz)ᵗH. Every derivative series converges uniformly on the closed disk by the polynomial upper bound on pₙ and the geometric weights. Since pₙ/n tends to infinity, the radius is one and Fabry's gap theorem gives a natural boundary all around the disk. This is a second function, with primes as exponents. Its smooth boundary values include the rational numbers H(1) = 1 and H(−1) = 0, so knowing its natural boundary alone cannot decide the arithmetic of its boundary values or derivatives. H(i) and the inward radial derivative H′(1) have independent Lean 4.36 and 4.33 kernel checks. The all-order and Fabry statements here remain on paper. [Exact boundary statements](PrimeExponentFunction.lean) · [Hand checks](prime-count-thresholds.md) · [Fabry's gap theorem, Schlage-Puchta](https://www.dml.cz/bitstream/handle/10338.dmlcz/107844/ArchMathRetro_038-2002-4_7.pdf)

### What the truncation error measures among prime moduli

Let P range over prime moduli for which 2 is a square. Retain the one-based odd-prime numbering r₁ = 3 and set r₀ = 2 for this paragraph. For every fixed N ≥ 0, the normalized error E_N is the limiting proportion with ℓ(P) ≡ 3 (mod 4) **among the primes with ℓ(P) > r_N**. The denominator of this conditional proportion has relative density 2⁻ᴺ among eligible primes. For j ≥ 1 the conditional mass of ℓ(P) = r_(N+j) is exactly 2⁻ʲ by Erdős's fixed-index density. Summing the terms with r_(N+j) ≡ 3 (mod 4) gives E_N by the checked binary-tail identity. The geometric bound for omitted ranks justifies the sum. Lean 4.36 checks the cutoff formula for every N. [Prime-density proof](../RokickiConstantPNT/LeastNonresidue.lean) · [Erdős, equation (7)](https://www.renyi.hu/~p_erdos/1961-23.pdf) · [Formal binary tails](../RokickiConstant/General/Decoding.lean)

There is an exact answer to how well a finite congruence rule can predict the event. Set Q_N = 8∏ᵢ₌₁ᴺ rᵢ. A rule can use the entire class of P modulo Q_N. The smallest limiting fraction of misclassified eligible primes over all such rules is

    2⁻ᴺ min(E_N, 1−E_N) = min_{a∈ℤ} |ρ−a/2ᴺ|.

On every invertible eligible class, quadratic reciprocity fixes which of r₁,…,r_N are squares. If any is a nonsquare, the first one gives the answer exactly. The unresolved classes, on which all are squares, have total relative mass 2⁻ᴺ. Within **each** one of these classes the remaining odd primes have independent, equally likely signs in the fixed finite-dimensional sense. For a fixed finite list of new odd primes and a fixed class modulo Q_N, quadratic reciprocity prescribes half the nonzero residue classes at each new prime for each requested sign. The Chinese remainder theorem multiplies these counts, and the prime number theorem in arithmetic progressions gives each lift equal relative weight. The finitely many moduli dividing the product have density zero. The same geometric truncation then gives success probability E_N for the label “3 modulo 4” on each unresolved class. Assigning its majority label attains the minimum. Since 2ᴺρ is irrational, there is no tie. The equality with nearest-dyadic error follows from E_N = {2ᴺρ}. More generally, the rational-density obstruction gives a positive lower density of disagreement for every fixed finite union of ordinary residue classes. On all odd primes its density is ρ/2, whereas a finite union of residue classes has rational relative density. The precise minimum above applies to Q_N. [PNT in reduced residue classes](../RokickiConstantPNT/DigitDensity.lean)

For N = 2 the modulus is 120. If 3 is a nonsquare, predict “yes”. If 3 is a square and 5 is a nonsquare, predict “no”. Otherwise predict “yes”, since E₂ = 4ρ−2 > 1/2 (the first four bits of ρ are 1011). The limiting disagreement is 3/4−ρ, about 0.04960. Among the 39,221 eligible primes below one million, exactly 1,900 disagree. Of the 9,749 eligible primes with ℓ(P) > 5, exactly 7,849 have ℓ(P) ≡ 3 (mod 4). Euler's criterion and quadratic reciprocity give identical signs at every candidate examined. The 16 eligible unit classes modulo 120 split equally among the four sign combinations for 3 and 5.

The census uses the existing segmented sieve with half-open, disjoint prime ranges. Reproduce the benchmark with `python3 -I -B scripts/least_nonresidue.py --tests 2 --by-class --range '0:10^6'`. For the direct residue rule, use `--modulus 60` in place of `--tests 2`. The JSON output gives exact counts, the first tested nonsquare on each occupied class, and the number of disagreements with the actual outcome. Counts outside the unit classes include the exceptional prime itself. The test suite compares Euler's criterion with direct squares at small moduli and with a separate Jacobi-symbol routine on higher disjoint ranges. [Census CLI](../scripts/least_nonresidue.py) · [Independent CLI tests](../tests/test_least_nonresidue.py)

For a per-class numerical check, the four unresolved residue classes modulo 120 are 1, 49, 71 and 119. Each table entry counts the prime moduli in that class with “yes” and “no” outcomes for the actual least nonsquare, in that order. The prediction within each of these four classes is “yes”. At the million cutoff an independent sieve and successive-integer Euler tests reproduced every cell, including the resolved classes.

| Strict cutoff | 1 modulo 120 | 49 modulo 120 | 71 modulo 120 | 119 modulo 120 |
|---|---|---|---|---|
| 100,000 | 234 / 52 | 236 / 56 | 248 / 58 | 232 / 57 |
| 1,000,000 | 1,965 / 461 | 1,931 / 460 | 1,977 / 500 | 1,976 / 479 |
| 10,000,000 | 16,610 / 4,062 | 16,540 / 4,107 | 16,640 / 4,163 | 16,623 / 4,080 |

The optimal rule has a simple implementation. If all N tested odd primes are squares, predict the residue class of the **next untested odd prime**, r_(N+1). Its bit is the first digit of E_N. The tail lies strictly on the corresponding side of 1/2 because both digits recur. Equivalently the prediction uses min(ℓ(P), r_(N+1)) modulo 4. For a prime dividing Q_N this convention still defines a prediction from ℓ(P), and the finite exceptional set has zero density; a congruence-based implementation tests quadratic characters on invertible classes.

Let e_N be the optimal limiting fraction of errors. Learning the next prime's sign reduces the error strictly exactly when r_(N+1) and r_(N+2) differ modulo 4. To see this, write d = d_(N+1) and t = E_(N+1). Then E_N = (d+t)/2, so 2^(N+1)e_N equals t for d = 0 and 1−t for d = 1. In contrast 2^(N+1)e_(N+1) is the smaller of t and 1−t. The gain is zero when the two bits agree and is 2⁻⁽ᴺ⁺¹⁾|2t−1| when they differ. In particular the pattern of strict improvements is exactly the stream of prime gaps congruent to 2 modulo 4. The nearest-dyadic-error form of this assertion concerns ρ directly and can be formalized independently of the analytic density theorem. A hand check is that passing from tests through 5 to tests through 7 gives no improvement, since 7 and 11 are both 3 modulo 4. This compares optimal limiting error fractions. Summing the normalized nearest-dyadic errors gives two-sided bounds in terms of the number of adjacent prime gaps congruent to 2 modulo four and, using the positive proportion of three-prime runs, a strict upper bound below 1/3 for the limiting upper mean. [Finite identities and analytic inputs](tail-discrepancy.md#nearest-dyadic-errors-and-prime-gaps)

**Adaptive prime tests.** Even if the prime used for the next quadratic-residue test can be chosen after seeing the earlier answers, no deterministic strategy making at most N tests can have smaller limiting error among eligible moduli. Here each query chooses an odd prime q as a function of the previous answers and asks whether q is a square modulo P. The strategy receives no other information about P. A finite decision tree uses finitely many primes, so the exceptional moduli equal to one of them have zero density. A fresh test still splits its current class of sign histories in half by the fixed finite sign law above. A repeated test has a known answer. Prune repeated queries and pad shorter paths with fresh queries to obtain 2ᴺ leaves of equal relative density. Consequently the predicted-positive set has density a/2ᴺ for an integer a. The disagreement set has lower relative density at least |ρ−a/2ᴺ|, by taking the absolute difference of the two event counts at each cutoff. The initial N primes attain the nearest-grid distance: their optimal prediction differs from the actual event on only one side of the unresolved class. Thus the sharp error e_N is optimal even over adaptive choices of prime. The lower bound only needs the density of the target and the possible output densities of the tests. It applies without supposing that each disagreement density exists. The upper bound supplies an actual limiting density.

An independent finite check took all 4,096 sign assignments on the first twelve odd primes, assigning the class of 43 when all twelve were squares. The resulting model has positive share 2,869/4,096. An exhaustive recursion minimizing mistakes over the choice of the next untested prime on each branch gave 1,227, 821, 203, 203 and 53 mistakes for budgets zero through four. Each is exactly the distance to the nearest admissible predicted count. These are finite-model counts. [Sharp bound on actual primes](AdaptivePrediction.lean)

Lean 4.36 proves the same sharp bound when a question may test **any fixed nonzero rational number** for being a square modulo P. The choice at each node may depend on earlier answers. Across a finite tree, discard the finitely many P dividing a numerator or denominator. By multiplicativity, each answer is a parity of the square/nonsquare bits of the odd prime factors and, for a negative rational, the bit for −1. The factor 2 always has square sign among eligible P. The two eligible classes modulo eight, 1 and 7, have equal weight and opposite signs for −1. Within either class the finite-prime signs are uniform by the checked finite-sign theorem. Thus a path of at most N tests imposes at most N linear equations over the two-element field. An inconsistent path has mass zero, and a consistent path of rank h has mass 2⁻ʰ. Every deterministic yes/no output therefore has limiting mass an integer multiple of 2⁻ᴺ, including for trees with dependent or repeated questions. Its disagreement with the true target has lower limiting mass at least the distance of ρ to that grid. The original first-N-prime rule attains the bound. This extends the optimality theorem to composite tests without requiring independence of the tests themselves. A finite hand-checkable model uses all 64 sign assignments for 3 through 17 with fallback label from 19. There are 45 positive labels. Exhaustively allowing any of the 63 nonzero parities at each node gives minimum mistake counts 19, 13, 3, 3 and 1 for zero through four questions. The formal proof averages signed characters over the subgroup of eligible reduced residues and realizes the optimum with an explicit tree on the first N odd primes. Below 75 the one-test tree errs at 71 alone among eight eligible primes, while the two-test tree makes no errors. [Dyadic acceptance law](AdaptiveSquareResidues.lean) · [Lower bound and attaining tree](AdaptivePrediction.lean)

Lean 4.36 verifies the infinite-tail law within each unresolved class of Q_N, the lower bound on the error for every rule on Q_N, and an explicit attaining rule. The four classes modulo 120 and their common limit 4ρ−2 have a separate kernel check. [Prediction theorems](../RokickiConstantPNT/LeastNonresiduePrediction.lean) · [Concrete checks](LeastNonresidueMod120.lean)


### The best prediction from any fixed modulus

Let m be any positive integer. Among eligible prime moduli P, observe only P mod m and predict whether ℓ(P) is 3 modulo four. Lean proves the sharp limiting error for **every** positive m and supplies an explicit rule attaining it. If four does not divide m, put K = 0. Otherwise, let r_(K+1) be the first odd prime that does not divide m, so that every earlier odd prime divides m. Such a prime exists since m has only finitely many prime factors. The minimum limiting error is exactly e_K = 2⁻ᴷ min(E_K,1−E_K). The minimum is attained by testing just those first K signs and using the label of r_(K+1) if they are all squares. Later prime factors of m and powers of its prime factors cannot improve this error.

For four dividing m, the residue of P gives every one of those initial K signs by reciprocity, outside the finite set of P dividing m. Partition further into eligible reduced classes modulo lcm(8,m). If an earlier nonsquare is found, the answer is certain. In every remaining class r_(K+1) is coprime to the enlarged modulus. The finite-sign theorem makes it a nonsquare with conditional frequency exactly one half. On that half the target has the label of r_(K+1), whatever constraints the modulus puts on later primes. Predicting this label is therefore optimal in the class. More precisely, changing the prediction there changes the mistake count by twice the count of the original correct predictions minus the class size. Its normalized lower limit is nonnegative. Summing over the finitely many classes proves the lower bound without assuming convergence of each rival's error. The attaining rule depends only on P mod m, and its unconditional error among eligible P is the checked cutoff law multiplied by the surviving mass 2⁻ᴷ.

If four does not divide m, write m as an odd number or twice an odd number. Fix a reduced odd-part class and refine it further to fix P modulo three. Adjoining P ≡ 1 or 7 modulo eight gives two compatible progressions of equal prime density by the Chinese remainder theorem and the prime number theorem in progressions. Both are eligible. The sign of 3 is opposite in these progressions by reciprocity, since its other factor, the sign of P modulo three, is fixed. Thus in every occupied eligible class modulo m, fully half already have ℓ(P) = 3. Always predicting “yes” attains the minimum 1−ρ.

Lean also proves that the error of each fixed residue rule has an ordinary limit. For a fixed prefix length L, replace the target by the verified attaining rule modulo Q_L. Its disagreement with the given rule is periodic outside finitely many primes, and hence has a limiting eligible proportion by the prime number theorem in progressions. At every cutoff the absolute difference of the two disagreement fractions is at most the fraction where the true target differs from the replacement. This last fraction tends to e_L. The upper and lower limits of the original disagreement therefore differ by at most 2e_L for every L. As e_L ≤ 2⁻⁽ᴸ⁺¹⁾, they agree. Moreover the limiting error computed with the periodic replacement is within e_L of the true limiting error for every fixed modulus and rule. This supplies the existence step beyond the positive lower density from the rational-density obstruction.

Three exact cases can be checked by hand.

| Information supplied by m | Sharp limiting disagreement |
|---|---|
| 12 does not divide m | 1−ρ, about 0.29960 |
| 12 divides m and 5 does not divide m | ρ−1/2, about 0.20040 |
| m = 60 | 3/4−ρ, about 0.04960 |

For the first row when four divides m, three is the missing odd prime. For the third row, 7 is the missing prime and the first four digits of ρ are 1011. Lean separately checks the exact lower bound for every rule modulo 60 and an explicit rule attaining it. [Modulo 60 proof](LeastNonresidueMod120.lean) Among eligible P the rule on P mod 60 predicts “no” exactly in classes 13, 23, 37 and 47. Indeed 3 must be a square (P ≡ ±1 modulo 12) and 5 a nonsquare (P ≡ ±2 modulo 5). Every negative prediction is correct. With strict cutoff one million an independent sieve and successive-integer Euler tests give 9,828 correct negative predictions, 27,493 correct positive predictions, 1,900 false positives and zero false negatives. In particular 60 is the smallest modulus attaining the third rate. Modulus 924 = 4·3·7·11 still achieves only the second rate, despite revealing the signs of 7 and 11. Modulus 385 = 5·7·11 gives the first rate.

The first missing sign need not be the only undetermined sign. When four does not divide m, a later sign can be known, for example the sign of 5 when 5 divides m. The first sign remains equally split and always predicting yes is optimal. Ties can give other attaining rules. At m = 924 there are classes fixing 3 as a square and 7 as a nonsquare. In such a class the remaining fair sign at 5 decides between ℓ = 5 and ℓ = 7. The true proportion is exactly one half there. On the other hand, all multiples of 60 that are not divisible by 4620 have K = 2 or 3 and the same sharp rate as 60, because 7 and 11 are both 3 modulo four. An independent six-prime finite model, with fallback 19, confirmed the classification at 1,206 distinct moduli: 1 through 1,200, plus 1,848, 4,620, 20,020, 60,060, 510,510 and 2,042,040. As a separate check below 10⁷, the numbers of mistakes are 99,641 at m = 385, 66,413 at m = 924, 16,412 at m = 60 and 420, and 4,186 at m = 4620. [Reproducible census](../scripts/least_nonresidue.py)

An exact finite check used the 11,520 eligible units modulo 8·3·5·7·11·13, recording the first nonsquare among those five odd primes and assigning the label of 17 if all five are squares. For a supplied modulus m, the compatible units in this finite model are partitioned by their residue modulo the greatest common divisor of m and the model modulus. Each unit in a compatible fiber has equal weight by the Chinese remainder theorem. Taking the smaller label count in each cell gives the exhaustive optimum. It agrees with the initial-sign formula for all m from 1 through 240 and the ten moduli 385, 420, 840, 924, 1540, 42900, 60060, 85085, 120120 and 271320. There are 7,920 positive labels, and the exact finite mistakes as fractions of the population at m = 1, 12 and 60 are 5/16, 3/16 and 1/16. The theorem for the infinite prime population closes the original target by definitional equality. [Arbitrary-modulus proof](../RokickiConstantPNT/ArbitraryModulusPrediction.lean) · [Target and counting conventions](PredictionModulusTargets.lean) · [Kernel-checked sign law](../RokickiConstantPNT/LeastNonresidue.lean)

### Prediction when the size of the modulus is limited

For a modulus budget B, let D₀ = 1 and Dₖ = 4r₁⋯rₖ for k ≥ 1. Let K be the greatest k with Dₖ ≤ B. The verified arbitrary-modulus classification gives sharp disagreement e_K by the following arithmetic argument. Lean proves the exact finite budget frontier and the least modulus at every strict decrease. Lean also proves the logarithmic asymptotic for every sharp choice of errors across the budgets. [Budget asymptotic](PredictionBudgetLog.lean) [Finite budget and strict drops](PredictionBudget.lean) Indeed, any modulus revealing the first k signs must be divisible by four and by all k distinct odd primes when k ≥ 1. The product Dₖ suffices. Errors eₖ decrease weakly with k, so the most signs one can afford give an optimum, possibly shared with cheaper moduli. The least modulus attaining a newly improved error is Dₖ exactly when the kth and (k+1)st odd-prime digits differ. At the initial rate the least modulus is one. [Formal targets](PredictionBudgetTargets.lean)

| Available modulus m | Largest affordable K | Least depth with the same error | Exact sharp error |
|---|---:|---:|---|
| 1 ≤ m < 2⁸ | 2 | 2 | abs(ρ−3/4) |
| 1 ≤ m < 2¹⁶ | 5 | 4 | abs(ρ−11/16) |
| 1 ≤ m < 2³² | 8 | 8 | abs(ρ−179/256) |
| 1 ≤ m < 2⁶⁴ | 14 | 14 | abs(ρ−11475/16384) |
| 1 ≤ m < 2¹²⁸ | 24 | 22 | abs(ρ−2937691/4194304) |

The budget has a different scale from the number of square tests. Since rₖ ∼ k log k, summing log rⱼ yields log Dₖ ∼ k log k. Squeezing log B between log D_K and log D_(K+1) gives K ∼ log B / log log B. The nearest-dyadic approximation theorem gives eₖ^(1/k) → 1/2. Consequently −log(e_K) · log log B / log B → log 2. The Lean proof uses the logarithm of the primorial and the nearest-dyadic root limit. The finite table uses the nearest dyadic to ρ at each listed depth; the first 128 binary digits of ρ already certify the rounding in every row. [Nearest-grid theorem](../RokickiConstantPNT/OddPeriodApproximation.lean) · [Arithmetic targets](PredictionModulusTargets.lean)

### Which error rates can occur?

Every admissible rate occurs at all sufficiently large canonical levels. A finite test using the counts of wrong resolved classes and positive unresolved classes characterizes its first level. [Eventual and first-level proof](CanonicalEventual.lean)

Across all deterministic congruence rules and positive moduli, the Lean-verified range of limiting errors is exactly the values a+bρ strictly between zero and one with rational a,b and |b| ≤ 1. Lean proves both directions for the actual prime counts, constructs deterministic rules realizing every admissible value, and checks the rule with limiting error 1/4 modulo 24. [Exact prime-count theorem](SpectrumTransfer.lean) Lean also verifies the binomial multiplicity of each canonical rate for every depth. [Multiplicity theorem](SpectrumTransferMultiplicity.lean) All 65,536 yes/no rules on the eligible classes modulo 120 were enumerated, giving 65 distinct symbolic limiting errors with the predicted multiplicities. [Proof, examples and reproduction commands](prediction-spectrum.md) · [Lean targets](PredictionSpectrumTargets.lean)

[Recurrent prime words](RecurrentPrimeWords.lean) gives at least 2L recurrent length-L words for L ≥ 1 under Shiu modulo four on 4.36. [The local 4.33 adapter](external/RecurrentPrimeWords.lean) closes this premise. [Increasing-run words](IncreasingRunWords.lean) proves quadratic bounds and bounded doubling for Lau’s binary example. [Exact counting proof](IncreasingRunExact.lean) gives 1+L(L+1)/2 for all observed words, exactly 2L recurrent words for L ≥ 1, and a unique occurrence for every word containing two switches. The counting argument and the limitations of projection from a squarefree modulus are given in [the cross-base research note](cross-base-relations.md#what-survives-a-projection-to-the-prime-digits).

The genuine boundary of a long run constrains any rational affine relation between streams read at power-of-two bases. Two incompatible scaled start classes exclude the relation, including for distinct streams. For the increasing-run model, the classes 0 and 1 give rational independence of 1 and every pair of readings with exponents (1≤a<b). The prime application requires genuinely recurrent boundaries at incompatible absolute indices. The observed prime word 0010010 beginning at index 134 separately excludes both signed fifteenths relations with dyadic exponent at most 134. [Boundary theorem](CrossBasePowerReadings.lean) · [Increasing-run application](IncreasingRunPhases.lean) · [Prime-word certificate](CrossBasePrimeWord.lean) · [Finite boundary census](error-and-character-experiments.md#absolute-odd-prime-index-of-a-run-boundary)


A recurrent rational tail cluster constrains the dyadic exponent of an affine cross-base relation; incompatible clusters exclude that relation. This includes runs of a fixed periodic pattern beginning in different absolute index classes. The increasing-run model satisfies an overlap bound that excludes the bounded-preperiod repetitions required by the stammering criterion. Among the first 65,536 odd-prime digits, the finite scan excludes periods 48 through 12,483 for preperiod at most four times the period and repetition exponent at least 5/4. Arbitrarily long repetitions remain a separate question. [Cluster constraint](CrossBaseRationalCluster.lean) · [Periodic starts](CrossBasePeriodicStarts.lean) · [Stammering criterion and census](transcendence-evidence.md#bounded-preperiod-repetitions)


For the quadratic prime patterns used in Land's conditional construction for Erdős 251, the fixed-tuple sieve proves that deleting starts with any of finitely many unwanted prime offsets preserves the normalized main term. For each fixed block length with a positive lower main term, a bounded terminal gap tail occurs at a proportion tending to zero. A Cramér-type prime-gap bound and an upper bound $D a^m$ on $1+\log p_{n+m}$ at unbounded clean lengths, for fixed $1<a<\sqrt{2}$, suffice together for irrationality. Both assumptions remain unproved. [Exact cleanup and scope](gap-wheel.md#what-a-fixed-quadratic-block-can-establish)

For a character of exact order $h>1$, the rational rank of one together with its values read in any rational basis of the cyclotomic field is $1+φ(h)$ under the generic prime-run input on 4.36. The local 4.33 Shiu adapter gives the actual prime result. Order five modulo eleven gives five independent real numbers. [Coordinate rank](CharacterCoordinateRank.lean) · [Unconditional adapter](external/CharacterCoordinateRank.lean) · [Worked example](higher-order.md)

For each fixed $B,t$ the sum of $(\log p)^t/p$ over actual prime starts with $G_n≤B$ converges. For any fixed $A≥0$ its tail over $p≥X$ is bounded by $C_{B,t,A}/(\log X)^A$. A possible constant is the convergent total with exponent $t+A$; no numerical value is asserted. The proof starts with dyadic shells and the unconditional fixed-power gap count. [Brun-type series and tail](PrimeGapBrun.lean)

The coordinate-rank theorem applies to complex Dirichlet characters of exact order $h>1$, including imprimitive characters, by restricting their values to their cyclotomic image. For sums over the powers of the character having each fixed exact order, the rational rank is $τ(h)$, the number of positive divisors of $h$. The identity orbit has the rational value $1/(b-1)$ and each other orbit sum is irrational. [Complex character adapter](external/CharacterCoordinateRank.lean) · [Orbit rank](external/CharacterOrbitRank.lean) · [Examples](higher-order.md)

For the quadratic offsets $T_m$, factor-two Hardy–Littlewood base and one-extension estimates on the single diagonal $X_m=2^{m^6}$ imply the existence of a clean terminal prime with $1+\log p_{n+m}≤4m^6$. The actual singular series is positive precisely for admissible tuples and its convergence is proved locally. Together with a Cramér-type gap bound, the diagonal counting premise gives irrationality of the Erdős prime series. Both prime-distribution hypotheses remain open. [Precise dyadic estimates and theorem](QuadraticGapDiagonal.lean) · [Constants and comparison with Land](gap-wheel.md#a-diagonal-hardylittlewood-hypothesis-using-only-one-added-offset)

Across the full character group, summing the readings over all generators of each cyclic subgroup gives a rationally independent family, with distinct entries even for different subgroups of the same order. For modulus 16 there are six entries, including the two order-four generator pairs. The original-prime declarations `External.characterGeneratorRank` and `External.characterGeneratorRank_sixteen` passed independent stock replay on the external pin. [Formal subgroup rank](CharacterSubgroupRank.lean) · [Original-prime adapter](external/CharacterSubgroupRank.lean) · [Modulo 16 hand calculation](higher-order.md)


The native-modulus coefficient criterion groups characters by their lifted cyclic subgroup, with the phase correction for each omitted prime. It gives independence of 1, the original $\rho$, and the native mod-five nonsquare reading. More generally, 1 and the native signed series of all primitive nonprincipal rational-valued characters form a rationally independent family. Every finite support can be lifted to a common modulus. [Verified native character results and hand fixtures](higher-order.md)

The original prime series of digits admits no affine polynomial identity $F(z)=Q(z)+\sum_{i>0}P_i(z)F(z^{k^i})$ for any integer $k\ge2$ over any field. The closed declaration is `External.not_hasAffineMahlerEquation`. [Formal target and hypotheses](transcendence.md)

For every nonconstant rational weight on the reduced residue classes, the original native prime readings and their radix dilates are independent together with 1 over the characteristic-zero rational function field. [Full statement and hypotheses](external/MahlerRationalWeights.lean)


### Joint quartic and quadratic first failures

Theorem `strict_class_three_limit` gives the conditional ratio 3(ρ−2F(1/4)) on quartic-eligible primes whose first quadratic and quartic failures differ. Infinite rank transfers, event subtraction and the reduction to positive splitting passed independent 4.36 replay. The Gaussian fourth-power kernel passed both pins; the exact mixed Kummer-subgroup field degree and unconditional complete-splitting asymptotic separately passed 4.33. The explicit mixed polynomial has absolute degree 8·4ᶠ·2ˢ. Its reduction detects complete splitting outside a finite exceptional set, giving the closed 4.33 theorem `finiteSplittingLaw`. The closed [genuine least-value theorem](external/QuarticLeastValues.lean) compares the eligible class-three density ρ to the irrational class-three density 3(ρ−2F(1/4)) among eligible primes with T₄<T₂. The external quartic declarations passed individual isolated kernel replays. The combined offline launcher at commit 6293a5d rebuilt the quartic modules and completed all seven kernel replays with exit status zero. The 24-prime interval and the closed original-digit real law for all dyadic radices at least four passed independent review. The finite census uses P < 1,000,000. [Density and hand checks](quartic-nonresidues.md) · [Original real bias law](external/CrossBaseBias.lean)

The complex-character Mahler law and algebraic-weight Mahler law have independent replays on both pins, including the principal character geometric identity. The general sparse-repunit family also has independent dual-pin replay, with 127 dividing the binary coefficient at k = 2, L = 7, m = 5461. [Mahler theorem](external/MahlerAlgebraicWeights.lean) · [Repunit obstruction](external/CrossBaseRepunit.lean)

The real error curve, the decoder for the prime digits from a single radix, and the asymptotically optimal precision ratio for a single fixed seed passed independent verification on both pins. [Statements and precision conventions](cross-base-bias.md)

The octic-eligible population has absolute natural prime density 1/16. Its field has degree 16 because the class of 2 has order four in the eighth-power quotient of ℚ(ζ₈). The genuine prime count and canonical degree passed independent 4.33 replay, and the power class and abelian fourth-root exclusion passed both pins. [Octic density](external/OcticEligibility.lean) · [Field calculation](DyadicTwoKernel.lean)

For every integer radix b ≥ 3 there is one fixed seed for which the ratio of the measurement gap to the optimal prediction error tends to 2(b−1)/(b−2). The seeded gap is eventually positive. Both pins have independent replay. [Statement and finite fixtures](cross-base-bias.md)


The genuine least eighth-power nonresidue law passed independent stock Lean 4.33
replay at 186e94c. Among primes $P\equiv1\pmod8$ for which 2 is an eighth
power, the least nonsquare has class-three density ρ. Among the fraction $3/7$
with $T_8<T_2$, the density is the irrational $D_8$, between 0.4470874 and
0.4470876. The quartic eligible population gives $D_4$ between 0.4835492 and
0.4835495. [Closed theorem](external/OcticLeastValues.lean) ·
[Exact intervals](CrossBaseBias.lean) · [Census and conventions](quartic-nonresidues.md).


For every fixed k ≥ 2, `dyadic_leastValueBiasLaw` proves the corresponding
three relative limits for the genuine least nonresidues. For k ≥ 3 the
absolute positive-test density equals the reciprocal of
$2^{2k-2}\prod_i 2^{e_i}$, where $0\le e_i\le k$; quartic eligibility has
absolute density 1/8. All five modules at 516974e passed independent stock
4.33 replay, including literal k = 2 and k = 4 callers. At k = 4 the single
sixteenth-power test on 3 has absolute density 1/1024.
[Finite splitting](external/DyadicPositiveSplitting.lean) ·
[Actual least values](external/DyadicLeastValueFamily.lean).

The genuine sixth-power comparison at 9c2f930 passed independent 4.33 stock
replay. The eligible density is 1/12 among all prime moduli. Within that
population the strict failure event has density 2/5, and conditioning on it
gives $D_6=5(\rho-3F(1/6))/2$ strictly between $D_8$ and $D_4$.
Irrationality of this sixth-power value remains open.
[Actual least-value law](external/SexticLeastValues.lean) · [Numerical enclosures](CrossBaseBias.lean).

For the original Erdős series, every proposed reduced denominator is subject
to the [modular block inequality](GapCarry.lean). A 64-gap block below one
million excludes denominators through 560580. The [finite-packet
criterion](GapCarryPackets.lean) would prove irrationality from matching
prime packets at unbounded scales. [Shiu's theorem](external/GapCarryShiu.lean)
supplies arbitrarily late genuine exits for each fixed length and modulus.
The requisite subsequent packet remains a prime-distribution input.
[Exact denominator certificate](GapCarryFixture.lean) · [Hand checks](gap-wheel.md).

For the Erdős carry test, a rational increasing integer model reproduces
the prime word, eventual residues for each fixed modulus and internal spans
up to sublogarithmic error. Bounded terminal tails have zero relative
frequency in each fixed positive-proportion family of starts. Disjoint exit
packing and extraction from disjoint height boxes are formalized.
[Countermodel](GapExitObstruction.lean) · [Rarity](GapExitRarity.lean) ·
[Exit counts and analytic inputs](gap-wheel.md#counting-exits-and-controlling-their-following-gaps).

The prepared 4.33 adapter proves a single positive exponential-scale constant
excluding unbalanced short periods occupying any fixed positive fraction of
a prime prefix. It also supplies fixed-length strings of any specified
reduced prime class with bounded span in every sufficiently late dyadic
height interval. [Discrepancy](external/StammerDiscrepancy.lean) ·
[Dyadic strings](external/DyadicPrimeRuns.lean).

The full odd-prime series $H_0(z)=3+5z+7z^2+\cdots$ has exact unit convergence
disk. One and all $H_0(z^{b^j})$ are jointly independent over $K(z)$ for
every integer $b\ge2$ and characteristic-zero field $K$. Both the normalized
series and the literal series are transcendental over $K(z)$. The literal
binary reduction is geometric, while the normalized binary reduction gives
the original Rokicki digits. At fixed odd primes the literal reduction
is transcendental. The unrestricted Pólya–Carlson input remains explicit
in the Lean boundary theorem. These series-level results leave open the
irrationality of $H_0(1/2)=4(S-1)$.
[Closed Mahler theorem](external/PrimeCoefficientDilates.lean) ·
[Christol proof](external/PrimeCoefficientTranscendence.lean) ·
[Frobenius classification](external/PrimeCoefficientFrobenius.lean) ·
[Sources and coefficients](gap-wheel.md#the-generating-series-of-the-full-primes).

For the normalized omitted bit-plane value, the first $h+1$ binary markers
are exactly the prime counts at the first $h+1$ positive multiples of $2^k$
simultaneously for $h\le\exp(d\sqrt{k})$ with one $d>0$ and all large $k$.
The 4.33 result uses the closed prime-count estimate. The project pin proves
the power-scale transfer from an explicit prime-window premise. At depth three
the exact horizon is 24. At every fixed depth, with $M=2^k$, the horizon
is finite and at most $1+\prod_{p\le2M}p\le 1+4^{2M}$.
On 4.36, **K with input**, if every sufficiently large integer $x$ has more
than $\sqrt{x}$ primes in $(x,x+3\sqrt{x}\log x]$, every marker through
$\lfloor M/(100(\log M)^2)\rfloor$ decodes simultaneously at sufficiently
large depths. [Proof and reproducible check](prime-count-thresholds.md#square-log-horizon-from-an-rh-interval-count).
[Exact finite horizon](ThresholdHorizon.lean) · [Literal depth-three check](ThresholdHorizonEight.lean).
[Uniform theorem](external/GrowingThresholdDecoding.lean) ·
[Sharp finite example and sources](prime-count-thresholds.md#binary-positions-in-the-omitted-value).

**K.** A single increasing odd-integer sequence with weighted sum nine and
positive even gaps at most eight has integral discounted gap tails. Centered
and scaled reversed-column windows of those tails realize every identity
matrix. The integral, zero-error remainder congruent to the identity modulo
two has odd determinant. [Proof and hand check](gap-wheel.md#can-a-shared-diagonal-in-the-gap-tails-detect-irrationality).

The odd parts of the denominators of the ordinary convergents of the original
constant tend to infinity unconditionally on the prepared 4.33 pin. The
proof uses the second-order dyadic prime-count deficit. A power of the
iterated logarithm is a lower bound under the explicit growing-run input
from Maynard. [Closed escape theorem](external/DyadicGridEscape.lean) ·
[Conditional rate](external/GrowingGrid.lean).


On prime moduli $P\equiv1\pmod {10}$ with 2 a tenth power, the least
nonsquare lies in class three with probability $2\rho-1/2$. Conditioning
on the least tenth-power nonresidue preceding the least nonsquare gives
$(45/11)(\rho-5F(1/10))$, between 0.7973163 and 0.7973167. The baseline
is above 0.9008002. The square test at five always succeeds on this
population, whose absolute prime density is 1/40. The strict event has
relative density 22/45. The 4.33 proof supplies the mixed Kummer degree
and finite splitting density. [Closed genuine least-value law](external/TenthLeastValuesClosed.lean) ·
[Proof and census](quartic-nonresidues.md#the-ramified-test-at-five-for-tenth-powers).

For every integer base $b\ge2$ and every complex Dirichlet character of
order $h>1$, the actual weighted power readings associated with a rational
basis of the cyclotomic field, together with one, are rationally independent.
Some primitive power reading lies outside the embedded digit field. For the
single order-five character modulo eleven with $\chi(2)=\zeta_5$, either
its reading or the reading for $\chi^2$ lies outside $\mathbf Q(\zeta_5)$.
The prepared 4.33 adapter supplies Shiu’s theorem.
[Trace and field-escape theorems](external/CharacterTraceRank.lean).

Among prime moduli $P\equiv1\pmod{42}$ with two a 42nd power, 3 and
7 are always squares together or nonsquares together. Each case has
relative natural density $1/2$. A fresh independent Lean 4.33 build
and stock kernel replays checked the reciprocity, degree and density
modules at e5c8a19. The independent finite census matched every count.
[Joint law](external/FortyTwoDensity.lean) ·
[Proof and census](quartic-nonresidues.md#the-tied-signs-at-three-and-seven).

For this same 42nd-power population, every prescribed pattern on a set
of $n$ distinct odd primes excluding seven has relative natural density
$2^{-n}$. The least nonsquare equals 3, 5, 7 or 11 with probabilities
$1/2,1/4,0,1/8$ respectively. Seven never occurs. The class-three
probability is $2\rho-3/4$, between 0.6508002756 and 0.6508002761.
Independent Lean 4.33 builds and stock replays checked all eight proof
modules at 600a08f and 2a8074d. The nine audited statements use only
the standard three axioms. The finite counts and the 32-prime interval
also passed independent verification.
[Sign distribution](external/FortyTwoSigns.lean) ·
[Genuine least values](external/FortyTwoLeast.lean) ·
[Argument and reproduction commands](quartic-nonresidues.md#all-the-other-square-signs).

### Every even-power population

For each even $b≥2$, impose both $P≡1\pmod b$ and the existence of a
$b$th root of two modulo $P$. The joint quadratic signs, the complete
least-nonsquare distribution and the bias direction follow from the
[deletion rule](even-square-laws.md). Across these separate populations
the class-three probabilities are irrational, dense in $[0,1]$, and
span the rational plane generated by $1,\rho$. Two explicit rational
sums decide every finite rational relation, including a constant term.
[Fixed radix](external/EvenSquareLeast.lean) ·
[Range and equality](external/EvenSquareRange.lean) ·
[Exact relations](external/EvenSquareRelations.lean).

Independent Lean 4.33.0 builds and stock kernel replays checked the sign
proof through `1053f2b`, the least-value and range proofs through `153fc75`
and both relation modules through `4cef686`. The 25 audited declarations
across these rounds used only the standard three axioms.
The [census](check-even-squares.py) checked 55 radices below $P=10^6$.
Independent calculations matched all 12 displayed rows, the 64 six-bit
words and all five affine examples. The checks used direct CLI builds
on prepared dependencies. The combined offline launcher was inspected
separately. [Commands and pins](even-square-laws.md#reproduction-and-scope).

### Frequencies over the even radices

Take each fixed prime limit before counting even exponents. The fraction
with downward bias converges to an irrational number near 0.1337642792736.
Its mixed-radix digits recover the original prime word, and the primorial
orbit has limiting mass one half at each endpoint. Every open dyadic cell
has positive limiting frequency with explicit finite error bounds.
Independent Lean 4.33.0 compilation and stock replay checked four modules
through `56108a8` and seven through `7ae3f8b`. The 17 audited declarations
used only the standard three axioms. The million-exponent count and the
finite residue computations also passed independent checks.
[Frequency](external/EvenSquareFrequency.lean) ·
[Decoder and orbit](external/EvenSquareOrbit.lean) ·
[Cell limits](external/EvenSquareCells.lean) ·
[Exact counts and reproduction](even-square-frequency.md).

### Distribution of the individual prime limits

The [empirical measures](external/EvenSquareWeak.lean) of $M_2,M_4,\ldots,M_{2X}$
converge weakly to a single probability measure with full interval support,
[no atoms](external/EvenSquareNoAtoms.lean) and a measurable carrier of
[Hausdorff dimension zero](external/EvenSquareDimension.lean).
Almost every sample is transcendental, differs from every finite-exponent
value, and is binary normal if and only if Rokicki’s constant is.
[Fixed-word transfer](SparseDeletion.lean) holds at matching cutoffs for
each sparse subsequence, independently of atomlessness.
[Combined theorem](external/EvenSquareDistribution.lean) ·
[Proof, caveats and checks](even-square-distribution.md).

Independent Lean 4.33.0 compilation and stock kernel replay covered four
sparse-transfer modules through `6e6c789`, nine product and convergence
modules through `df38876`, five carrier and sample modules through
`057eb6f` and nine atomlessness and dimension modules through `90608f0`.
All 40 audited declarations used only the standard three axioms.
The [field separation](external/EvenSquareSeparation.lean) and
[boundary results](external/EvenSquareBoundary.lean) passed independent
4.33 stock replay at `770e12e` for all seven audited statements. Every
individual value belongs to $ℚ(ρ)$ while almost every sample is
transcendental over that field. The [algebraic-input test](even-square-distribution.md#what-if-the-input-is-algebraic)
asks what could distinguish the particular input.
[Sparse prime deletions](deletion-family.md#independence-and-its-scope)
also produce a continuum of readings whose differences from a common
baseline are algebraically independent. Removing at most one reading,
including the baseline among the candidates, gives an independent family.
The 14 modules through `0543bd3` passed independent 4.36 stock replay.
This gives no dependence witness for the original value.
See the [conditional Mahler index argument](deletion-order.md#exact-index)
and [recurrent pattern criterion for finite tuples](deletion-patterns.md#complete-substitution-test).
The 4.33 polynomial and linear deletion criteria passed independent replay
through `174c9da`. The [quadratic kernel certificate](deletion-order.md#quadratic-kernel-certificate)
covers every mask up to degree two and height $2^{3690}$. The
[actual-reading criterion](deletion-patterns.md#actual-readings) requires
a relation beyond the forced affine identities. No algebraic reading is known.

At `c05c121` independent stock replay passed for
[DeletionActualTargets](DeletionActualTargets.lean) and
[DeletionActual](DeletionActual.lean). Both axiom checks used only
the standard three. The separate [quadratic check](check-deletion-height.sh)
at `b02be1e` used nine previously checked modules and eleven fresh
strict elaborations with stock replay. The generated
`DeletionQuadratic` compiled and passed stock replay for all 64
masks at height $2^{3690}$.

The [finite check](check-even-frequency.py) covers all 50 single-index
restorations on 32 parity and divisor patterns from a period of 2310.
