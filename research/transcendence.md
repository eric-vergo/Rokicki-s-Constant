# Is Rokicki's constant transcendental?

**Status.** Open. Conjecturally yes. No known method applies, and this note explains precisely
why: every transcendence criterion for digit expansions needs the digit sequence to be *simple*
in a specific sense. Nobody can prove that the residues of consecutive primes modulo `4` have
any such structure, and every heuristic says they are as *complicated* as a binary sequence can
be. (That maximal complexity is itself conjectural; §1 lists what is proved.) The companion file `transcendence-evidence.md`
gathers computational evidence; `scripts/transcendence_evidence.py` reproduces it.

Notation: `b_k = [p_k ≡ 3 (mod 4)]` for the odd primes `p_2 = 3 < p_3 < …`, so that
`ρ = Σ_{k≥2} b_k 2^{-(k-1)} = 0.b_2 b_3 b_4 … (binary)`, and `S(n) = Σ_{2≤k≤n} χ₄(p_k)` is the
character sum, `χ₄(p) = 1 - 2 b_k`.

## 1. What is proved about the digit sequence

| Property of `(b_k)` | Status | Source |
|---|---|---|
| Not eventually periodic (so `ρ ∉ ℚ`) | **proved, formalized** | this project: `S(n)` is neither bounded nor `c n + O(1)` |
| Density of `1`s is `1/2` | proved | prime number theorem in arithmetic progressions (not used here) |
| `S` is unbounded; `|S(n)| ≠ O(n^{1/2-ε})`; `S(n) < -C√n/(log n)^A` infinitely often (`A > 1/2`) | **proved, formalized** | this project (`oscillation.md`, `landau.md`); none of these gives a sign change |
| `S(n)` changes sign infinitely often | proved, not formalized | Littlewood (1914), via zeros of `L(s, χ₄)` |
| `S < 0` "most" of the time | conjectural | Rubinstein–Sarnak (1994), under GRH + LI: logarithmic density `≈ 0.9959` for `π(x; 4, 3) > π(x; 4, 1)`; the natural density is not expected to exist |
| Both constant words `0^L` and `1^L` occur for every `L` | proved | Shiu (2000): for every `q ≥ 3` and every unit class mod `q` there are arbitrarily long runs of consecutive primes in that class. With bounded gaps: Banks–Freiberg–Turnage-Butterbaugh (2015), via Maynard–Tao. For a fixed length and a prescribed class, such strings have positive lower proportion: Maynard, *Dense clusters of primes in subsets* |
| The four run-boundary words `0^{L-1}1`, `10^{L-1}`, `1^{L-1}0`, `01^{L-1}` occur infinitely often, for every `L` | proved (elementary from the previous row) | a run of `≥ L - 1` zeros is a block of a maximal run, and the sequence is not eventually constant, so the run ends (and, if it starts after position `0`, begins) with a `1`; likewise for ones. For `L = 2` this gives all four words; for `L = 3`, six of the eight (not `010`, `101`) |
| `010` and `101` occur | proved, by computation | `p = 3, 5, 7` give `101`; `p = 29, 31, 37` give `010`. That they occur infinitely often is not covered by the results in this table |
| Every finite `0/1` word occurs infinitely often, with frequency `2^{-L}` | conjectured | Lemke Oliver–Soundararajan, Main Conjecture, derived from the Hardy–Littlewood conjectures. Lau (arXiv:2409.12819 v2) proves, for squarefree `q`, that a sufficiently long prescribed list of classes contains a shorter ordered block pattern (block multiplicities at most `⌈log m⌉`) that recurs among consecutive primes; it does not assert that arbitrary words occur, and `4` is not squarefree |
| Subword complexity `p(n)` | `p(n) ≥ n + 1` proved (Morse–Hedlund, from non-periodicity); the words above give only a few more; `p(n) = 2^n` conjectured | — |
| Runs of equal digits starting near index `n` have length `≤ n^{7/12+ε}` | conditional | on the fixed-modulus short-interval estimate of §4, which is attributed to Huxley-type zero-density results but has not been compared with a source |
| Frequency of the digit `1` is `1/2` | proved, not formalized | prime number theorem in arithmetic progressions; frequencies of longer words are not known (not even for `00`) |
| Normal in base `2` | open; conjectured | would follow from equidistribution of consecutive-prime residue patterns (formal implication: `Real.isNormal_rokickiConstant_of_consecutivePrimesEquidistributed`). At finite range the digits are visibly *not* i.i.d. (see §6): consecutive digits repeat with probability `≈ 0.437`. This is the Lemke Oliver–Soundararajan bias. Their Main Conjecture and Conjecture 1.3 predict that it decays like `(log log x)/log x` relative to the main term, so it is invisible in the limit frequencies |

Beyond non-periodicity, the proved statements about blocks of digits are: long runs exist
(Shiu), constant strings of fixed length have positive lower proportion (Maynard), the
run-boundary words recur, and finitely many concrete words are seen to occur by computation.
Infinite recurrence of the other mixed words, and every block frequency except that of the
single digits, is conjectural.

## 2. The transcendence criteria, and why each one fails here

Each criterion below is a theorem of the form "if the `b`-ary digits of an irrational `x` have
property P then `x` is transcendental." For `ρ` the question is whether `(b_k)` has P.

1. **Automatic and morphic expansions** (Cobham's conjecture, proved by Adamczewski–Bugeaud,
   *Annals* 2007). If the digits are generated by a finite automaton, then `x` is rational or
   transcendental. More generally, their theorem says: *an algebraic irrational has complexity
   `p(n)/n → ∞`*; so any irrational with `p(n) = O(n)` is transcendental.
   For `ρ`: to *use* the criterion one would have to prove `p(n) = O(n)`, a strong structural
   statement about consecutive primes that contradicts the Hardy–Littlewood heuristics
   (`p(n) = 2^n` is expected) and is consistent with nothing that is known. The criterion is
   useless here. Worse, the primes cannot be recognized by any finite automaton reading `n` in
   base `b` (Minsky–Papert 1966, Hartmanis–Shank 1968), so no automatic reformulation exists.

2. **Stammering sequences** (Adamczewski–Bugeaud–Luca 2004, Adamczewski–Bugeaud 2007). If
   there are `w > 1` and prefixes of the digit sequence of the form `U_n V_n^w` with
   `|V_n| → ∞` and `|U_n|/|V_n|` bounded, then `x` is rational or transcendental. In words: the
   expansion must begin with arbitrarily long blocks that repeat more than once, at a position
   comparable to their length.
   For `ρ`: a block `V^w` of period `|V| = P` and length `L ≈ w P` among the primes near `x`
   means that `L` consecutive primes near `x` follow a residue pattern of period `P`. For
   `P = 1` this is a run of congruent primes. The prime number theorem in arithmetic
   progressions puts primes of both classes in `[x, (1 + δ)x]` for every `δ > 0` and large `x`,
   so runs have length `o(π(x))`, below the position `π(x) ≈ x/log x`; under the short-interval
   estimate of §4 they are at most `x^{7/12+ε}/log x`. For general `P` nothing is proved, but the heuristic
   (Hardy–Littlewood / Lemke Oliver–Soundararajan) makes long periodic stretches at the
   start of the sequence absurdly unlikely, and in any case *the criterion needs them to exist*.
   The criterion cannot be applied. For `P = 1` the needed repetitions are provably absent; for
   `P ≥ 2` they are not ruled out by any theorem, but they are expected not to exist.

3. **Mahler's method** (transcendence of `f(α)` for `f` satisfying `f(z^d) = R(z, f(z))`, e.g.
   `Σ z^{2^n}`). Needs a functional equation for the generating function
   `F(z) = Σ_{k≥2} b_k z^{k-1}`, with `ρ = F(1/2)`. None is known. Every known example of a
   Mahler function with coefficients in a finite set comes from a highly structured coefficient
   sequence (`d`-automatic or `d`-regular in the sense of Allouche–Shallit). Nobody expects that
   kind of structure from the prime residues. Whether a Mahler equation *forces* automaticity in
   general is not settled in these notes.
   What *is* true is that `F` has the unit circle as a natural boundary (Pólya–Carlson: a
   power series with integer coefficients and radius `1` is rational or has a natural boundary;
   Szegő: the same for finitely many distinct coefficients; `F` is not rational since `(b_k)` is
   not eventually periodic). Neither theorem is formalized here. A Lean formalization of Szegő's
   theorem exists in `WolframInstitute/Rule30PrizeKit` (revision
   `fe21c6e1d73fe7cc27072bdd764d0242c99fb727`); no licence permitting reuse has been verified,
   and no code is ported from it. This is a mild indication that
   `F` is "wild", but natural boundaries are compatible with both algebraic and transcendental
   values at `1/2`.

4. **Diophantine approximation: Liouville and Roth.** If `|ρ - a/q| < q^{-μ}` infinitely often
   with `μ > 2`, Roth's theorem gives transcendence. Good rational approximations correspond to
   long stretches of the binary expansion that are periodic with the period of `1/q`. The
   dyadic case `q = 2^m` is exactly a long run of equal digits after position `m`; runs are
   `o(m)` unconditionally, and §4 gives the sharper conditional bound. For general `q` the needed periodic stretch has period
   `ord_2(q)`, which can exceed its length, so there is no constraint from digits alone. The
   expectation (and the evidence in `transcendence-evidence.md`) is `μ(ρ) = 2`, i.e. Roth gives
   nothing. A proof of `μ(ρ) = 2` would be a real theorem about primes.

5. **Hartmanis–Stearns** (1965, open): an irrational computable in real time by a multitape
   Turing machine (first `n` digits in `O(n)` steps) is transcendental. Proved only for
   restricted machine models (Adamczewski–Cassaigne–Le Gonidec 2020). For `ρ`, the first `n`
   digits need the first `n + 1` primes, i.e. sieving up to `x ≈ n log n`; the best sieves take
   time `x/log log x`, which is `n log n / log log n`, not real time. So even the full conjecture
   would not apply as stated.

6. **Counting digits** (Bailey–Borwein–Crandall–Pomerance 2004): for an algebraic irrational of
   degree `d`, the number of `1`s among the first `N` binary digits is `≫ N^{1/d}`. For `ρ` it
   is `~ N/2`. Consistent with algebraicity of every degree; no information.

7. **Normality and the Borel conjecture.** Algebraic irrationals are conjectured normal. `ρ`
   is also expected to be normal (§1), so normality tests cannot separate the two
   possibilities even in principle. Two biases are present at finite range and vanish in the
   limit. The first is the Chebyshev bias: `Σ_{p≤x} χ₄(p) < 0` for `99.78%` of integers
   `x ≤ 1.55·10^7`, a drift of order `√x/log x` in a sum of `π(x)` terms. The second is the Lemke
   Oliver–Soundararajan bias: consecutive primes avoid repeating a residue class, an effect
   conjectured to be of relative order `(log log x)/log x`. Neither is the kind of structure a
   transcendence criterion can use. The second is a measured, finite-range deviation from
   randomness in the first million digits of `ρ`. Its asymptotic form is conjectural.

**Summary of the obstruction.** Transcendence proofs for digit expansions exploit *structure*
(automata, repetitions, functional equations, exceptional approximations). No one can prove
that the prime residues have any of these structures, and only some are provably absent: runs
are short compared with their position, and the sequence is not eventually periodic. It is not even proved that the residues
are not automatic. Heuristically they have no structure at all beyond the density-`1/2`
statistics and the slowly vanishing biases. A transcendence proof for `ρ` would
need a genuinely new idea: a criterion that works for "random-like" sequences, which currently
does not exist for any explicit example.

## 3. Formal comparison with the closest solved cases

| Number | Digits | Transcendental? | Mechanism |
|---|---|---|---|
| Thue–Morse constant `Σ t_k 2^{-k}` | automatic, `p(n) = O(n)` | yes (Mahler 1929; Dekking 1977) | functional equation / stammering |
| Fredholm `Σ 2^{-2^k}` | sparse, lacunary | yes (Mahler) | functional equation `F(z^2) = F(z) - z` |
| Champernowne `0.123456789101112…` | concatenation | yes (Mahler 1937) | exceptional rational approximations (Liouville-like) |
| Copeland–Erdős `0.2357111317…` | concatenated primes | **open** (normal: Copeland–Erdős 1946) | — |
| Rokicki `0.1011001101…` | prime residues mod `4` | **open** (irrational: this project) | — |

The Copeland–Erdős constant is the closest relative: also built from the primes, also normal
(by a counting argument), also not known to be transcendental. Its normality proof uses only
that the `n`-th prime is `n^{1+o(1)}` (Copeland–Erdős prove normality for every increasing
sequence of that growth). The analogous statement for `ρ` (normality in
base `2`) would need equidistribution of residue *patterns* of consecutive primes, which is a
Hardy–Littlewood-type conjecture, so `ρ` is in this respect harder than Copeland–Erdős.

## 4. A rigorous bound on dyadic approximations

**Hypothesis SI(θ).** For every `ε > 0` and all large `x`, each of the classes `1, 3 (mod 4)`
contains a prime in `[x, x + x^{θ+ε}]`.

The inherited notes attribute SI(`7/12`) to Huxley's zero-density estimates for Dirichlet
`L`-functions. No source stating the fixed-modulus
version has been compared, so everything below is conditional on SI(θ).

**Proposition** (conditional on SI(θ); not formalized). For every `ε > 0` there is `m_0` such
that for all `m ≥ m_0` and all integers `a`,
```
| ρ - a / 2^m | ≥ 2^{-(m + m^{θ + ε})}.
```

*Proof sketch.* If `|ρ - a/2^m| < 2^{-(m+L)}` then the digits `b` in positions `m+1, …, m+L-1`
are all equal (all `0` or all `1`): a run of `L - 1` consecutive primes in one residue class,
starting at the prime `p ≈ m log m`. By SI(θ) the interval `[p, p + p^{θ+ε}]` contains primes of
both classes, so the run has length `≤ π(p + p^{θ+ε}) - π(p) ≪ p^{θ+ε}/log p ≤ m^{θ+2ε}`. ∎

With `θ = 7/12` this is the exponent quoted in §1. This is far from an irrationality measure (it only controls denominators `2^m`), but it is the
kind of statement the framework can actually deliver, and it rules out "dyadic Liouville"
behaviour. The elementary Bertrand-type theorem for primes `≡ 3 (mod 4)` (Breusch 1932) gives the
much weaker `L ≤ C m`, i.e. `|ρ - a/2^m| ≥ 2^{-Cm}`, which is already enough to exclude Liouville
numbers of dyadic type and *is* within reach of formalization in principle: Breusch (1932)
proved that for `x ≥ 7` each of the classes `1, 3 (mod 4)` contains a prime in `(x, 2x]`, an
elementary Bertrand postulate in arithmetic progressions that Mathlib does not yet have.

## 5. Where progress is possible

Ranked by plausibility.

1. **Computational evidence** (done, see `transcendence-evidence.md`): no algebraic relation of
   small degree and height; continued fraction statistics of a generic number; digit statistics
   consistent with normality.
2. **Dyadic approximation exponent** (§4): conditional on the short-interval hypothesis SI(θ);
   the Breusch-based weak form is formalized conditionally on `BreuschFour`, and Breusch's
   theorem itself is a formalization target.
3. **Conditional normality** (formalized as an implication:
   `Real.isNormal_rokickiConstant_of_consecutivePrimesEquidistributed`). If every residue pattern
   of length `L` occurs with frequency `2^{-L}` among consecutive primes, then `ρ` is normal in
   base `2`. That hypothesis is expected from the Hardy–Littlewood prime `k`-tuples conjecture
   with the uniformity in the tuple that Lemke Oliver–Soundararajan (2016) use heuristically. A
   derivation from a precisely stated form of the conjecture is not written down here. It still
   says nothing about transcendence.
4. **Irrationality measure `μ(ρ) = 2`.** Would need that no periodic residue pattern persists
   over a stretch of consecutive primes comparable to its position, for *all* periods. Not
   provable with current sieve technology beyond period `1`, but it is the natural next
   Diophantine question and a proof would be a notable theorem about primes.
5. **Transcendence.** Needs a new criterion applicable to random-like sequences. None is in
   sight; a positive answer would, with the same method, likely settle the Copeland–Erdős
   constant too.

## 6. Computational evidence (summary)

Full details, parameters and the script are in `transcendence-evidence.md` and
`scripts/transcendence_evidence.py`. In one table:

| Question | Method | Result |
|---|---|---|
| Is `ρ` algebraic of small degree and height? | PSLQ on `1, ρ, …, ρ^d`, `d ≤ 12`, 60205 certified decimals available | no relation with coefficient norm below `10^150` (degree 12) up to `10^910` (degree 2); both algebraic controls recovered, `π` behaves like `ρ` |
| Is the continued fraction generic? | exact enclosure of both endpoints, 58330 certified partial quotients | Gauss–Kuzmin `p = 0.15`; Khinchin to `0.3%`; Lévy to `0.15%`; largest quotient `114099`, as expected for the sample size |
| Any sign of irrationality exponent `> 2`? | `μ_n = ln q_{n+1}/ln q_n` | max `1.027` at `n = 101`, then `1.0005` for `n ≥ 10^4`: none |
| Are the digits fair coin flips? | block frequencies, `L ≤ 12`, `10^6` digits | **no**: consecutive digits repeat with probability `0.437` (Lemke Oliver–Soundararajan), decaying slowly; order-1 Markov explains pairs but not triples |
| Do all words occur? | subword complexity | `p(L) = 2^L` for `L ≤ 14`; eight words of length `15` missing, all with long runs, consistent with the repetition bias |
| Chebyshev bias | sign of `S*(x) = Σ_{p≤x} χ₄(p)` over integers `x ≤ 15485867` | `S* < 0` for `99.78%` of `x`; first `S* > 0` at `x = 26861` (index `n = 2946`); `124` sign changes |

Reading: nothing points at algebraicity; the Diophantine side (continued fraction, exponent
proxies) is exactly generic; the digit statistics are *not* generic at this range, but the
deviation is the known consecutive-prime bias, decaying with `x`, and it does not open a route
to transcendence. If anything, the evidence makes the "random-like" diagnosis of §2 more
concrete: the only structure present is a slowly vanishing Markov-type correlation.

## References

* B. Adamczewski, Y. Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer
  bases*, Ann. of Math. 165 (2007), 547–565.
* B. Adamczewski, Y. Bugeaud, F. Luca, *Sur la complexité des nombres algébriques*, C. R. Math.
  Acad. Sci. Paris 339 (2004), 11–14.
* B. Adamczewski, J. Cassaigne, M. Le Gonidec, *On the computational complexity of algebraic
  numbers: the Hartmanis–Stearns problem revisited*, Trans. Amer. Math. Soc. 373 (2020), 3085–3115.
* D. H. Bailey, J. M. Borwein, R. E. Crandall, C. Pomerance, *On the binary expansions of
  algebraic numbers*, J. Théor. Nombres Bordeaux 16 (2004), 487–518.
* R. Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates, daß zwischen x und 2x stets
  Primzahlen liegen*, Math. Z. 34 (1932), 505–526.
* A. H. Copeland, P. Erdős, *Note on normal numbers*, Bull. Amer. Math. Soc. 52 (1946), 857–860.
* J. Hartmanis, R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer. Math.
  Soc. 117 (1965), 285–306.
* M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. 15 (1972), 164–170.
  Cited in the inherited notes for SI(`7/12`); not compared with the statement used in §4.
* C. F. Lau, *Residue class patterns of consecutive primes*, arXiv:2409.12819 v2,
  <https://arxiv.org/abs/2409.12819>.
* R. J. Lemke Oliver, K. Soundararajan, *Unexpected biases in the distribution of consecutive
  primes*, Proc. Natl. Acad. Sci. USA 113 (2016), E4446–E4454, <https://arxiv.org/pdf/1603.03720>.
* J. E. Littlewood, *Sur la distribution des nombres premiers*, C. R. Acad. Sci. Paris 158 (1914),
  1869–1872.
* K. Mahler, *Arithmetische Eigenschaften der Lösungen einer Klasse von Funktionalgleichungen*,
  Math. Ann. 101 (1929), 342–366.
* J. Maynard, *Dense clusters of primes in subsets*, Compos. Math. 152 (2016), 1517–1554,
  <https://arxiv.org/abs/1405.2593>.
* W. D. Banks, T. Freiberg, C. L. Turnage-Butterbaugh, *Consecutive primes in tuples*, Acta
  Arith. 167 (2015), 261–266.
* M. Minsky, S. Papert, *Unrecognizable sets of numbers*, J. ACM 13 (1966), 281–286.
* M. Rubinstein, P. Sarnak, *Chebyshev's bias*, Experiment. Math. 3 (1994), 173–197.
* D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. 61 (2000), 359–373,
  <https://doi.org/10.1112/S0024610799007863>.
* G. Szegő (1922), the natural-boundary theorem for power series with finitely many distinct
  coefficients. Cited from the classical literature; bibliographic details not compared with
  the source.
