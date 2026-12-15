# Source comparison for the two conditional prime estimates

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

**Scope.** The [release catalogue][catalogue] names the RH and primitive
Dirichlet GRH results at `0a7d702`. The [checker](external/check-rh-source.py)
compares source text and import lists. No upstream Lean elaboration,
comparator run, axiom audit or kernel replay was performed. The project
does not import the release. The two analytic inputs below remain
hypotheses in Lean.

## Source and import checks

Run `python3 -I -B research/external/check-rh-source.py --repo PATH` on
a local Git repository containing the pinned objects. Alternatively
use `--fetch` instead of `--repo PATH` to read the pinned tree and selected
blobs in a disposable bare repository. Neither path runs upstream code.
The root and [Lean licences][licence] match byte for byte (Apache 2.0).
The [challenge][challenge] and [solution][solution] carry modified
Formal Conjectures file notices. No upstream sources are bundled.

* The [configuration][config] lists three theorems, no separate definitions,
  and permits only `propext`, `Quot.sound` and `Classical.choice`.
  Its Nanoda option is off. This comparison covers the first two targets.
  The placeholders in the challenge are outside the solution import graph.
* The RH type in [Main][main] matches the challenge after removing the
  explicit root namespace. [Mathlib][mathlib] excludes the negative even
  integers and one. The body applies the [rational-field specialization][rational]
  to a critical-line result assembled from the prime, digit-prime, arithmetic
  and gain bounds.
* The primitive GRH header and trivial-zero definition agree line for line.
  For $q>0$ the theorem requires a primitive complex character. It excludes
  negative even integers at $q=1$, negative odd integers for odd characters
  at $q>1$, and nonpositive even integers otherwise. The [proof body][solution]
  uses RH for $q=1$, reflection and nonvanishing to restrict the other
  zeros to the open strip, then a [cyclotomic Artin specialization][artin].
* [Lean 4.34.1][toolchain] and [Mathlib at d13f23b7][manifest] are distinct
  from the project's pins. The solution reaches 1,081 OAI modules including
  itself, with 2,597 local import edges. Main reaches the other 1,080.
  The scan includes `import all` and stops at 434 distinct Mathlib and
  three Lean module names. It measures literal imports, leaving proof-term
  dependencies, package builds and [compatibility patches][lake] unchecked.

## External estimates and local endpoints

1. Under RH, [Carneiro, Milinovich and Soundararajan, Theorem 3,
   (1.13), p. 5](https://arxiv.org/pdf/1708.04122v2#page=5) at $α=1$
   gives an admissible $c<63/25$. Eventually the count in
   $(x,x+c\sqrt{x}\log x]$ exceeds $\sqrt{x}$. Enlarging $c$ to three
   and restricting to integer $x$ gives [the exact premise](RHThresholdTargets.lean).
   The [local implication](RHThreshold.lean) uses $k+4$ primes per bin
   and decodes through $⌊M/(100\log^2 M)⌋$ for large $M=2^k$.
   [Check and finite bins](prime-count-thresholds.md#square-log-horizon-from-an-rh-interval-count).
2. Under GRH, [Ernvall-Hytönen and Palojärvi, Corollary 2, p. 2](https://arxiv.org/pdf/2003.01925v4#page=2)
   at $q=4$ gives the [inclusive-count premise](RootAPTransfer.lean)
   for $a=1,3$ with common term $\operatorname{li}(x)/2$. One may take
   $A=12972$ for $x≥4$ since $1/(16π)+1/(6π)<1$, $1<\log4<2$ and
   $0.184\log4+12969.946<12971$. The principal character has
   the zeta factor with $1-2^{-s}$, which has no open-strip zeros.
   The other character is primitive. The [repetition bound](RootDiscrepancyTargets.lean)
   yields the [odd-part bound](RootGridGrowthTargets.lean) for an unbalanced
   period, including odd order. [Local proof](RootGridGrowth.lean) ·
   [Verification and unconditional comparison](verified-program.md#unbalanced-rational-approximations-to-ρ).

[catalogue]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/formalization.yaml#L1508-L1518
[licence]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/LICENSE
[challenge]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean#L43-L85
[solution]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179-L208
[config]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json
[main]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L16-L25
[rational]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean#L85
[artin]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L124-L156
[mathlib]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L185-L186
[toolchain]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain
[manifest]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lake-manifest.json#L1-L13
[lake]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L335-L380
